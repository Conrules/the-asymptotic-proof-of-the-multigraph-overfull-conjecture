import fs from 'node:fs/promises';
import path from 'node:path';

const [sourceArg] = process.argv.slice(2);
if (!sourceArg) throw new Error('Usage: node PortCFS433.mjs EXTRACTED_CFS_SOURCE');
const source = path.resolve(sourceArg);
const pinnedToolchain = (await fs.readFile(path.join(source, 'lean-toolchain'), 'utf8')).trim();
if (pinnedToolchain !== 'leanprover/lean4:v4.34.1') {
  throw new Error('Expected the original Lean 4.34.1 CFS source tree.');
}

const moduleEdits = {
  'Overfull/ExpansionWalks.lean': [[
    'import Mathlib.Combinatorics.SimpleGraph.Walk.Counting',
    'import Mathlib.Combinatorics.SimpleGraph.Walk.Counting\nimport Mathlib.Data.Fintype.BigOperators',
  ]],
  'Overfull/V64CrossingsForest.lean': [[
    'c.transfer _ edges_in,(SimpleGraph.Walk.isCycle_transfer edges_in).mpr hc,?_⟩⟩\n' +
      '    · exact inj.mono (coe_subset.mpr sub)',
    'c.transfer _ edges_in,?_,?_⟩⟩\n' +
      '    · exact inj.mono (coe_subset.mpr sub)\n' +
      '    · simpa only [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,\n' +
      '        SimpleGraph.Walk.edges_transfer, SimpleGraph.Walk.support_transfer,\n' +
      '        ne_eq, SimpleGraph.Walk.eq_nil_iff_nil, SimpleGraph.Walk.not_nil_iff_lt_length,\n' +
      '        SimpleGraph.Walk.length_transfer] using hc',
  ]],
  'Overfull/V64WalkRepetitions.lean': [[
    'exact (Overfull.walkCount_with_repetition_le G m deg 0 u v).trans (by norm_num)',
    'exact (Overfull.walkCount_with_repetition_le G m deg 0 u v).trans (by norm_num <;> omega)',
  ]],
  'Overfull/V64BisectionRequests.lean': [[
    'omit [DecidableEq V] in\ntheorem initial_residual_bound',
    'theorem initial_residual_bound',
  ]],
  'Overfull/PackingStage.lean': [[
    'convert h using 2 <;> dsimp [f,u] <;> ring',
    'convert h using 2 <;> (try dsimp [f,u]) <;> first | rfl | ring',
  ]],
  'Overfull/PaletteProjection.lean': [[
    '    convert (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)\n' +
      '      (show (1/2:ℝ) < 1 by norm_num)).mul_left K using 1\n    ring',
    '    simpa only [show (1 - (1/2:ℝ))⁻¹ = 2 by norm_num, mul_comm K 2] using\n' +
      '      (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)\n' +
      '        (show (1/2:ℝ) < 1 by norm_num)).mul_left K',
  ]],
  'Overfull/CirculationLoad.lean': [[
    '    exact Finset.sum_le_sum_of_injOn (fun l => l.val) (fun _ _ _ _ eq => Subtype.ext eq)\n' +
      '      (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)',
    '    calc\n' +
      '      _ = ∑ l ∈ (univ : Finset (Present k r tail head g color)).image Subtype.val, weight l := by\n' +
      '        rw [Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]\n' +
      '      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)',
  ]],
};

const files = new Map();
async function readModules(relativeDir) {
  for (const entry of await fs.readdir(path.join(source, relativeDir), { withFileTypes: true })) {
    const relative = path.posix.join(relativeDir, entry.name);
    if (entry.isDirectory()) await readModules(relative);
    if (!entry.isFile() || !entry.name.endsWith('.lean')) continue;
    const file = path.join(source, relative);
    const original = await fs.readFile(file, 'utf8');
    let patched = original.replaceAll('\r\n', '\n')
      .replaceAll('Mathlib.Basic.Real.Basic', 'Mathlib.Data.Real.Basic')
      .replaceAll('dite_eq_left', 'dif_pos')
      .replaceAll('dite_eq_right', 'dif_neg')
      .replaceAll('ite_eq_left', 'if_pos')
      .replaceAll('ite_eq_right', 'if_neg')
      .replaceAll('prod_le_prod₀', 'Finset.prod_le_prod')
      .replaceAll(/SimpleGraph\.mem_incidenceFinset\.(mp|mpr)\b/g, '(SimpleGraph.mem_incidenceFinset _ _ _).$1');
    for (const [before, after] of moduleEdits[relative] ?? []) {
      if (!patched.includes(before) || patched.indexOf(before) !== patched.lastIndexOf(before)) {
        throw new Error(`Expected one matching proof step in ${relative}. Use a fresh, pinned CFS source tree.`);
      }
      patched = patched.replace(before, after);
    }
    if (original !== patched) files.set(file, patched);
  }
}

for (const directory of ['LeanPool', 'Overfull']) await readModules(directory);
for (const [file, patched] of files) await fs.writeFile(file, patched, 'utf8');
console.log(`Ported ${files.size} Lean files. Build the selected root with Lean 4.33.1.`);
