import { spawn } from 'node:child_process';
import fs from 'node:fs/promises';
import path from 'node:path';

const [sourceArg, outArg, packagesArg, leanArg, root, threadArg, ...extraOptions] = process.argv.slice(2);
if (!sourceArg || !outArg || !packagesArg || !leanArg || !root) {
  throw new Error('Usage: node BuildSource.mjs SOURCE OUT PACKAGES LEAN ROOT [JOBS] [LEAN_OPTIONS...]');
}

const source = path.resolve(sourceArg);
const out = path.resolve(outArg);
const packages = path.resolve(packagesArg);
const lean = path.resolve(leanArg);
const jobs = Number(threadArg ?? 6);
if (!Number.isSafeInteger(jobs) || jobs < 1) throw new Error('JOBS must be a positive integer.');
const parts = await fs.readdir(packages, { withFileTypes: true });
const leanPath = [out, ...parts.filter(d => d.isDirectory()).map(d =>
  path.join(packages, d.name, '.lake', 'build', 'lib', 'lean'))].join(path.delimiter);
const graph = new Map();

async function visit(module) {
  if (graph.has(module)) return;
  const relative = module.replaceAll('.', path.sep);
  const src = path.join(source, `${relative}.lean`);
  let code;
  try { code = await fs.readFile(src, 'utf8'); }
  catch (error) { if (error.code === 'ENOENT' && module !== root) return; throw error; }
  const dependencies = [...code.matchAll(/^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+([\w.]+)\s*$/gm)].map(x => x[1]);
  graph.set(module, { module, relative, src, dependencies });
  for (const name of dependencies) await visit(name);
}

await visit(root);
await fs.mkdir(out, { recursive: true });
const settingsPath = path.join(out, 'build-settings.json');
const leanVersionFile = await fs.stat(lean);
const settings = JSON.stringify({ source, packages, lean, leanTime: leanVersionFile.mtimeMs, extraOptions });
try {
  const existing = await fs.readFile(settingsPath, 'utf8');
  if (existing !== settings) throw new Error('OUT is associated with a different Lean build. Use another OUT directory.');
} catch (error) {
  if (error.code !== 'ENOENT') throw error;
  const entries = await fs.readdir(out);
  if (entries.length) throw new Error('Use an empty OUT directory for the first build.');
  await fs.writeFile(settingsPath, settings, 'utf8');
}
const finished = new Set();
const running = new Map();
const pending = new Set(graph.keys());
let failed = false;
let printed = 0;

async function compile(node) {
  const artifact = path.join(out, `${node.relative}.olean`);
  await fs.mkdir(path.dirname(artifact), { recursive: true });
  let result;
  try { result = await fs.stat(artifact); } catch (error) { if (error.code !== 'ENOENT') throw error; }
  if (result) {
    const src = await fs.stat(node.src);
    const dependencyStats = await Promise.all(node.dependencies.filter(name => graph.has(name)).map(name =>
      fs.stat(path.join(out, `${graph.get(name).relative}.olean`))));
    if ([src, ...dependencyStats].every(stat => stat.mtimeMs <= result.mtimeMs)) return { node, code: 0, output: '' };
  }
  return new Promise((resolve, reject) => {
    const processEnv = { ...process.env, LEAN_PATH: leanPath };
    const child = spawn(lean, ['-j', '1', ...extraOptions, '-o', artifact, `--root=${source}`, node.src],
      { cwd: source, env: processEnv, windowsHide: true });
    let output = '';
    child.stdout.on('data', data => { output += data; });
    child.stderr.on('data', data => { output += data; });
    child.on('error', reject);
    child.on('close', code => resolve({ node, code, output }));
  });
}

console.log(`Building ${graph.size} source modules with ${jobs} workers.`);
while (pending.size > 0 || running.size > 0) {
  if (!failed) {
    for (const name of pending) {
      if (running.size >= jobs) break;
      const item = graph.get(name);
      if (!item.dependencies.every(dep => !graph.has(dep) || finished.has(dep))) continue;
      pending.delete(name);
      running.set(name, compile(item));
    }
  }
  if (running.size === 0) {
    if (failed) break;
    throw new Error(`Unresolved modules: ${[...pending].slice(0, 15).join(', ')}`);
  }
  const result = await Promise.race(running.values());
  running.delete(result.node.module);
  if (result.code !== 0) {
    console.error(`${result.node.module} failed with exit ${result.code}\n${result.output}`);
    failed = true;
  } else {
    finished.add(result.node.module);
    if (result.output) await fs.appendFile(path.join(out, 'diagnostics.txt'), result.output, 'utf8');
    if (finished.size - printed >= 10 || finished.size === graph.size) {
      printed = finished.size;
      console.log(`${finished.size}/${graph.size} checked, ${result.node.module}`);
    }
  }
}
process.exitCode = failed ? 1 : 0;
