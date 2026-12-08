import Lean

/-! Fail the build when a theorem relies on anything beyond Lean's standard axioms. -/

open Lean Elab Command

elab "#audit_mathlib_axioms " name:ident : command => do
  let target ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let used ← collectAxioms target
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := used.filter (fun a => !allowed.contains a)
  unless unexpected.isEmpty do
    throwError "{target} uses unexpected axioms: {unexpected}"
  logInfo m!"{target} passes the axiom audit ({used})"
