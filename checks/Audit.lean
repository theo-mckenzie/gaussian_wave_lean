import GaussianWave

/-! Inspect every logical constant in each project module, including private
lemmas. Use one shared traversal of the transitive axiom dependencies. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  for (n, m) in env.header.moduleNames.zip env.header.moduleData do
    if (`GaussianWave).isPrefixOf n then
      for c in m.constants do
        if c.isAxiom then throwError "Project axiom {c.name}"
        unless c.isUnsafe || c.isPartial do
          names := names.insert c.name
  let roots := names.toList
  if roots.isEmpty then throwError "No project declarations imported"
  let (_, s) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.length} logical declarations. Transitive axioms {s.axioms}"

