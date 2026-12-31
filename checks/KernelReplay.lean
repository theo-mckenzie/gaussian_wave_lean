import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-!
# Kernel replay of the project's compiled declarations

Only external imports form the starting environment. Lean's own
Environment.replay resubmits the project declarations to the kernel.
Use with the pinned toolchain after running lake build.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := #[`GaussianWave]
  let mut visited : NameSet := {}
  let mut external : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    if visited.contains n then continue
    visited := visited.insert n
    let (data, _) ← readModuleData (← findOLean n)
    for imp in data.imports do
      if (`GaussianWave).isPrefixOf imp.module then
        pending := pending.push imp.module
      else if !external.any (fun j => j.module == imp.module) then
        external := external.push imp
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        unless c.name.getString! == "_unsafe_rec" do
          throw <| IO.userError s!"Unexpected unsafe definition {c.name}"
        skipped := skipped + 1
        continue
      if c.isAxiom then
        throw <| IO.userError s!"Unsupported declaration {c.name}"
      if let some old := declarations[c.name]? then
        -- Parallel imports may independently generate an identical equation theorem.
        -- Require the exact same proof term as well as type and universe parameters.
        let identical := match old, c with
          | .thmInfo a, .thmInfo b =>
              a.levelParams == b.levelParams && a.type == b.type && a.value == b.value
          | _, _ => false
        unless identical do
          throw <| IO.userError s!"Inconsistent duplicate declaration {c.name}"
        IO.println s!"Identical duplicate theorem {c.name} in {n}."
        continue
      declarations := declarations.insert c.name c
  for n in #[`GaussianWave.Process.identify_smoothed, `GaussianWave.section_five_of_regular,
      `GaussianWave.theorem_1_9, `GaussianWave.Paper.theorem_1_11, `GaussianWave.Paper.theorem_1_13,
      `GaussianWave.Paper.theorem_1_14, `GaussianWave.Paper.proposition_1_16,
      `GaussianWave.Paper.lemma_4_1, `GaussianWave.Process.intrinsic_cost_at] do
    unless declarations.contains n do throw <| IO.userError s!"Missing project theorem {n}"
  IO.println s!"Skipped {skipped} compiler-generated _unsafe_rec implementations."
  IO.println s!"Found {declarations.size} logical constants across {visited.toList.length} modules."
  let base ← importModules external {} 0
  for (n, _) in declarations do
    if base.contains n then throw <| IO.userError s!"Preexisting declaration {n}"
  let verified ← Environment.replay declarations base
  let mut names : Array Name := #[]
  for (n, _) in declarations do
    unless verified.contains n do throw <| IO.userError s!"Missing replayed declaration {n}"
    names := names.push n
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run verified).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Kernel replay passed. Transitive axioms {s.axioms}"
