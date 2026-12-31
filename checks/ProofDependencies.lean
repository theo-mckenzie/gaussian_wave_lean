import GaussianWave

/-! Project dependency audit for selected statements. Read both type and
value of the Lean constants, following project imports including private
auxiliaries. The general axiom audit and kernel replay are separate. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let localDecl := fun (decl : Name) => match env.getModuleIdxFor? decl with
    | none => false
    | some i => (`GaussianWave).isPrefixOf env.header.moduleNames[i.toNat]!
  let mut edges : Std.HashMap Name (Array Name) := {}
  for (n, m) in env.header.moduleNames.zip env.header.moduleData do
    if (`GaussianWave).isPrefixOf n then
      for c in m.constants do
        edges := edges.insert c.name (c.getUsedConstantsAsSet.toList.toArray.filter localDecl)
  let checks : Array (Name × Array Name × Array Name) := #[
    (`GaussianWave.Paper.theorem_1_9_ii, #[
      `GaussianWave.Types.Parts.EverySize.configuration_basis], #[
      `GaussianWave.Types.Parts.Model.TailCondition,
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis]),
    (`GaussianWave.Paper.theorem_1_11, #[
      `GaussianWave.Biregular.Data.all_almost], #[]),
    (`GaussianWave.Paper.theorem_1_13, #[
      `GaussianWave.Process.typical_wave, `GaussianWave.Process.independent_iff_fresh,
      `GaussianWave.Process.typical_markov, `GaussianWave.Process.markov_unique], #[
      `GaussianWave.Expanding.excluded, `GaussianWave.Expanding.exceptions]),
    (`GaussianWave.Paper.theorem_1_14, #[
      `GaussianWave.Process.independent_identification,
      `GaussianWave.Process.typical_gaussian,
      `GaussianWave.Process.typical_scaled_outside], #[]),
    (`GaussianWave.Paper.proposition_1_16, #[
      `GaussianWave.Types.Parts.EverySize.gaussian_superposition,
      `GaussianWave.Types.Parts.EverySize.haar_superposition,
      `GaussianWave.Types.Parts.EverySize.nested_common], #[
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis,
      `GaussianWave.Types.Parts.Model.TailCondition]),
    (`GaussianWave.Paper.full_law_of_equalities, #[
      `GaussianWave.Process.level_comparison,
      `GaussianWave.Process.markov_unique], #[]),
    (`GaussianWave.Process.intrinsic_cost_at, #[
      `GaussianWave.Process.cross_entropy_at,
      `GaussianWave.Process.quadratic_balance], #[]),
    (`GaussianWave.Process.typical_gaussian, #[
      `GaussianWave.Regression.actual_roots,
      `GaussianWave.Regression.target_variance,
      `GaussianWave.Regression.normalize,
      `GaussianWave.Process.typical_markov,
      `GaussianWave.Process.planes_at_max,
      `GaussianWave.Process.level_comparison,
      `GaussianWave.Process.normal_of_stars,
      `GaussianWave.Process.remove_gaussian,
      `GaussianWave.Region.gaussian_union,
      `GaussianWave.Split.Separate.innovation,
      `GaussianWave.LeastSquares.gaussian_fit,
      `GaussianWave.gaussian_stars_of_planes,
      `GaussianWave.lemma_5_3,
      `GaussianWave.deBruijn,
      `GaussianWave.Process.typical_entropy,
      `GaussianWave.Process.wave_entropy_limit], #[
      `GaussianWave.Process.typical_scaled_outside,
      `GaussianWave.StarLaws.gaussian_off_excluded,
      `GaussianWave.StarLaws.spherical_zero,
      `GaussianWave.Expanding.excluded,
      `GaussianWave.Expanding.exceptions]),
    (`GaussianWave.Process.typical_scaled_outside, #[
      `GaussianWave.StarLaws.spherical_zero,
      `GaussianWave.StarLaws.gaussian_off_excluded,
      `GaussianWave.StarLaws.swap_variances,
      `GaussianWave.Types.swapped_equal,
      `GaussianWave.Process.typical_markov,
      `GaussianWave.Process.planes_at_max], #[]),
    (`GaussianWave.independent_1_16, #[
      `GaussianWave.theorem_1_16,
      `GaussianWave.Process.typical_gaussian,
      `GaussianWave.Process.typical_scaled_outside,
      `GaussianWave.Types.Parts.field_along], #[]),
    (`GaussianWave.theorem_1_15, #[
      `GaussianWave.Process.typical_markov,
      `GaussianWave.Process.level_comparison,
      `GaussianWave.Process.typical_entropy,
      `GaussianWave.Process.wave_entropy_limit], #[
      `GaussianWave.Expanding.excluded,
      `GaussianWave.Expanding.exceptions]),
    (`GaussianWave.Types.Parts.theorem_1_9_i, #[
      `GaussianWave.Process.typical_scaled_outside,
      `GaussianWave.StarLaws.swap_variances,
      `GaussianWave.Types.swapped_equal,
      `GaussianWave.Types.Parts.Model.center_new,
      `GaussianWave.Types.Parts.centered_limit,
      `GaussianWave.Types.Parts.Model.no_bad_new], #[
      `GaussianWave.Types.Parts.Model.TailCondition,
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis]),
    (`GaussianWave.theorem_1_9, #[
      `GaussianWave.Process.typical_scaled_outside,
      `GaussianWave.Types.Parts.Model.no_bad_new,
      `GaussianWave.Types.Parts.EverySize.configuration_basis], #[
      `GaussianWave.Types.Parts.Model.TailCondition,
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis]),
    (`GaussianWave.SimpleBase.lift, #[
      `GaussianWave.Types.Parts.lift_model,
      `GaussianWave.Process.typical_scaled_outside,
      `GaussianWave.Types.Parts.Model.no_bad_new], #[]),
    (`GaussianWave.Process.heated_zero_edge, #[
      `GaussianWave.Regression.actual_correlation,
      `GaussianWave.Regression.normalize,
      `GaussianWave.Process.heated_regressions,
      `GaussianWave.Process.CenteredSolution.reverse_on_path], #[
      `GaussianWave.Expanding.exceptions]),
    (`GaussianWave.Types.Parts.EverySize.conditional_transfer, #[
      `GaussianWave.Types.Parts.SingleScale.two_moments,
      `GaussianWave.Types.Parts.SingleScale.damping_bound,
      `GaussianWave.Types.Parts.SingleScale.gap_modulus,
      `GaussianWave.Types.Parts.Model.nearest_small,
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis], #[
      `GaussianWave.Types.Parts.Model.TailCondition]),
    (`GaussianWave.Types.Parts.EverySize.scale_one, #[
      `GaussianWave.Types.Parts.Model.nearest_small,
      `GaussianWave.Types.Parts.Model.TailCondition], #[
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis]),
    (`GaussianWave.Types.Parts.EverySize.gaussian_superposition, #[
      `GaussianWave.Types.Parts.local_projection,
      `GaussianWave.TypedTree.projection_ratio], #[
      `GaussianWave.Types.Parts.Model.CommonScaleHypothesis,
      `GaussianWave.Types.Parts.Model.TailCondition]),
    (`GaussianWave.bipartite_zero_process, #[
      `GaussianWave.Types.Parts.field_along,
      `GaussianWave.Process.scale_types,
      `GaussianWave.Process.typical_gaussian], #[
      `GaussianWave.Expanding.excluded,
      `GaussianWave.Expanding.exceptions])]
  for (root, required, excluded) in checks do
    unless edges.contains root do throwError "Unknown theorem {root}"
    let mut seen : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      unless seen.contains n do
        seen := seen.insert n
        stack := stack ++ edges.getD n #[]
    for n in required do
      unless seen.contains n do throwError "Missing dependency {n} for {root}"
    for n in excluded do
      unless edges.contains n do throwError "Unknown exclusion {n}"
      if seen.contains n then throwError "Unexpected dependency {n} for {root}"
    logInfo m!"{root} passed ({seen.toList.length} project constants in its dependency graph)"
  logInfo m!"Verified {checks.size} dependency sets across {edges.size} project constants."
