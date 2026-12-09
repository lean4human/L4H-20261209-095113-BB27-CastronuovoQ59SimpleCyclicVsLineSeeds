-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.StatisticalMechanics.CellularAutomata.CastronuovoSeeds

open D5.S3.StatisticalMechanics.CellularAutomata.CastronuovoSeeds

private theorem castronuovoQuestion59_orbit_eq {C : Type} (F : C → C) (t : ℕ) (P : C) :
    CastronuovoQuestion59.orbit F t P = orbit F t P := by
  induction t with
  | zero => simp only [CastronuovoQuestion59.orbit, orbit]
  | succ t ih => simp only [CastronuovoQuestion59.orbit, orbit, ih]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, CastronuovoQuestion59.StronglyUniversal,
    CastronuovoQuestion59.StronglyCyclicUniversal, StronglyUniversal, StronglyCyclicUniversal,
    CastronuovoQuestion59.Complete, Complete, CastronuovoQuestion59.Realized, Realized,
    castronuovoQuestion59_orbit_eq] using! question_5_9
