import LeanVerifiedOptimization.Soundness

/-!
# Negative tests on the toy system (`Goal.lean`, section D)
-/

namespace VerifiedOptimization.Proved

open ComputationalGeometry.Interval
open ComputationalGeometry.Interval.IExpr
open VerifiedOptimization.Goal

/-- Positive control. -/
theorem toy_accepted : type_of% @VerifiedOptimization.Goal.toy_accepted := by
  decide +kernel

/-- Incomplete subdivision is rejected. -/
theorem toy_rejects_incomplete :
    type_of% @VerifiedOptimization.Goal.toy_rejects_incomplete := by
  decide +kernel

/-- A leaf that names no constraint is rejected. -/
theorem toy_rejects_bad_index :
    type_of% @VerifiedOptimization.Goal.toy_rejects_bad_index := by
  decide +kernel

/-- A cut on a coordinate that does not exist is rejected. -/
theorem toy_rejects_bad_coordinate :
    type_of% @VerifiedOptimization.Goal.toy_rejects_bad_coordinate := by
  decide +kernel

/-- No certificate refutes the feasible toy system. -/
theorem toy_rejects_feasible : type_of% @VerifiedOptimization.Goal.toy_rejects_feasible := by
  intro c
  have hq : checkPoint toyBox toyFeasible (fun _ => 1 / 2) = true := by decide +kernel
  exact check_rejects_feasible toyFeasible toyBox (checkPoint_sound _ _ _ hq) c

end VerifiedOptimization.Proved
