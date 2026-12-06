import LeanVerifiedOptimization

/-! Completion check. Every line must print exactly
`[propext, Classical.choice, Quot.sound]` (or a subset). This file does not
compile until every `Proved.*` theorem exists. Run:
`lake env lean scripts/Axioms.lean` -/

open VerifiedOptimization.Proved in
section
#print axioms refutedOn_sound
#print axioms inBox_cut
#print axioms check_sound
#print axioms check_rejects_feasible
#print axioms checkPoint_sound
#print axioms lowerBound_of_check
#print axioms exists_min_bracket
#print axioms tammes3_reduced
#print axioms square3_points
#print axioms toy_accepted
#print axioms toy_rejects_incomplete
#print axioms toy_rejects_bad_index
#print axioms toy_rejects_bad_coordinate
#print axioms toy_rejects_feasible
end
