import LeanVerifiedOptimization.Soundness
import LeanVerifiedOptimization.Regression.Tammes3Data
import LeanVerifiedOptimization.Regression.Square3Data

/-!
# Regression theorems (`Goal.lean`, section C)

Both are proved through `Proved.check_sound` with a certificate checked in
the kernel, so the two domains use the same checker.
-/

namespace VerifiedOptimization.Proved

open ComputationalGeometry.Interval
open ComputationalGeometry.Interval.IExpr
open VerifiedOptimization.Regression

set_option maxRecDepth 100000 in
/-- The kernel accepts the Tammes certificate. -/
theorem tammes3_check : check tammes3Sys tammes3Cert tammes3Box = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The kernel accepts the square certificate. -/
theorem square3_check : check square3Sys square3Cert square3Box = true := by
  decide +kernel

/-- Tammes, N = 3, reduced by rotation. -/
theorem tammes3_reduced : type_of% @VerifiedOptimization.Goal.tammes3_reduced := by
  intro y₁ y₃ z₁ z₂ z₃ hy hz hxy hxz hyz
  have hempty := check_sound tammes3Sys tammes3Cert tammes3Box tammes3_check
  have by1 : -1 ≤ y₁ ∧ y₁ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg y₃, sq_nonneg (y₁ + 1), sq_nonneg (y₁ - 1)]
  have by3 : -1 ≤ y₃ ∧ y₃ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg y₁, sq_nonneg (y₃ + 1), sq_nonneg (y₃ - 1)]
  have bz1 : -1 ≤ z₁ ∧ z₁ ≤ 1 := by
    constructor <;>
      nlinarith [sq_nonneg z₂, sq_nonneg z₃, sq_nonneg (z₁ + 1), sq_nonneg (z₁ - 1)]
  have bz2 : -1 ≤ z₂ ∧ z₂ ≤ 1 := by
    constructor <;>
      nlinarith [sq_nonneg z₁, sq_nonneg z₃, sq_nonneg (z₂ + 1), sq_nonneg (z₂ - 1)]
  have bz3 : -1 ≤ z₃ ∧ z₃ ≤ 1 := by
    constructor <;>
      nlinarith [sq_nonneg z₁, sq_nonneg z₂, sq_nonneg (z₃ + 1), sq_nonneg (z₃ - 1)]
  have hmem : (![y₁, y₃, z₁, z₂, z₃] : Fin 5 → ℝ) ∈ feasibleSet tammes3Box tammes3Sys := by
    show InBox tammes3Box _ ∧ System.Holds tammes3Sys _
    refine And.intro ?_ ?_
    · intro i
      fin_cases i <;> simp [Ival.Mem, tammes3Box] <;> tauto
    · intro c hc
      simp only [tammes3Sys, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        simp [Constraint.Holds, IExpr.eval] <;> linarith
  rw [hempty] at hmem
  exact (Set.mem_empty_iff_false _).mp hmem

/-- Three points in the unit square. -/
theorem square3_points : type_of% @VerifiedOptimization.Goal.square3_points := by
  intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hempty := check_sound square3Sys square3Cert square3Box square3_check
  have hmem : (![a₁, b₁, a₂, b₂, a₃, b₃] : Fin 6 → ℝ) ∈ feasibleSet square3Box square3Sys := by
    show InBox square3Box _ ∧ System.Holds square3Sys _
    refine And.intro ?_ ?_
    · intro i
      fin_cases i <;> simp [Ival.Mem, square3Box] <;> tauto
    · intro c hc
      simp only [square3Sys, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp [Constraint.Holds, IExpr.eval] <;> linarith
  rw [hempty] at hmem
  exact (Set.mem_empty_iff_false _).mp hmem

end VerifiedOptimization.Proved
