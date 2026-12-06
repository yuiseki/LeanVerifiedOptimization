import Goal
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Soundness of the certificate checker

Proofs of the target theorems of `Goal.lean`, section B. Each statement is
`type_of%` of its target, so it cannot differ from the frozen statement.
-/

namespace VerifiedOptimization.Proved

open ComputationalGeometry.Interval
open ComputationalGeometry.Interval.IExpr

variable {n : ℕ}

/-- Exclusion soundness. -/
theorem refutedOn_sound : type_of% @VerifiedOptimization.Goal.refutedOn_sound := by
  intro n c B h x hx hc
  obtain ⟨e, r⟩ := c
  have hm := e.ieval_mem hx
  have h1 := hm.1
  have h2 := hm.2
  cases r <;>
    simp only [Constraint.refutedOn, Constraint.Holds, decide_eq_true_eq, Bool.or_eq_true] at h hc
  · have : (0 : ℝ) < ((e.ieval B).lo : ℝ) := by exact_mod_cast h
    linarith
  · have : (0 : ℝ) ≤ ((e.ieval B).lo : ℝ) := by exact_mod_cast h
    linarith
  · rcases h with h | h
    · have : (0 : ℝ) < ((e.ieval B).lo : ℝ) := by exact_mod_cast h
      linarith
    · have : ((e.ieval B).hi : ℝ) < 0 := by exact_mod_cast h
      linarith

/-- Coverage of one cut. -/
theorem inBox_cut : type_of% @VerifiedOptimization.Goal.inBox_cut := by
  intro n B x hx i m
  rcases le_total (x i) (m : ℝ) with h | h
  · left
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [cutLe, Function.update_self]
      exact And.intro (hx j).1 h
    · simp only [cutLe, Function.update_of_ne hj]
      exact hx j
  · right
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [cutGe, Function.update_self]
      exact And.intro h (hx j).2
    · simp only [cutGe, Function.update_of_ne hj]
      exact hx j

/-- Pointwise form of the main theorem, by recursion on the certificate. -/
theorem check_sound_aux (S : System n) :
    ∀ (c : Cert) (B : Fin n → Ival), check S c B = true →
      ∀ x, InBox B x → ¬ S.Holds x
  | .leaf k, B, h, x, hx, hS => by
    unfold check at h
    split at h
    · next c hk =>
      exact refutedOn_sound c B h x hx (hS c (List.mem_of_getElem? hk))
    · exact absurd h (by simp)
  | .split i m l r, B, h, x, hx, hS => by
    unfold check at h
    split_ifs at h with hi
    simp only [Bool.and_eq_true] at h
    rcases inBox_cut hx ⟨i, hi⟩ m with hl | hr
    · exact check_sound_aux S l _ h.1 x hl hS
    · exact check_sound_aux S r _ h.2 x hr hS

/-- **Main theorem.** -/
theorem check_sound : type_of% @VerifiedOptimization.Goal.check_sound := by
  intro n S c B h
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  exact check_sound_aux S c B h x hmem.1 hmem.2

/-- No false certificate. -/
theorem check_rejects_feasible : type_of% @VerifiedOptimization.Goal.check_rejects_feasible := by
  intro n S B x hx c
  by_contra h
  have h' : check S c B = true := by simpa using h
  have hempty := check_sound S c B h'
  rw [hempty] at hx
  exact (Set.mem_empty_iff_false x).mp hx

/-- Exactness of the point test. -/
theorem checkPoint_sound : type_of% @VerifiedOptimization.Goal.checkPoint_sound := by
  intro n B S q h
  simp only [checkPoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hs⟩ := h
  have hpt : InBox (fun i => Ival.const (q i)) (fun i => (q i : ℝ)) :=
    fun i => Ival.const_mem (q i)
  show InBox B _ ∧ S.Holds _
  refine And.intro (fun i => ?_) (fun c hc => ?_)
  · have := hb i (List.mem_finRange i)
    show ((B i).lo : ℝ) ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ ((B i).hi : ℝ)
    exact And.intro (by exact_mod_cast this.1) (by exact_mod_cast this.2)
  · have hh := hs c hc
    obtain ⟨e, r⟩ := c
    have hm := e.ieval_mem hpt
    have h1 := hm.1
    have h2 := hm.2
    cases r <;>
      simp only [Constraint.holdsAt, Constraint.Holds, decide_eq_true_eq, Bool.and_eq_true] at hh ⊢
    · have : ((e.ieval fun i => Ival.const (q i)).hi : ℝ) ≤ 0 := by exact_mod_cast hh
      linarith
    · have : ((e.ieval fun i => Ival.const (q i)).hi : ℝ) < 0 := by exact_mod_cast hh
      linarith
    · have ha : ((e.ieval fun i => Ival.const (q i)).lo : ℝ) = 0 := by exact_mod_cast hh.1
      have hb' : ((e.ieval fun i => Ival.const (q i)).hi : ℝ) = 0 := by exact_mod_cast hh.2
      linarith [le_antisymm (h2.trans hb'.le) (ha.ge.trans h1)]

/-- Global lower bound. -/
theorem lowerBound_of_check : type_of% @VerifiedOptimization.Goal.lowerBound_of_check := by
  intro n S f t c B h x hx
  by_contra hlt
  have hlt := not_le.mp hlt
  have hmem : x ∈ feasibleSet B (belowConstraint f t :: S) := by
    show InBox B x ∧ System.Holds (belowConstraint f t :: S) x
    refine And.intro hx.1 ?_
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · show (IExpr.sub f (.const t)).eval x < 0
      rw [IExpr.eval_sub]
      simp only [IExpr.eval]
      linarith
    · exact hx.2 c' hc'
  rw [check_sound _ c B h] at hmem
  exact (Set.mem_empty_iff_false x).mp hmem

/-- The real value of an expression is continuous in the variables. -/
theorem continuous_eval (e : IExpr n) : Continuous e.eval := by
  induction e with
  | const q => exact continuous_const
  | var i => exact continuous_apply i
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | sq a ha => exact ha.pow 2

/-- A rational box is compact. -/
theorem isCompact_box (B : Fin n → Ival) : IsCompact {x : Fin n → ℝ | InBox B x} := by
  have : {x : Fin n → ℝ | InBox B x} =
      Set.pi Set.univ (fun i => Set.Icc ((B i).lo : ℝ) ((B i).hi : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc]
    exact Iff.rfl
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The solution set of a system without strict constraints is closed. -/
theorem isClosed_holds (S : System n) (hS : S.IsClosed) :
    IsClosed {x : Fin n → ℝ | S.Holds x} := by
  have : {x : Fin n → ℝ | S.Holds x} = ⋂ c ∈ S, {x | c.Holds x} := by
    ext x
    simp [System.Holds]
  rw [this]
  refine isClosed_biInter fun c hc => ?_
  have hne := hS c hc
  obtain ⟨e, r⟩ := c
  cases r
  · exact isClosed_le (continuous_eval e) continuous_const
  · exact absurd rfl hne
  · exact isClosed_eq (continuous_eval e) continuous_const

/-- Global bracket of the minimum. -/
theorem exists_min_bracket : type_of% @VerifiedOptimization.Goal.exists_min_bracket := by
  intro n S hS f t c B h q hq
  have hK : IsCompact (feasibleSet B S) :=
    (isCompact_box B).inter_right (isClosed_holds S hS)
  have hqmem := checkPoint_sound B S q hq
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨_, hqmem⟩ (continuous_eval f).continuousOn
  exact ⟨x, hx, hmin, lowerBound_of_check S f t c B h x hx, isMinOn_iff.mp hmin _ hqmem⟩

end VerifiedOptimization.Proved
