# INDEX: LeanVerifiedOptimization v0

Read this file and `Goal.lean`, then start proving. Do not survey other
repositories: everything needed is listed here with exact names and lines.
Paths are relative to this repository; dependencies live in `.lake/packages/`.

## Pins (do not change)

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| Mathlib | `v4.35.0` = `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| LeanComputationalGeometry (LCG) | `c7fbe4930c9d5ae1476f559c3ad2eac59d81fee6`, Apache-2.0, git dependency |
| `Goal.lean` SHA-256 | `64d4d8080f9e7b90feb99fce686e6ce9298810ecb9ce5a728f2e46b885c6130a` |

Only `LeanComputationalGeometry.Interval.Arith` is built from LCG (about
10 s). Build commands are wrapped in the resource limit used on this machine:
`systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p CPUQuota=800% -- lake build`.

## Core statement (what v0 proves)

If a finite guillotine subdivision of a rational box, with one interval
exclusion per leaf, passes `check`, then the constraint system has no real
solution in the box (`Goal.check_sound`). Lower bounds and the bracket of the
global minimum follow by adding the constraint `f < t`
(`Goal.lowerBound_of_check`, `Goal.exists_min_bracket`).

## Plan per target theorem (Goal.lean lines)

| Goal theorem | Line | Status | Proof route |
|---|---|---|---|
| `refutedOn_sound` | 179 | new, short | `cases c.rel`; `IExpr.ieval_mem` gives `lo ≤ eval ≤ hi`; cast with `exact_mod_cast`; `linarith` |
| `inBox_cut` | 184 | adapter | copy the proof of LCG `inBox_split` (BranchBound.lean 56–70), with `le_total x i m` in place of the midpoint |
| `check_sound` | 190 | new, core | induction on `Cert` generalizing `B`; leaf: `S[k]? = some c` gives `c ∈ S` (`List.getElem?_eq_some_iff`, `List.getElem_mem`), then `refutedOn_sound`; node: `split_ifs`, `inBox_cut`. Shape of LCG `provePos_sound` (98–110) |
| `check_rejects_feasible` | 196 | corollary | `Bool.eq_false_iff`; `check_sound` makes `feasibleSet` empty, contradiction with `hx` |
| `checkPoint_sound` | 201 | new, short | `List.all_eq_true`, `List.mem_finRange`; point box `fun i => Ival.const (q i)` and `Ival.const_mem`; then `ieval_mem` |
| `lowerBound_of_check` | 207 | corollary | by contradiction: `x` with `f x < t` lies in `feasibleSet B (belowConstraint f t :: S)`; `IExpr.eval_sub`; `check_sound` |
| `exists_min_bracket` | 215 | new, medium | see "Compactness" below |
| `tammes3_reduced`, `square3_points` | 230, 239 | new, bridge | see "Regression" below |
| `toy_*` (5 tests) | 264–286 | data | `decide +kernel` for 4 of them; `toy_rejects_feasible` from `check_rejects_feasible` with `x = fun _ => 1/2` (or `checkPoint_sound` with `q = fun _ => 1/2`) |

Write the proofs in `LeanVerifiedOptimization/*.lean` as
`theorem X : type_of% @VerifiedOptimization.Goal.X := by …` in namespace
`VerifiedOptimization.Proved` (checked to work), and import each file from
`LeanVerifiedOptimization.lean`. `type_of%` binds the implicit arguments too:
start with `intro`.

## Reused assets: LCG `Interval/Arith.lean` (use as is)

Path `.lake/packages/LeanComputationalGeometry/LeanComputationalGeometry/Interval/Arith.lean`,
`import LeanComputationalGeometry.Interval.Arith` (already imported by `Goal.lean`),
namespace `ComputationalGeometry.Interval`.

| Use | Declaration | Signature (abridged) | Lines |
|---|---|---|---|
| interval | `Ival` | `structure Ival where lo : ℚ; hi : ℚ` (may be empty) | 37–40 |
| membership | `Ival.Mem` | `(I.lo : ℝ) ≤ x ∧ x ≤ I.hi` | 45 |
| point interval | `Ival.const`, `Ival.const_mem` | `(const q).Mem q` | 54, 72 |
| operations | `Ival.add/neg/sub/mul/sq` | exact rational, `sq` tight | 56–70 |
| expression | `IExpr n` | `const q / var i / add / neg / mul / sq` | 195–202 |
| real value | `IExpr.eval` | `IExpr n → (Fin n → ℝ) → ℝ`, noncomputable, by recursion | 209–215 |
| interval value | `IExpr.ieval` | `IExpr n → (Fin n → Ival) → Ival` | 218–224 |
| box membership | `IExpr.InBox` | `∀ i, (B i).Mem (x i)` | 227 |
| **enclosure** | `IExpr.ieval_mem` | `(e : IExpr n) (hx : InBox B x) : (e.ieval B).Mem (e.eval x)` | 230–238 |
| subtraction | `IExpr.sub`, `IExpr.eval_sub` | `(sub a b).eval x = a.eval x - b.eval x` | 259–264 |
| not needed in v0 | `ieval_mono`, `ieval_nonempty`, `Ival.Sub` | isotonicity | 241–257 |

Constraints: `IExpr` has no subtraction or power constructors (`sub` is
`add a (neg b)`, powers are `sq`/`mul`); `eval` unfolds by `simp [IExpr.eval]`.
Do not add constructors: `Goal.lean` and LCG are frozen.

Pattern file (read only if stuck):
`.../Interval/BranchBound.lean`: `inBox_split` 56–70 (uses
`Function.update_of_ne`, `subst`), `provePos_sound` 98–110 (structural
recursion with `split_ifs`, `Bool.and_eq_true`, `Bool.or_eq_true`).

## Mathlib (v4.35.0)

| Use | Declaration | File:line |
|---|---|---|
| min exists | `IsCompact.exists_isMinOn (hs : IsCompact s) (ne_s : s.Nonempty) (hf : ContinuousOn f s) : ∃ x ∈ s, IsMinOn f s x` | Topology/Order/Compact.lean:228 |
| box compact | `isCompact_univ_pi (h : ∀ i, IsCompact (s i)) : IsCompact (pi univ s)` | Topology/Compactness/Compact.lean:1172 |
| interval compact | `isCompact_Icc : IsCompact (Icc a b)` | Topology/Order/Compact.lean |
| closed subset | `IsCompact.of_isClosed_subset (hs : IsCompact s) (ht : IsClosed t) (h : t ⊆ s)` | Topology/Compactness/Compact.lean:105 |
| closed sets | `isClosed_le` (OrderClosed.lean:447), `isClosed_eq` (Separation/Hausdorff.lean:492), `IsClosed.inter` (Basic.lean:176), `isClosed_biInter` (Basic.lean:162) | Topology/… |
| coordinates | `continuous_apply (i) : Continuous fun p => p i` | Topology/Constructions.lean:775 |
| update | `Function.update_self`, `Function.update_of_ne` | Logic/Function/Basic |
| lists | `List.getElem?_eq_some_iff`, `List.getElem_mem`, `List.all_eq_true`, `List.mem_finRange` | core/Batteries |

## Compactness (for `exists_min_bracket`)

New lemmas, none exists anywhere in the dependencies:
1. `IExpr.continuous_eval (e : IExpr n) : Continuous e.eval`: induction on
   `e`, `continuous_const`, `continuous_apply`, `.add`, `.neg`, `.mul`, `.pow 2`.
2. `{x | InBox B x} = Set.pi univ (fun i => Icc ((B i).lo : ℝ) (B i).hi)`,
   hence compact.
3. For `S.IsClosed`, `{x | S.Holds x}` is closed: `cases c.rel` gives
   `isClosed_le` or `isClosed_eq` with `continuous_eval`; the `lt` case is
   excluded by `hS`. Intersect over `c ∈ S` (`isClosed_biInter` after
   rewriting the set, or induction on the list).
4. Nonempty by `checkPoint_sound`; minimum by `exists_isMinOn`;
   `t ≤ f x*` by `lowerBound_of_check`; `f x* ≤ f q` by `IsMinOn`.

## Regression (Goal section C)

Data, generated by `scripts/gen_cert.py` and kept in the library:

| File | Defines | Size | Kernel check |
|---|---|---|---|
| `LeanVerifiedOptimization/Regression/Tammes3Data.lean` | `Regression.tammes3Sys : System 5`, `tammes3Box`, `tammes3Cert` | 110 leaves, depth 18 | passes |
| `LeanVerifiedOptimization/Regression/Square3Data.lean` | `Regression.square3Sys : System 6`, `square3Box`, `square3Cert` | 468 leaves, depth 22 | passes |

Measured 2026-12-06: `check …Sys …Cert …Box = true := by decide +kernel`
with `set_option maxRecDepth 100000`, both in about 13 s and 2.3 GB.
Variable order: Tammes `![y₁, y₃, z₁, z₂, z₃]`, box `[-1, 1]⁵`, constraints
in the order sphere y (eq), sphere z (eq), `y₃ + 11/20 ≤ 0`,
`z₃ + 11/20 ≤ 0`, `y₁z₁ + y₃z₃ + 11/20 ≤ 0`. Square
`![a₁, b₁, a₂, b₂, a₃, b₃]`, box `[0, 1]⁶`, constraints
`11/10 − d²ᵢⱼ ≤ 0` for (1,2), (1,3), (2,3).

Bridge, for each theorem: apply `Proved.check_sound` to the data, then show
the point `![…]` is in `feasibleSet`:
- `InBox`: `Fin.forall_fin_succ` or `intro i; fin_cases i`, then
  `simp [Ival.Mem, …Box]`. For Tammes, `-1 ≤ y₁ ≤ 1` from `hy` by
  `nlinarith [sq_nonneg y₃]` (similarly for z).
- `Holds`: `simp [System.Holds, Constraint.Holds, …Sys, IExpr.eval, IExpr.sub]`,
  then `linarith`/`nlinarith`/`ring_nf` on each constraint.
If the data must be regenerated: `python3 scripts/gen_cert.py tammes3 --lean <file>`
(and `square3`). Do not edit the data by hand.

## Negative tests (Goal section D)

Toy system `x² − x + 3/5 ≤ 0` on `[0, 1]`. Checked by `#eval` on 2026-12-06:
the valid certificate gives `true`; an uncut right half, leaf index 1,
cut coordinate 1, and the feasible variant `x² − x + 1/5` give `false`. A
missing region cannot be expressed in the tree format (each node covers its
box by construction), so "incomplete subdivision" means a leaf whose box is
not excluded.

## Not used in v0 (inventory, for later missions)

| Asset | Where (commit) | Status | Why not in v0 |
|---|---|---|---|
| `ldlOK`, `posSemidef_of_ldlOK`, `sos_nonneg_of_ldlOK` | LeanGeodesy `65757cd`, `LeanGeodesy/Spherical/Certificate.lean` 60–116 | proved, rational checker | SOS/PSD is a future extension |
| `lp_weak_duality`, `lp_infeasible` (Farkas), `lpDualOK_sound` | same file 119–161 | proved | useful as a second leaf type (linear relaxation); not required for the regression |
| `trace_mul_nonneg`, `sdp_weak_duality` | same file 164–188 | proved | SDP is a future extension |
| `checkCover`, `CoverTree` (face-subdivision covering checker) | LeanGeodesy `Spherical/CoveringCert.lean` | proved, special purpose | covering-radius specific; same guillotine idea |
| `provePos`, `lowerBound`, `min_bracket` | LCG `Interval/BranchBound.lean` | proved | one expression, midpoint splits only; v0 needs systems and arbitrary cuts |
| `exists_optimal_sep`, `maxSeparation`, `isCompact_feasiblePackingData` | LCG `Extremal/Packing/Compactness.lean` | proved | packing-specific existence; v0 states existence for any closed system |
| `checkCirclePacking_sound` | LCG `Extremal/Packing/Certificate.lean` 39–106 | proved | feasibility (lower-bound) certificates for packings, not infeasibility |
| Mathlib `Matrix.PosSemidef`, `Matrix.LDL` (noncomputable), cone duality `ProperCone.hyperplane_separation` | Mathlib | available | not needed in v0 |
| Mathlib `Polynomial.sturmSeq` | `Algebra/Polynomial/Sturm/Sequence.lean` | definitions only, no root count | real root isolation is not in Mathlib |
| `MvPolynomial` evaluation | Mathlib | available | `IExpr` suffices; a bridge `IExpr → MvPolynomial ℚ` is a later option |

Not found anywhere (would be new): interval Newton, Taylor models,
algebraic-number arithmetic with certified root isolation, symmetry
reduction lemmas for point configurations, contact-graph enumeration.
