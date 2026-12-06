# LeanVerifiedOptimization

Certified global optimization in Lean 4: exact rational interval arithmetic,
guillotine subdivision certificates, and soundness theorems that turn a
kernel-checked certificate into infeasibility of a polynomial constraint
system or a global bound on an objective. Intended as a shared base for exact
work on the Tammes, spherical covering and circle packing problems.

Status: v0 targets are stated, not yet proved.

- `Goal.lean`: frozen definitions and target theorems (with `sorry`).
- `INDEX.md`: the assets to reuse, with exact declarations and lines.
- `LeanVerifiedOptimization/`: proved library (no `sorry`), including the
  regression certificate data in `Regression/`.
- `scripts/gen_cert.py`: untrusted certificate generator.
- `scripts/Axioms.lean`: axiom check of the finished theorems.

Built on Lean v4.35.0 and Mathlib v4.35.0, reusing the interval arithmetic of
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry)
(Apache-2.0). License: Apache-2.0.
