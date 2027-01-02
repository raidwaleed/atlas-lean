/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Ring

/-! # Ruelle products over primitive periodic orbits

The orbit data are inputs. Use one index for each primitive orbit, not for each period value
or each traversal. Distinct orbits can have equal periods. For a flat bundle, `U p` represents
the holonomy around that orbit. The formulas also make sense for arbitrary square matrices.

These relations describe the product only where it converges absolutely. They do not assert
an entropy bound or assign values by meromorphic continuation.
-/

noncomputable section

namespace MathlibExt.Dynamics

open Matrix

variable {P Q : Type*} {r t : ℕ}

/-- The twisted factor for a primitive orbit `p` of period `L p` with holonomy matrix `U p`
at the complex argument `s`. The factor is the determinant itself, not its reciprocal. -/
@[expose] public def ruelleFactor (L : P → ℝ) (U : P → Matrix (Fin r) (Fin r) ℂ)
    (s : ℂ) (p : P) : ℂ :=
  (1 - Complex.exp (-s * L p) • U p).det

/-- The twisted Ruelle product over the primitive orbits indexed by `P` has value `v` at `s`
if the periods are positive, the norms of the differences of its factors from `1` are summable,
and the product of `det(I - exp(-s L p) • U p)` over those orbits converges to `v`. -/
@[expose] public def ruelleProduct (L : P → ℝ) (U : P → Matrix (Fin r) (Fin r) ℂ)
    (s v : ℂ) : Prop :=
  (∀ p, 0 < L p) ∧ Summable (fun p => ‖ruelleFactor L U s p - 1‖) ∧
    HasProd (ruelleFactor L U s) v

/-- The untwisted Ruelle product has value `v` at `s` if the primitive periods `L p` are
positive, the norms of `exp(-s L p)` are summable, and the product of `1 - exp(-s L p)` over
all primitive orbits converges to `v`. -/
@[expose] public def untwistedProduct (L : P → ℝ) (s v : ℂ) : Prop :=
  (∀ p, 0 < L p) ∧ Summable (fun p => ‖Complex.exp (-s * L p)‖) ∧
    HasProd (fun p => 1 - Complex.exp (-s * L p)) v

variable {L : P → ℝ} {U V : P → Matrix (Fin r) (Fin r) ℂ} {s v w : ℂ}

/-- At any complex `s`, conjugate representatives of the holonomy at `p` give the same
Ruelle factor for any period function `L`. -/
public theorem ruelleFactor_eq_of_isConj (L : P → ℝ) (s : ℂ) {p : P}
    (h : IsConj (U p) (V p)) : ruelleFactor L U s p = ruelleFactor L V s p := by
  obtain ⟨C, hC⟩ := h
  unfold ruelleFactor
  rw [← det_units_conj C, mul_sub, mul_one, Matrix.mul_smul, hC.eq, sub_mul,
    Units.mul_inv, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, mul_one]

/-- For fixed periods, replacing each holonomy by a conjugate independently preserves
both absolute convergence and the value of the Ruelle product. -/
public theorem ruelleProduct_congr (h : ∀ p, IsConj (U p) (V p)) :
    ruelleProduct L U s v ↔ ruelleProduct L V s v := by
  have hf : ruelleFactor L U s = ruelleFactor L V s :=
    funext fun p => ruelleFactor_eq_of_isConj L s (h p)
  simp only [ruelleProduct, hf]

/-- Reindexing both periods and holonomies by any equivalence of orbit types preserves
both absolute convergence and the value of the twisted product. -/
public theorem ruelleProduct_reindex (e : Q ≃ P) :
    ruelleProduct (L ∘ e) (U ∘ e) s v ↔ ruelleProduct L U s v := by
  exact and_congr (e.forall_congr_right (q := fun p => 0 < L p))
    (and_congr (e.summable_iff (f := fun p => ‖ruelleFactor L U s p - 1‖))
      (e.hasProd_iff (f := ruelleFactor L U s) (a := v)))

/-- For any periods and complex argument, the one-dimensional trivial holonomy gives
precisely the untwisted product, with the same absolute convergence condition. -/
public theorem ruelleProduct_trivial_iff :
    ruelleProduct L (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) s v ↔
      untwistedProduct L s v := by
  have hf : ruelleFactor L (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) s =
      fun p => 1 - Complex.exp (-s * L p) := by
    funext p
    simp [ruelleFactor]
  simp only [ruelleProduct, hf, sub_sub_cancel_left, norm_neg, untwistedProduct]

/-- Positive primitive periods and summability of the norms of the twisted factors minus
one at `s` suffice for existence and uniqueness of the product value there. -/
public theorem existsUnique_ruelleProduct (hL : ∀ p, 0 < L p)
    (hs : Summable (fun p => ‖ruelleFactor L U s p - 1‖)) :
    ∃! v, ruelleProduct L U s v := by
  have hm : Multipliable (ruelleFactor L U s) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hs
  exact ⟨_, ⟨hL, hs, hm.hasProd⟩, fun _ h => h.2.2.unique hm.hasProd⟩

/-- For positive primitive periods, summable norms of the exponential weights at `s`
give a unique untwisted product value at `s`. -/
public theorem existsUnique_untwistedProduct (hL : ∀ p, 0 < L p)
    (hs : Summable (fun p => ‖Complex.exp (-s * L p)‖)) :
    ∃! v, untwistedProduct L s v := by
  have hp := (multipliable_one_sub_of_summable hs).hasProd
  exact ⟨_, ⟨hL, hs, hp⟩, fun _ h => h.2.2.unique hp⟩

/-- Given positive primitive periods and absolute summability of the factor deviations
at every `s` with `h < s.re`, there is exactly one function on that right half-plane whose
values satisfy the twisted Ruelle product. No particular abscissa `h` is assumed to work. -/
public theorem existsUnique_ruelleProduct_on_halfPlane (h : ℝ) (hL : ∀ p, 0 < L p)
    (hs : ∀ s : ℂ, h < s.re → Summable (fun p => ‖ruelleFactor L U s p - 1‖)) :
    ∃! Z : {s : ℂ // h < s.re} → ℂ,
      ∀ s : {s : ℂ // h < s.re}, ruelleProduct L U s (Z s) := by
  have hv (s : {s : ℂ // h < s.re}) := existsUnique_ruelleProduct hL (hs s s.property)
  obtain ⟨Z, hZ⟩ := forall_existsUnique_iff.mp hv
  exact ⟨Z, fun _ => hZ.mpr rfl, fun _ hg => funext fun s => (hZ.mp (hg s)).symm⟩

/-- For positive primitive periods, suppose the real weights `exp(-σ L p)` are summable for
all real `σ > h`. The untwisted product then defines a unique complex-valued function on
`h < re s`. The required summability is a hypothesis, not a growth estimate for the orbits. -/
public theorem existsUnique_untwistedProduct_on_halfPlane (h : ℝ) (hL : ∀ p, 0 < L p)
    (hs : ∀ σ : ℝ, h < σ → Summable (fun p => Real.exp (-σ * L p))) :
    ∃! Z : {s : ℂ // h < s.re} → ℂ,
      ∀ s : {s : ℂ // h < s.re}, untwistedProduct L s (Z s) := by
  simp_rw [← ruelleProduct_trivial_iff]
  apply existsUnique_ruelleProduct_on_halfPlane h hL
  intro s hσ
  simpa [ruelleFactor, sub_sub_cancel_left, Complex.norm_exp] using hs s.re hσ

/-- For a finite family of primitive orbits, the Ruelle product is equivalent to positivity
of all periods and equality of `v` to the finite product of twisted factors. -/
public theorem ruelleProduct_fintype_iff [Fintype P] :
    ruelleProduct L U s v ↔ (∀ p, 0 < L p) ∧ v = ∏ p, ruelleFactor L U s p := by
  have hp := hasProd_fintype (ruelleFactor L U s)
  constructor
  · exact fun h => ⟨h.1, h.2.2.unique hp⟩
  · rintro ⟨hL, rfl⟩
    exact ⟨hL, (hasSum_fintype _).summable, hp⟩

/-- When the primitive orbit type is empty, the twisted Ruelle product has value one
at every complex argument. -/
public theorem ruelleProduct_empty [IsEmpty P] (L : P → ℝ)
    (U : P → Matrix (Fin r) (Fin r) ℂ) (s : ℂ) : ruelleProduct L U s 1 :=
  ⟨fun p => isEmptyElim p, summable_empty, hasProd_empty⟩

/-- For any two holonomy families over the same orbits, the factor of the block diagonal
sum is the product of the factors, at every orbit and every complex argument. -/
public theorem ruelleFactor_directSum (L : P → ℝ) (U : P → Matrix (Fin r) (Fin r) ℂ)
    (W : P → Matrix (Fin t) (Fin t) ℂ) (s : ℂ) (p : P) :
    ruelleFactor L (fun q => reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks (U q) 0 0 (W q))) s p =
      ruelleFactor L U s p * ruelleFactor L W s p := by
  unfold ruelleFactor
  rw [← map_smul, ← map_one (reindexAlgEquiv ℂ ℂ finSumFinEquiv), ← map_sub,
    det_reindexAlgEquiv, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp only [smul_zero, neg_zero, add_zero, ← sub_eq_add_neg, det_fromBlocks_zero₂₁]

/-- If two twisted products over the same positive periods converge absolutely at `s` to
`v` and `w`, their direct sum converges absolutely at `s` to `v * w`. -/
public theorem ruelleProduct.directSum {W : P → Matrix (Fin t) (Fin t) ℂ}
    (hU : ruelleProduct L U s v) (hW : ruelleProduct L W s w) :
    ruelleProduct L (fun p => reindexAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks (U p) 0 0 (W p)))
      s (v * w) := by
  refine ⟨hU.1, ?_, (hU.2.2.mul hW.2.2).congr_fun (ruelleFactor_directSum L U W s)⟩
  -- The cross term is the diagonal of an absolutely summable family on P × P.
  have hcross : Summable (fun p => ‖(ruelleFactor L U s p - 1) * (ruelleFactor L W s p - 1)‖) :=
    (hU.2.1.mul_norm hW.2.1).comp_injective (i := fun p => (p, p))
      (fun _ _ h => congrArg Prod.fst h)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((hU.2.1.add hW.2.1).add hcross)
  intro p
  rw [ruelleFactor_directSum]
  generalize ruelleFactor L U s p = a
  generalize ruelleFactor L W s p = b
  rw [show a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) by ring]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

end MathlibExt.Dynamics
