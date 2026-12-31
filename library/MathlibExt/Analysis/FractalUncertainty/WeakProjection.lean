/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Ring

/-!
# Projection onto the range of a weak divergence

The test family need not carry any topology. Project a vector onto the closed space cut
out by the weak curl equations, preserving its divergence. Then project a scalar onto
the closure of the resulting divergences. Only the latter projection needs a norm bound.
-/

open scoped ComplexInnerProductSpace
open Set

namespace FractalUncertainty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α ι : Type*}
  [Fintype ι]

local notation "V" => PiLp 2 (fun _ : ι ↦ H)

private def closedFields (A : α → ι → H) : Submodule ℂ V where
  carrier := {q | ∀ f i j, ⟪A f i, q j⟫ = ⟪A f j, q i⟫}
  zero_mem' := by intro f i j; simp
  add_mem' := by
    intro q r hq hr f i j
    simp only [PiLp.add_apply, inner_add_right, hq f i j, hr f i j]
  smul_mem' := by
    intro c q hq f i j
    simp only [PiLp.smul_apply, inner_smul_right, hq f i j]

omit [Fintype ι] in
private lemma isClosed_fields (A : α → ι → H) : IsClosed (closedFields A : Set V) := by
  change IsClosed {q : V | ∀ f i j, ⟪A f i, q j⟫ = ⟪A f j, q i⟫}
  simp only [ofPred_forall]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (continuous_const.inner (PiLp.continuous_apply _ _ j))
      (continuous_const.inner (PiLp.continuous_apply _ _ i))

private def divergences (X : α → H) (T A : α → ι → H) : Submodule ℂ H where
  carrier := {g | ∃ q ∈ closedFields A, ∀ f, (∑ i, ⟪T f i, q i⟫) = -⟪X f, g⟫}
  zero_mem' := ⟨0, (closedFields A).zero_mem, fun f ↦ by simp⟩
  add_mem' := by
    rintro g h ⟨q, hq, hq'⟩ ⟨r, hr, hr'⟩
    refine ⟨q + r, (closedFields A).add_mem hq hr, fun f ↦ ?_⟩
    simp only [PiLp.add_apply, inner_add_right, Finset.sum_add_distrib, hq', hr', neg_add]
  smul_mem' := by
    rintro c g ⟨q, hq, hq'⟩
    refine ⟨c • q, (closedFields A).smul_mem c hq, fun f ↦ ?_⟩
    simp only [PiLp.smul_apply, inner_smul_right, ← Finset.mul_sum, hq', mul_neg]

variable [CompleteSpace H] {X : α → H} {T A : α → ι → H}

private lemma backward_mem (hc : ∀ f g i j, ⟪A f i, T g j⟫ = ⟪A f j, T g i⟫)
    (ha : ∀ f g i, ⟪T f i, X g⟫ = -⟪X f, A g i⟫) (g : α) (i : ι) :
    A g i ∈ divergences X T A := by
  classical
  let K := closedFields A
  let : CompleteSpace K := (isClosed_fields A).completeSpace_coe
  let v : V := PiLp.single 2 i (X g)
  let q := K.orthogonalProjectionOnto v
  refine ⟨q, q.property, ?_⟩
  intro f
  let u : V := WithLp.toLp 2 (T f)
  have hu : u ∈ K := fun h j k ↦ hc h f j k
  have he : ⟪u, (q : V)⟫ = ⟪u, v⟫ :=
    K.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, hu⟩ v
  rw [PiLp.inner_apply, PiLp.inner_apply] at he
  refine he.trans ?_
  rw [Finset.sum_eq_single i]
  · simpa [u, v] using ha f g i
  · intro j _ hj
    simp [v, hj]
  simp

/-- For tests `X f` with forward and backward data `T f i`, `A f i`, assume negative
adjointness on tests and symmetry of the mixed pairings. Suppose `B ≥ 0` and the squared
pairing of `x` with every weak divergence `g` of a weakly closed field `q` is at most
`B * ‖g‖²`. Then a correction `u` of squared norm at most `B` makes `x-u` orthogonal to
every backward test. -/
public theorem exists_weak_correction (hc : ∀ f g i j, ⟪A f i, T g j⟫ = ⟪A f j, T g i⟫)
    (ha : ∀ f g i, ⟪T f i, X g⟫ = -⟪X f, A g i⟫) (x : H) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ (g : H) (q : ι → H), (∀ f i j, ⟪A f i, q j⟫ = ⟪A f j, q i⟫) →
      (∀ f, (∑ i, ⟪T f i, q i⟫) = -⟪X f, g⟫) → ‖⟪x, g⟫‖ ^ 2 ≤ B * ‖g‖ ^ 2) :
    ∃ u : H, ‖u‖ ^ 2 ≤ B ∧ ∀ f i, ⟪A f i, x - u⟫ = 0 := by
  let M := divergences X T A
  let K := M.topologicalClosure
  let : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let u := K.orthogonalProjectionOnto x
  have he (w : H) (hw : w ∈ K) : ⟪w, (u : H)⟫ = ⟪w, x⟫ :=
    K.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hw⟩ x
  refine ⟨u, ?_, fun f i ↦ ?_⟩
  · have hset : IsClosed {g : H | ‖⟪x, g⟫‖ ^ 2 ≤ B * ‖g‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hu : ‖⟪x, (u : H)⟫‖ ^ 2 ≤ B * ‖(u : H)‖ ^ 2 := by
      refine (hset.closure_subset_iff (s := (M : Set H))).mpr ?_ u.property
      rintro g ⟨q, hq, hd⟩
      exact hb g q hq hd
    rw [← inner_conj_symm, Complex.norm_conj, ← he _ u.property, inner_self_eq_norm_sq_to_K,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq (‖(u : H)‖ ^ 2)] at hu
    rcases (sq_nonneg ‖(u : H)‖).eq_or_lt with hz | hz
    · exact hz.ge.trans hB
    exact le_of_mul_le_mul_right hu hz
  rw [inner_sub_right, he _ (M.le_topologicalClosure (backward_mem hc ha f i)), sub_self]

end FractalUncertainty
