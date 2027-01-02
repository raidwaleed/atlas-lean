/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.FunctionalAnalysis.FiniteRankSpectrum
import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointNormEigenvalue

/-!
# Truncating the positive and negative spectra separately

Index both lists from zero. A cut at `N` keeps positions strictly below `N`. No vector is
required to be a unit vector at a zero entry.
-/

namespace MathlibExt

open Filter InnerProductSpace Module
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "Op" => H →L[ℂ] H
local notation "ON" p:arg e:arg => Orthonormal ℂ (fun i : {j // 0 < p j} => e (Subtype.val i))

private def cut (p : ℕ → ℝ) (N i : ℕ) : ℝ := if i < N then p i else 0

private noncomputable def part (p : ℕ → ℝ) (e : ℕ → H) (N : ℕ) : Op :=
  ∑ j ∈ Finset.range N, (p j : ℂ) • rankOne ℂ (e j) (e j)

private theorem part_apply (p : ℕ → ℝ) (e : ℕ → H) (N : ℕ) (x : H) :
    part p e N x = ∑ j ∈ Finset.range N, ((p j : ℂ) * ⟪e j, x⟫_ℂ) • e j := by
  simp only [part, sum_apply, smul_apply, rankOne_apply, smul_smul]

private theorem part_selfAdjoint [CompleteSpace H] (p : ℕ → ℝ) (e : ℕ → H) (N : ℕ) :
    IsSelfAdjoint (part p e N) := by
  apply isSelfAdjoint_sum
  intro j _
  apply IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

private theorem rank_bound (p q : ℕ → ℝ) (e f : ℕ → H) (N : ℕ) :
    let S := LinearMap.range (part p e N - part q f N).toLinearMap
    FiniteDimensional ℂ S ∧ finrank ℂ S ≤ 2 * N := by
  classical
  intro S
  let s := (Finset.range N).image e ∪ (Finset.range N).image f
  have hs : S ≤ Submodule.span ℂ (s : Set H) := by
    rintro _ ⟨x, rfl⟩
    change part p e N x - part q f N x ∈ _
    rw [part_apply, part_apply]
    apply Submodule.sub_mem
    · exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem e hj)))
    · exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_union_right _ (Finset.mem_image_of_mem f hj)))
  refine ⟨Submodule.finiteDimensional_of_le hs, (Submodule.finrank_mono hs).trans ?_⟩
  refine (finrank_span_finset_le_card s).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_range N))
    (Finset.card_image_le.trans_eq (Finset.card_range N))

variable {p q : ℕ → ℝ} {e f : ℕ → H} {N : ℕ}

private theorem part_zero (hp : ∀ i, 0 ≤ p i) {x : H}
    (h : ∀ i, 0 < p i → ⟪e i, x⟫_ℂ = 0) (N : ℕ) : part p e N x = 0 := by
  rw [part_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  · simp [h i hi]

private theorem cut_eigen (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : ON p e)
    (hfe : ∀ j i, 0 < q j → 0 < p i → ⟪f j, e i⟫_ℂ = 0) (N i : ℕ) (hi : 0 < p i) :
    (part p e N - part q f N) (e i) = (cut p N i : ℂ) • e i := by
  rw [sub_apply, part_zero hq (fun j hj => hfe j i hj hi), sub_zero,
    part_apply]
  have off (j : ℕ) (hji : j ≠ i) : ((p j : ℂ) * ⟪e j, e i⟫_ℂ) • e j = 0 := by
    rcases (hp j).eq_or_lt with hj | hj
    · simp [← hj]
    · have hz : ⟪e j, e i⟫_ℂ = 0 := he.inner_eq_zero (i := ⟨j, hj⟩) (j := ⟨i, hi⟩)
        (fun h => hji (congrArg Subtype.val h))
      simp [hz]
  by_cases h : i < N
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h) (fun j _ => off j)]
    have hii : ⟪e i, e i⟫_ℂ = 1 := by
      simpa using (orthonormal_iff_ite.mp he ⟨i, hi⟩ ⟨i, hi⟩)
    rw [hii, mul_one, cut, ite_eq_left h]
  · rw [Finset.sum_eq_zero (fun j hj => off j (fun eq => h (eq ▸ Finset.mem_range.mp hj)))]
    simp [cut, h]

variable [CompleteSpace H]

-- An eigenvector of the cut with eigenvalue r > 0 has no component in any other fiber.
private theorem positive_cut (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (he : ON p e)
    {B : Op} (hB : IsSelfAdjoint B) (hdef : B = part p e N - part q f N)
    (heB : ∀ i, 0 < p i → B (e i) = (cut p N i : ℂ) • e i)
    (hfB : ∀ i, 0 < q i → (-B) (f i) = (cut q N i : ℂ) • f i)
    (r : ℝ) (hr : 0 < r) :
    Nat.card {j // cut p N j = r} = finrank ℂ (End.eigenspace B.toLinearMap (r : ℂ)) := by
  classical
  let J := {j // cut p N j = r}
  have hlt (j : J) : j.val < N := by
    by_contra hn
    exact hr.ne (by simpa [cut, hn] using j.property)
  have hpos (j : J) : 0 < p j.val := by
    have h : p j.val = r := by simpa [cut, hlt j] using j.property
    exact h.symm ▸ hr
  let : Finite J := Finite.of_injective (fun j : J => (⟨j.val, hlt j⟩ : Fin N))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let := Fintype.ofFinite J
  let v : J → H := fun j => e j.val
  have hon : Orthonormal ℂ v := he.comp (fun j : J => ⟨j.val, hpos j⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun i : {j // 0 < p j} => i.val) h))
  have hspace : End.eigenspace B.toLinearMap (r : ℂ) = Submodule.span ℂ (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      have heig : B x = (r : ℂ) • x := End.mem_eigenspace_iff.mp hx
      have orth {y : H} {s : ℝ} (h : B y = (s : ℂ) • y) (hne : s ≠ r) : ⟪y, x⟫_ℂ = 0 :=
        hB.isSymmetric.orthogonalFamily_eigenspaces (Complex.ofReal_injective.ne hne)
          ⟨y, End.mem_eigenspace_iff.mpr h⟩ ⟨x, hx⟩
      have hz : part q f N x = 0 := by
        refine part_zero hq (fun i hi => orth (s := -cut q N i) ?_ ?_) N
        · rw [Complex.ofReal_neg, neg_smul, ← hfB i hi, neg_apply, neg_neg]
        · unfold cut
          split <;> linarith
      apply (Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr hr.ne')).mp
      rw [← heig, hdef, sub_apply, hz, sub_zero, part_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : cut p N j = r
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      rcases (hp j).eq_or_lt with h | h
      · simp [← h]
      · simp [orth (heB j h) hj]
    · rintro _ ⟨j, rfl⟩
      apply End.mem_eigenspace_iff.mpr
      change B (e j.val) = (r : ℂ) • e j.val
      rw [heB _ (hpos j), j.property]
  rw [hspace, finrank_span_eq_card hon.linearIndependent, Nat.card_eq_fintype_card]

private theorem cut_order (h : Antitone p) (hp : ∀ i, 0 ≤ p i) (N : ℕ) :
    Antitone (cut p N) ∧ (∀ i, 0 ≤ cut p N i) ∧ Tendsto (cut p N) atTop (𝓝 0) := by
  refine ⟨?_, ?_, tendsto_const_nhds.congr' ?_⟩
  · intro i j hij
    by_cases hj : j < N
    · simpa [cut, hj, hij.trans_lt hj] using h hij
    · simp only [cut, ite_eq_right hj]
      split <;> simp [hp]
  · intro i
    unfold cut
    split <;> simp [hp]
  · filter_upwards [eventually_ge_atTop N] with j hj
    simp [cut, hj.not_gt]

-- The first omitted vector gives a lower bound. A residual eigenvalue larger in modulus
-- than this bound has its eigenvectors orthogonal to every vector on this side.
private theorem residual_side {D : Op} (hD : IsSelfAdjoint D) (h : Antitone p)
    (hp : ∀ i, 0 ≤ p i) (he : ON p e) (N : ℕ)
    (hd : ∀ i, 0 < p i → D (e i) = ((p i - cut p N i : ℝ) : ℂ) • e i) :
    p N ≤ ‖D‖ ∧ ∀ (r : ℝ) (x : H), D x = (r : ℂ) • x → p N < |r| →
      ∀ i, 0 < p i → ⟪e i, x⟫_ℂ = 0 := by
  constructor
  · rcases (hp N).eq_or_lt with hz | hpos
    · rw [← hz]; exact norm_nonneg _
    have hu : ‖e N‖ = 1 := he.norm_eq_one ⟨N, hpos⟩
    have := D.le_opNorm (e N)
    rw [hd N hpos, norm_smul, Complex.norm_real, hu, mul_one, mul_one] at this
    simpa [cut, Real.norm_of_nonneg (hp N)] using this
  · intro r x hx hr i hi
    have hne : p i - cut p N i ≠ r := by
      intro hri
      rw [← hri] at hr
      by_cases hlt : i < N
      · simp [cut, hlt, not_lt.mpr (hp N)] at hr
      · exact (h (le_of_not_gt hlt)).not_gt (by simpa [cut, hlt, abs_of_pos hi] using hr)
    exact hD.isSymmetric.orthogonalFamily_eigenspaces (Complex.ofReal_injective.ne hne)
      ⟨e i, End.mem_eigenspace_iff.mpr (hd i hi)⟩ ⟨x, End.mem_eigenspace_iff.mpr hx⟩

open Analysis.InnerProductSpace.CompactSelfAdjointNormEigenvalue
open Analysis.FunctionalAnalysis.FiniteRankSpectrum

/-- **Spectral truncation by sign.** Let `T` be compact and self-adjoint on a complex Hilbert
space. Let `p, q` list the positive eigenvalues of `T, -T` respectively, decreasing to zero
with eigenspace multiplicities and padded by zeros. At positive entries take corresponding
jointly orthonormal eigenvectors `e, f` of `T` with eigenvalues `p, -q`, whose common orthogonal
complement is the kernel and which give the two series for `T`.

Keeping the first `N` positions on each side gives a self-adjoint operator with finite-dimensional
range of dimension at most `2N` and the two lists cut off at `N` and padded by zeros. Ties follow
the supplied order. The operator norm error is exactly `max (p N) (q N)` with zero-based indices,
and the cuts converge in operator norm. The kernel condition suffices without using the series. -/
public theorem compact_spectral_truncation :
    let pos := fun (T : Op) (p : ℕ → ℝ) => Antitone p ∧ (∀ i, 0 ≤ p i) ∧
      Tendsto p atTop (𝓝 0) ∧ ∀ r : ℝ, 0 < r →
        Nat.card {j // p j = r} = finrank ℂ (End.eigenspace T.toLinearMap (r : ℂ))
    ∀ T : Op, IsCompactOperator T → IsSelfAdjoint T →
    ∀ p q : ℕ → ℝ, pos T p → pos (-T) q →
    ∀ e f : ℕ → H, ON p e → ON q f →
    (∀ i j, 0 < p i → 0 < q j → ⟪e i, f j⟫_ℂ = 0) →
    (∀ i, 0 < p i → T (e i) = (p i : ℂ) • e i) →
    (∀ i, 0 < q i → T (f i) = -(q i : ℂ) • f i) →
    (∀ x, T x = 0 ↔ (∀ i, 0 < p i → ⟪e i, x⟫_ℂ = 0) ∧
      (∀ i, 0 < q i → ⟪f i, x⟫_ℂ = 0)) →
    (∀ x, ∃ y z : H, HasSum (fun i => ((p i : ℂ) * ⟪e i, x⟫_ℂ) • e i) y ∧
      HasSum (fun i => ((q i : ℂ) * ⟪f i, x⟫_ℂ) • f i) z ∧ T x = y - z) →
    ∃ A : ℕ → Op, (∀ N, (∀ x, A N x =
        (∑ j ∈ Finset.range N, ((p j : ℂ) * ⟪e j, x⟫_ℂ) • e j) -
          ∑ j ∈ Finset.range N, ((q j : ℂ) * ⟪f j, x⟫_ℂ) • f j) ∧
      IsSelfAdjoint (A N) ∧ FiniteDimensional ℂ (LinearMap.range (A N).toLinearMap) ∧
      finrank ℂ (LinearMap.range (A N).toLinearMap) ≤ 2 * N ∧
      pos (A N) (fun j => if j < N then p j else 0) ∧
      pos (-A N) (fun j => if j < N then q j else 0) ∧
      ‖T - A N‖ = max (p N) (q N)) ∧ Tendsto A atTop (𝓝 T) := by
  intro pos T hc hT p q hp hq e f he hf hef hTe hTf hker _hexp
  obtain ⟨hmp, hp, hpl, _⟩ := hp
  obtain ⟨hmq, hq, hql, _⟩ := hq
  let A (N : ℕ) := part p e N - part q f N
  refine ⟨A, ?_⟩
  have hA (N) : IsSelfAdjoint (A N) := (part_selfAdjoint p e N).sub (part_selfAdjoint q f N)
  have heA (N i) (hi : 0 < p i) : A N (e i) = (cut p N i : ℂ) • e i :=
    cut_eigen hp hq he (fun j i hj hi => inner_eq_zero_symm.mp (hef i j hi hj)) N i hi
  have hneg (N) : -A N = part q f N - part p e N := neg_sub _ _
  have hfA (N i) (hi : 0 < q i) : (-A N) (f i) = (cut q N i : ℂ) • f i := by
    rw [hneg]
    exact cut_eigen hq hp hf hef N i hi
  have err (N) : ‖T - A N‖ = max (p N) (q N) := by
    let D := T - A N
    have hD : IsSelfAdjoint D := hT.sub (hA N)
    obtain ⟨hle, horth⟩ := residual_side hD hmp hp he N (by
      intro i hi
      rw [show D = T - A N from rfl, sub_apply, hTe i hi, heA N i hi, Complex.ofReal_sub,
        sub_smul])
    obtain ⟨hle', horth'⟩ := residual_side hD.neg hmq hq hf N (by
      intro i hi
      rw [show -D = -T - -A N by simp [D, sub_eq_add_neg, add_comm], sub_apply, neg_apply,
        hTf i hi, neg_smul, neg_neg, hfA N i hi, Complex.ofReal_sub, sub_smul])
    rw [norm_neg] at hle'
    refine le_antisymm ?_ (max_le hle hle')
    by_contra! h
    have hpos : 0 < ‖D‖ := (hp N).trans_lt ((le_max_left _ _).trans_lt h)
    have hcD : IsCompactOperator D :=
      hc.sub (isCompactOperator_of_finiteDimensional_range (rank_bound p q e f N).1)
    obtain ⟨r, x, hx, hDx, hr⟩ := exists_unit_eigenvector_real_eigenvalue D hD hcD
      (norm_pos_iff.mp hpos)
    change D x = (r : ℂ) • x at hDx
    have hx₁ := horth r x hDx (hr.symm ▸ (max_lt_iff.mp h).1)
    have hx₂ := horth' (-r) x (by rw [neg_apply, hDx, Complex.ofReal_neg, neg_smul])
      (by rw [abs_neg, hr]; exact (max_lt_iff.mp h).2)
    have hzero : D x = 0 := by
      change T x - (part p e N x - part q f N x) = 0
      rw [(hker x).mpr ⟨hx₁, hx₂⟩, part_zero hp hx₁, part_zero hq hx₂, sub_zero, sub_zero]
    have := congrArg norm (hDx.symm.trans hzero)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hr, hx, mul_one, norm_zero] at this
    exact hpos.ne' this
  constructor
  · intro N
    obtain ⟨hp₁, hp₂, hp₃⟩ := cut_order hmp hp N
    obtain ⟨hq₁, hq₂, hq₃⟩ := cut_order hmq hq N
    have rank := rank_bound p q e f N
    refine ⟨fun x => ?_, hA N, rank.1, rank.2,
      ⟨hp₁, hp₂, hp₃, positive_cut hp hq he (hA N) rfl (heA N) (hfA N)⟩,
      ⟨hq₁, hq₂, hq₃, positive_cut hq hp hf (hA N).neg (hneg N) (hfA N)
        (by rw [neg_neg]; exact heA N)⟩, err N⟩
    simp only [A, sub_apply, part_apply]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [max_self, ← err, norm_sub_rev] using hpl.max hql

end MathlibExt
