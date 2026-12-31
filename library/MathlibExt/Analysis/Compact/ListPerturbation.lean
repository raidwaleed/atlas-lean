/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import MathlibExt.Analysis.InnerProductSpace.CompactSpectral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith

/-!
# Perturbation of the two signed eigenvalue lists

Count the modes above each positive threshold in a Hilbert eigenbasis. If the counts
for two operators differ, a nonzero vector in the larger spectral subspace is
orthogonal to the smaller one. Comparing the two quadratic forms bounds the gap
between the thresholds.
-/

open Filter Topology Module
open scoped InnerProductSpace ComplexConjugate

namespace MathlibExt

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} {S T : H →L[ℂ] H}

private abbrev level (d : ι → ℝ) (r : ℝ) := {i | r ≤ d i}

private noncomputable abbrev modes (b : HilbertBasis ι ℂ H) (s : Set ι) :=
  Submodule.span ℂ (Set.range fun i : s ↦ b i)

private lemma modes_dim (b : HilbertBasis ι ℂ H) {s : Set ι} (hs : s.Finite) :
    finrank ℂ (modes b s) = s.ncard := by
  let _ := hs.fintype
  rw [← Set.fintypeCard_eq_ncard s]
  exact finrank_span_eq_card
    (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)

-- Restrict the coordinates of the second family to the span of the first.
private lemma separating_vector (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    {s : Set ι} {t : Set κ} (hs : s.Finite) (ht : t.Finite) (hlt : t.ncard < s.ncard) :
    ∃ x : H, x ≠ 0 ∧ (∀ i ∉ s, ⟪b i, x⟫_ℂ = 0) ∧ ∀ j ∈ t, ⟪c j, x⟫_ℂ = 0 := by
  let _ := ht.fintype
  let L : modes b s →ₗ[ℂ] (t → ℂ) :=
    LinearMap.pi fun j ↦ (innerSL ℂ (c j)).toLinearMap.comp (modes b s).subtype
  have hker : L.ker ≠ ⊥ := by
    intro he
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [modes_dim b hs, finrank_pi, Set.fintypeCard_eq_ncard] at h
    exact hlt.not_ge h
  rw [Ne, LinearMap.ker_eq_bot'] at hker
  push Not at hker
  obtain ⟨x, hx, hn⟩ := hker
  refine ⟨x, fun h ↦ hn (Subtype.ext h), ?_, fun j hj ↦ congrFun hx ⟨j, hj⟩⟩
  intro i hi
  have hle : modes b s ≤ (innerSL ℂ (b i)).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact b.orthonormal.inner_eq_zero (show i ≠ j.val from fun h ↦ hi (h ▸ j.prop))
  exact hle x.prop

private lemma form_sum (b : HilbertBasis ι ℂ H) (x y : H) (d : ι → ℝ)
    (h : ∀ i, ⟪b i, y⟫_ℂ = (d i : ℂ) * ⟪b i, x⟫_ℂ) :
    HasSum (fun i ↦ d i * ‖⟪b i, x⟫_ℂ‖ ^ 2) (⟪x, y⟫_ℂ).re := by
  convert! Complex.hasSum_re (b.hasSum_inner_mul_inner x y) using 1
  funext i
  have he : ⟪x, b i⟫_ℂ = conj ⟪b i, x⟫_ℂ := (inner_conj_symm ..).symm
  rw [h, mul_left_comm, he, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma norm_sum (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := form_sum b x x (fun _ ↦ 1) (by simp)
  have he : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [he, Complex.ofReal_one, one_mul] using h

variable [CompleteSpace H]

private lemma eigen_coord (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ H) (d : ι → ℝ)
    (he : ∀ i, T (b i) = (d i : ℂ) • b i) (x : H) (i : ι) :
    ⟪b i, T x⟫_ℂ = (d i : ℂ) * ⟪b i, x⟫_ℂ := by
  have h : ⟪T (b i), x⟫_ℂ = ⟪b i, T x⟫_ℂ := hT.isSymmetric _ _
  rw [← h, he, inner_smul_left, Complex.conj_ofReal]

private lemma threshold_gap (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (d : ι → ℝ) (e : κ → ℝ)
    (hd : ∀ i, S (b i) = (d i : ℂ) • b i) (he : ∀ i, T (c i) = (e i : ℂ) • c i)
    {r t : ℝ} (hr : (level d r).Finite) (ht : (level e t).Finite)
    (hlt : (level e t).ncard < (level d r).ncard) : r ≤ t + ‖S - T‖ := by
  obtain ⟨x, hx, hb, hc⟩ := separating_vector b c hr ht hlt
  have hlo : r * ‖x‖ ^ 2 ≤ (⟪x, S x⟫_ℂ).re := by
    apply hasSum_le _ ((norm_sum b x).mul_left r) (form_sum b x _ d (eigen_coord hS b d hd x))
    intro i
    by_cases hi : i ∈ level d r
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · simp [hb i hi]
  have hhi : (⟪x, T x⟫_ℂ).re ≤ t * ‖x‖ ^ 2 := by
    apply hasSum_le _ (form_sum c x _ e (eigen_coord hT c e he x)) ((norm_sum c x).mul_left t)
    intro i
    by_cases hi : i ∈ level e t
    · simp [hc i hi]
    · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
  have hdiff : (⟪x, S x⟫_ℂ).re - (⟪x, T x⟫_ℂ).re ≤ ‖S - T‖ * ‖x‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_right]
    calc
      (⟪x, (S - T) x⟫_ℂ).re ≤ ‖x‖ * ‖(S - T) x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖x‖ * (‖S - T‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((S - T).le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  rw [add_mul]
  linarith only [hlo, hhi, hdiff]

private abbrev finiteLevels (d : ι → ℝ) := ∀ r : ℝ, 0 < r → (level d r).Finite

-- At a positive eigenvalue the corresponding basis vectors span a finite-dimensional,
-- hence closed, subspace. Every other coordinate of an eigenvector vanishes.
private lemma multiplicity (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ H) (d : ι → ℝ)
    (hd : finiteLevels d) (he : ∀ i, T (b i) = (d i : ℂ) • b i) {r : ℝ} (hr : 0 < r) :
    {i | d i = r}.ncard = finrank ℂ (End.eigenspace T.toLinearMap (r : ℂ)) := by
  let s := {i | d i = r}
  have hs : s.Finite := (hd r hr).subset fun _ hi ↦ le_of_eq (Eq.symm hi)
  let _ := hs.to_subtype
  let _ : FiniteDimensional ℂ (modes b s) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [← modes_dim b hs]
  refine congrArg (fun V : Submodule ℂ H ↦ finrank ℂ V) ?_
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact End.mem_eigenspace_iff.mpr (by rw [← show d i.val = r from i.prop]; exact he i)
  · intro x hx
    have hx' : T x = (r : ℂ) • x := End.mem_eigenspace_iff.mp hx
    apply (modes b s).isClosed_of_finiteDimensional.mem_of_tendsto (b.hasSum_repr x)
    refine Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have h := eigen_coord hT b d he x i
      rw [hx', inner_smul_right, ← sub_eq_zero, ← sub_mul] at h
      have hne : (r : ℂ) ≠ d i := fun e ↦ hi (Complex.ofReal_inj.mp e.symm)
      rw [b.repr_apply_apply, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne), zero_smul]
      exact Submodule.zero_mem _

private lemma diagonal_data (hc : IsCompactOperator T) (hT : IsSelfAdjoint T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (d : ι → ℝ), finiteLevels d ∧
      ∀ i, T (b i) = (d i : ℂ) • b i := by
  obtain ⟨ι, b, μ, hf, he⟩ :=
    Analysis.InnerProductSpace.CompactSpectralWanted.compactNormal_hilbertBasis T hc hT.isStarNormal
  refine ⟨ι, b, fun i ↦ (μ i).re, fun r hr ↦ (hf r hr).subset ?_, ?_⟩
  · exact fun i hi ↦ le_trans hi (Complex.re_le_norm _)
  · intro i
    have hμ : End.HasEigenvalue T.toLinearMap (μ i) :=
      End.hasEigenvalue_of_hasEigenvector (x := b i)
        ⟨End.mem_eigenspace_iff.mpr (he i), b.orthonormal.ne_zero i⟩
    have hreal := Complex.conj_eq_iff_im.mp (hT.isSymmetric.conj_eigenvalue_eq_self hμ)
    have hcoe : ((μ i).re : ℂ) = μ i := by simpa [hreal] using Complex.re_add_im (μ i)
    rw [hcoe, he]

-- An entry is the largest positive threshold passed by more than j modes, or zero.
private lemma exists_entry {d : ι → ℝ} (hf : finiteLevels d) (j : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ r : ℝ, 0 < r → (r ≤ a ↔ j < (level d r).ncard) := by
  have lift (r : ℝ) (hr : 0 < r) (h : j < (level d r).ncard) :
      ∃ i, r ≤ d i ∧ j < (level d (d i)).ncard := by
    obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ d (hf r hr)
      ((Set.ncard_pos (hf r hr)).mp (Nat.zero_le j |>.trans_lt h))
    refine ⟨i, hi, h.trans_le (Set.ncard_le_ncard ?_ (hf _ (hr.trans_le hi)))⟩
    exact fun k hk ↦ hmin k hk
  by_cases h : ∃ ε : ℝ, 0 < ε ∧ j < (level d ε).ncard
  · obtain ⟨ε, hε, hj⟩ := h
    let s := {i | ε ≤ d i ∧ j < (level d (d i)).ncard}
    have hs : s.Finite := (hf ε hε).subset fun _ hi ↦ hi.1
    obtain ⟨k, hk, hmax⟩ := Set.exists_max_image s d hs (lift ε hε hj)
    refine ⟨d k, hε.le.trans hk.1, fun r hr ↦ ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩⟩
    · exact hk.2.trans_le (Set.ncard_le_ncard (fun i hi ↦ hle.trans hi) (hf r hr))
    · obtain ⟨i, hri, hi⟩ := lift r hr hlt
      rcases le_total ε r with h | h
      · exact hri.trans (hmax i ⟨h.trans hri, hi⟩)
      · exact h.trans hk.1
  · exact ⟨0, le_rfl, fun r hr ↦ iff_of_false hr.not_ge (fun hlt ↦ h ⟨r, hr, hlt⟩)⟩

private abbrev positiveList (T : H →L[ℂ] H) (p : ℕ → ℝ) :=
  Antitone p ∧ (∀ j, 0 ≤ p j) ∧ Tendsto p atTop (𝓝 0) ∧
    ∀ r : ℝ, 0 < r → Nat.card {j // p j = r} = finrank ℂ (End.eigenspace T.toLinearMap (r : ℂ))

private lemma fiber_size (d : ι → ℝ) {r : ℝ} (hf : (level d r).Finite) :
    {i | d i = r}.ncard = (level d r).ncard - {i | r < d i}.ncard := by
  have hsub : {i | r < d i} ⊆ level d r := fun i hi ↦ (show r < d i from hi).le
  rw [← Set.ncard_sdiff hsub (hf.subset hsub)]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, level, not_lt]
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩

private lemma exists_positive_list (hc : IsCompactOperator T) (hT : IsSelfAdjoint T) :
    ∃ p, positiveList T p := by
  obtain ⟨ι, b, d, hf, he⟩ := diagonal_data hc hT
  choose p hp h using exists_entry hf
  have hlevel (r : ℝ) (hr : 0 < r) : level p r = Set.Iio (level d r).ncard :=
    Set.ext fun j ↦ h j r hr
  refine ⟨p, ?_, hp, ?_, ?_⟩
  · intro i j hij
    rcases (hp j).eq_or_lt with hj | hj
    · exact hj ▸ hp i
    · exact (h i _ hj).mpr (hij.trans_lt ((h j _ hj).mp le_rfl))
  · refine tendsto_order.mpr ⟨fun r hr ↦ Eventually.of_forall fun j ↦ hr.trans_le (hp j), ?_⟩
    intro r hr
    filter_upwards [eventually_ge_atTop (level d r).ncard] with j hj
    exact lt_of_not_ge fun hle ↦ hj.not_gt ((h j r hr).mp hle)
  intro r hr
  let s := {i | r < d i}
  have hs : s.Finite := (hf r hr).subset fun i hi ↦ (show r < d i from hi).le
  have hstrict : {j | r < p j} = Set.Iio s.ncard := by
    ext j
    constructor
    · intro hj
      have hj' : r < p j := hj
      have hpos := hr.trans hj'
      exact ((h j _ hpos).mp le_rfl).trans_le
        (Set.ncard_le_ncard (fun _ hi ↦ hj'.trans_le hi) hs)
    · intro hj
      have hj' : j < s.ncard := hj
      obtain ⟨i, hi, hmin⟩ := Set.exists_min_image s d hs
        ((Set.ncard_pos hs).mp ((Nat.zero_le j).trans_lt hj'))
      have hpos := hr.trans (show r < d i from hi)
      have hsub : s ⊆ level d (d i) := fun k hk ↦ hmin k hk
      exact lt_of_lt_of_le hi ((h j _ hpos).mpr
        (hj'.trans_le (Set.ncard_le_ncard hsub (hf _ hpos))))
  have hfin : (level p r).Finite := hlevel r hr ▸ Set.finite_Iio _
  change {j | p j = r}.ncard = _
  rw [fiber_size p hfin, hlevel r hr, hstrict, Set.ncard_Iio_nat, Set.ncard_Iio_nat,
    ← multiplicity hT b d hf he hr, fiber_size d (hf r hr)]

private lemma level_sum {r : ℝ} (f : ι → ℝ) (hf : (level f r).Finite)
    {u : Finset ℝ} (hpos : ∀ a ∈ u, r ≤ a) (hm : Set.MapsTo f (↑hf.toFinset) (↑u)) :
    (level f r).ncard = ∑ a ∈ u, {i | f i = a}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ hf, Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, level,
    Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun e ↦ e.symm ▸ hpos a ha

-- Equal multiplicities imply equal counts above any positive threshold. Only finitely
-- many distinct values are involved at a fixed threshold.
private lemma level_count {d : ι → ℝ} {e : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : (level d r).Finite) (he : (level e r).Finite)
    (h : ∀ a : ℝ, 0 < a → {i | d i = a}.ncard = {i | e i = a}.ncard) :
    (level d r).ncard = (level e r).ncard := by
  classical
  let u := hd.toFinset.image d ∪ he.toFinset.image e
  have hpos (a : ℝ) (ha : a ∈ u) : r ≤ a := by
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact hd.mem_toFinset.mp hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact he.mem_toFinset.mp hi
  rw [level_sum d hd hpos (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem d hi)),
    level_sum e he hpos (fun i hi ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem e hi))]
  exact Finset.sum_congr rfl fun a ha ↦ h a (hr.trans_le (hpos a ha))

private lemma list_level (hT : IsSelfAdjoint T) (b : HilbertBasis ι ℂ H) (d : ι → ℝ)
    (hd : finiteLevels d) (he : ∀ i, T (b i) = (d i : ℂ) • b i)
    {p : ℕ → ℝ} (hp : positiveList T p) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    r ≤ p j ↔ j < (level d r).ncard := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.2.2.1.eventually_lt_const hr)
  have hs : (level p r).Finite := (Set.finite_Iio N).subset fun i hi ↦
    lt_of_not_ge fun h ↦ (hN i h).not_ge hi
  have heq : (level p r).ncard = (level d r).ncard := by
    apply level_count hr hs (hd r hr)
    intro a ha
    exact (hp.2.2.2 a ha).trans (multiplicity hT b d hd he ha).symm
  rw [← heq]
  constructor
  · intro h
    have hsub : Set.Iic j ⊆ level p r := fun _ hi ↦ h.trans (hp.1 hi)
    exact Nat.succ_le_iff.mp (by simpa using Set.ncard_le_ncard hsub hs)
  · intro h
    by_contra hn
    have hsub : level p r ⊆ Set.Iio j := fun i hi ↦
      lt_of_not_ge fun hji ↦ hn (le_trans hi (hp.1 hji))
    exact h.not_ge (by simpa using Set.ncard_le_ncard hsub (Set.finite_Iio j))

private lemma positive_le (hSc : IsCompactOperator S) (hTc : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) {p u : ℕ → ℝ}
    (hp : positiveList S p) (hu : positiveList T u) (j : ℕ) : p j ≤ u j + ‖S - T‖ := by
  by_contra! h
  obtain ⟨t, hut, ht⟩ := exists_between (show u j < p j - ‖S - T‖ by linarith)
  have htp := (hu.2.1 j).trans_lt hut
  have hj : 0 < p j := (add_nonneg (hu.2.1 j) (norm_nonneg _)).trans_lt h
  obtain ⟨ι, b, d, hd, hb⟩ := diagonal_data hSc hS
  obtain ⟨κ, c, e, he, hc⟩ := diagonal_data hTc hT
  have hlarge := (list_level hS b d hd hb hp j hj).mp le_rfl
  have hsmall := le_of_not_gt (mt (list_level hT c e he hc hu j htp).mpr hut.not_ge)
  have hgap := threshold_gap hS hT b c d e hb hc (hd _ hj) (he _ htp) (hsmall.trans_lt hlarge)
  linarith only [hgap, ht]

private lemma positive_abs (hSc : IsCompactOperator S) (hTc : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) {p u : ℕ → ℝ}
    (hp : positiveList S p) (hu : positiveList T u) (j : ℕ) : |p j - u j| ≤ ‖S - T‖ := by
  have hl := positive_le hSc hTc hS hT hp hu j
  have hr := positive_le hTc hSc hT hS hu hp j
  rw [norm_sub_rev] at hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For compact self-adjoint operators `S` and `T` on a complex Hilbert space, each
entry of the positive lists `p`, `u` and of the positive lists `q`, `v` for their
negatives changes by at most the operator norm of `S - T`. Each list is nonincreasing,
nonnegative, tends to zero and counts every positive eigenvalue with its eigenspace
dimension. Index `0` is the first entry. Zeros pad a finite list, irrespective of the
kernel dimension. The space may have finite dimension. -/
public theorem compact_signed_lists_lipschitz :
    let Op := H →L[ℂ] H
    let E := fun (T : Op) (r : ℝ) ↦ End.eigenspace T.toLinearMap (r : ℂ)
    let pos := fun (T : Op) (p : ℕ → ℝ) ↦ Antitone p ∧ (∀ i, 0 ≤ p i) ∧
      Tendsto p atTop (𝓝 0) ∧ ∀ r : ℝ, 0 < r → Nat.card {j // p j = r} = finrank ℂ (E T r)
    ∀ S T : Op, IsCompactOperator S → IsCompactOperator T → IsSelfAdjoint S → IsSelfAdjoint T →
      ∀ p q u v, pos S p → pos (-S) q → pos T u → pos (-T) v →
        ∀ i, |p i - u i| ≤ ‖S - T‖ ∧ |q i - v i| ≤ ‖S - T‖ := by
  intro Op E pos S T hSc hTc hS hT p q u v hp hq hu hv i
  refine ⟨positive_abs hSc hTc hS hT hp hu i, ?_⟩
  have h := positive_abs (S := -S) (T := -T) hSc.neg hTc.neg hS.neg hT.neg hq hv i
  rwa [neg_sub_neg, norm_sub_rev] at h

/-- Every pair of compact self-adjoint operators on a complex Hilbert space admits
positive and negative eigenvalue lists satisfying both entrywise norm bounds. The
lists start at index `0`, decrease weakly to zero, and repeat each positive eigenvalue
of the operator or its negative according to multiplicity. A finite list continues
with zeros, including when the space is finite-dimensional. -/
public theorem exists_compact_signed_lists_lipschitz (S T : H →L[ℂ] H)
    (hSc : IsCompactOperator S) (hTc : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    let pos := fun (U : H →L[ℂ] H) (p : ℕ → ℝ) ↦ Antitone p ∧ (∀ i, 0 ≤ p i) ∧
      Tendsto p atTop (𝓝 0) ∧ ∀ r : ℝ, 0 < r →
        Nat.card {j // p j = r} = finrank ℂ (End.eigenspace U.toLinearMap (r : ℂ))
    ∃ p q u v, pos S p ∧ pos (-S) q ∧ pos T u ∧ pos (-T) v ∧
      ∀ i, |p i - u i| ≤ ‖S - T‖ ∧ |q i - v i| ≤ ‖S - T‖ := by
  obtain ⟨p, hp⟩ := exists_positive_list hSc hS
  obtain ⟨q, hq⟩ := exists_positive_list (T := -S) hSc.neg hS.neg
  obtain ⟨u, hu⟩ := exists_positive_list hTc hT
  obtain ⟨v, hv⟩ := exists_positive_list (T := -T) hTc.neg hT.neg
  exact ⟨p, q, u, v, hp, hq, hu, hv,
    compact_signed_lists_lipschitz S T hSc hTc hS hT p q u v hp hq hu hv⟩

end MathlibExt
