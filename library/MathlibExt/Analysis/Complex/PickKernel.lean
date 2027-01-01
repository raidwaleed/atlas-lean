/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Analysis.Complex.HerglotzKernelTail
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Pick matrix of a Herglotz integral

The quadratic form detects a rational function on the support of the measure. Clearing
its denominators turns each support point into a root of the numerator. A positive
slope also forces its top coefficient to vanish.
-/

open Finset Matrix MeasureTheory Polynomial
open scoped ComplexConjugate ComplexOrder ENNReal

namespace MathlibExt

variable {n : ℕ} {z : Fin n → ℂ} {b : ℝ} {s : Set ℝ}

private lemma real_sub_ne_zero {w : ℂ} (hw : 0 < w.im) (t : ℝ) : (t : ℂ) - w ≠ 0 := by
  intro h
  exact hw.ne (by simpa using congrArg Complex.im (sub_eq_zero.mp h))

private lemma ne_conj_of_im_pos {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    (t : ℂ) - conj w ≠ 0 := by
  intro h
  exact hw.ne' (by simpa using congrArg Complex.im (sub_eq_zero.mp h))

private noncomputable def response (z c : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ i, c i / ((t : ℂ) - conj (z i))

private def constraints (b : ℝ) (s : Set ℝ) (z c : Fin n → ℂ) : Prop :=
  (0 < b → ∑ i, c i = 0) ∧ ∀ t ∈ s, response z c t = 0

-- At m support points we need degree < m. When n = m + 1 the missing condition
-- is exactly the vanishing of the sum of the residues.
private lemma constraints_injective (hz : ∀ i, 0 < (z i).im) (hinj : Function.Injective z)
    {m : ℕ} (hm : (m : ℕ∞) ≤ s.encard) (hn : n ≤ m + if 0 < b then 1 else 0)
    (c : Fin n → ℂ) (hc : constraints b s z c) : c = 0 := by
  let w := fun i ↦ conj (z i)
  let Q (i : Fin n) := ∏ j ∈ univ.erase i, (X - C (w j))
  let p := ∑ i, C (c i) * Q i
  have hdeg (i : Fin n) : (Q i).natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (w j))]
    simp [card_erase_of_mem]
  have hp : p.degree < m := by
    rw [degree_lt_iff_coeff_zero]
    intro d hd
    rw [finsetSum_coeff]
    by_cases h : d < n
    · have hb : 0 < b := by by_contra hb; rw [ite_eq_right hb] at hn; omega
      rw [ite_eq_left hb] at hn
      have htop (i : Fin n) : (Q i).coeff d = 1 := by
        rw [show d = n - 1 by omega, ← hdeg i]
        exact (monic_prod_X_sub_C w _).coeff_natDegree
      simpa only [coeff_C_mul, htop, mul_one] using hc.1 hb
    · refine sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show (Q i).natDegree < d by
        rw [hdeg]; have := i.isLt; omega), mul_zero]
  have heval (x : ℂ) : p.eval x = ∑ i, c i * ∏ j ∈ univ.erase i, (x - w j) := by
    simp only [p, Q, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  obtain ⟨t, ht, hit⟩ := (Set.le_encard_iff_exists_fin_injective s m).mp hm
  have hzero : p = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ
      (Complex.ofReal_injective.comp hit).injOn
    · simpa using hp
    intro l _
    let x := (t l : ℂ)
    rw [heval]
    calc
      _ = response z c (t l) * ∏ j, (x - w j) := by
        rw [response, sum_mul]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [← mul_prod_erase univ (fun j ↦ x - w j) hi, ← mul_assoc,
          div_mul_cancel₀ _ (ne_conj_of_im_pos (hz i) (t l))]
        rfl
      _ = 0 := by rw [hc.2 _ (ht l), zero_mul]
  funext i
  have h := heval (w i)
  rw [hzero, eval_zero, sum_eq_single i] at h
  · have hprod : (∏ j ∈ univ.erase i, (w i - w j)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr ?_
      exact fun e ↦ (mem_erase.mp hj).1 (hinj (by simpa [w] using congrArg conj e.symm))
    exact (mul_eq_zero.mp h.symm).resolve_right hprod
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (by simp), mul_zero]
  · simp

private lemma rank_le_constraints [Fintype s] {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ c, constraints b s z c → A *ᵥ c = 0) :
    A.rank ≤ Fintype.card s + if 0 < b then 1 else 0 := by
  let k := if 0 < b then 1 else 0
  let E : Matrix (s ⊕ Fin k) (Fin n) ℂ := of fun u j ↦
    Sum.elim (fun t : s ↦ ((t.val : ℂ) - conj (z j))⁻¹) (fun _ ↦ 1) u
  have hker : E.mulVecLin.ker ≤ A.mulVecLin.ker := by
    intro c hc
    change E *ᵥ c = 0 at hc
    apply h c
    constructor
    · intro hb
      have hk : 0 < k := by simp [k, hb]
      simpa [E, mulVec, dotProduct] using congrFun hc (.inr ⟨0, hk⟩)
    · intro t ht
      simpa [E, mulVec, dotProduct, response, div_eq_mul_inv, mul_comm] using
        congrFun hc (.inl ⟨t, ht⟩)
  have hle : A.rank ≤ E.rank := by
    have hA := A.mulVecLin.finrank_range_add_finrank_ker
    have hE := E.mulVecLin.finrank_range_add_finrank_ker
    have hdim := Submodule.finrank_mono hker
    rw [Matrix.finrank_range_mulVecLin] at hA hE
    omega
  simpa [k] using hle.trans E.rank_le_card_height

private lemma rank_of_constraints (P : ℂ → ℂ → ℂ)
    (hP : ∀ {k : ℕ} (y : Fin k → ℂ), (∀ i, 0 < (y i).im) →
      let A := of fun i j ↦ P (y i) (y j)
      A.PosSemidef ∧ ∀ c, A *ᵥ c = 0 ↔ constraints b s y c)
    (hz : ∀ i, 0 < (z i).im) (hinj : Function.Injective z) :
    let A := of fun i j ↦ P (z i) (z j)
    (A.rank : ℕ∞) = min (n : ℕ∞) (s.encard + if 0 < b then 1 else 0) ∧
      (s.Infinite → A.PosDef) := by
  intro A
  have hfull {k m : ℕ} (e : Fin k ↪ Fin n) (hm : (m : ℕ∞) ≤ s.encard)
      (hk : k ≤ m + if 0 < b then 1 else 0) : (A.submatrix e e).PosDef := by
    obtain ⟨hpos, hker⟩ := hP (z ∘ e) (fun i ↦ hz (e i))
    apply hpos.posDef_iff_mulVec_injective.mpr
    intro c d h
    apply sub_eq_zero.mp
    apply constraints_injective (fun i ↦ hz (e i)) (hinj.comp e.injective) hm hk
    exact (hker _).mp (by rw [mulVec_sub, h, sub_self])
  rcases s.finite_or_infinite with hs | hs
  · let _ := hs.fintype
    let m := Fintype.card s
    have he : s.encard = (m : ℕ∞) := by rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
    let k := min n (m + if 0 < b then 1 else 0)
    let e : Fin k ↪ Fin n := Fin.castLEEmb (min_le_left _ _)
    have hpd := hfull e he.ge (min_le_right _ _)
    have hsub := A.rank_submatrix_le e e
    rw [rank_of_det_ne_zero (hpd.posSemidef.posDef_iff_det_ne_zero.mp hpd),
      Fintype.card_fin] at hsub
    have hu : A.rank ≤ k := le_min A.rank_le_width
      (rank_le_constraints fun c ↦ ((hP z hz).2 c).mpr)
    refine ⟨?_, fun hi ↦ (hi hs).elim⟩
    rw [le_antisymm hu hsub, he]
    have hmono : Monotone (fun j : ℕ ↦ (j : ℕ∞)) := fun _ _ h ↦ ENat.natCast_le_natCast.mpr h
    unfold k
    rw [hmono.map_min, ENat.natCast_add]
    split <;> simp
  · have hpd : A.PosDef := hfull (Function.Embedding.refl _) (m := n)
      (by simp [hs.encard_eq]) (Nat.le_add_right _ _)
    refine ⟨?_, fun _ ↦ hpd⟩
    rw [rank_of_det_ne_zero (hpd.posSemidef.posDef_iff_det_ne_zero.mp hpd)]
    simp [hs.encard_eq]

private noncomputable def regularized (z : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) - z)⁻¹ - t / (1 + (t : ℂ) ^ 2)

private noncomputable def mixed (z w : ℂ) (t : ℝ) : ℂ :=
  (((t : ℂ) - z) * ((t : ℂ) - conj w))⁻¹

private noncomputable def entry (a b : ℝ) (μ : Measure ℝ) (z w : ℂ) : ℂ :=
  let F := fun y ↦ (a : ℂ) + b * y + ∫ t, regularized y t ∂μ
  (F z - conj (F w)) / (z - conj w)

variable {μ : Measure ℝ}

private lemma regularized_integrable (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ)
    {u : ℂ} (hu : 0 < u.im) : Integrable (regularized u) μ := by
  have ht (t : ℝ) : 1 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 + t ^ 2 ≠ 0 by positivity)
  have hcont : Continuous (regularized u) :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ (real_sub_ne_zero hu)).sub
      (Complex.continuous_ofReal.div (continuous_const.add (Complex.continuous_ofReal.pow 2)) ht)
  let R := 2 * ‖u‖ + 1
  have hw : Continuous (fun t : ℝ ↦ ‖regularized u t‖ * (1 + t ^ 2)) :=
    hcont.norm.mul (continuous_const.add (continuous_id.pow 2))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hw.continuousOn
  refine (hμ.const_mul (max M (2 * (1 + ‖u‖)))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv]
  rcases le_total |t| R with h | h
  · apply (le_div_iff₀ hp).mpr
    exact (le_abs_self _).trans ((hM t (abs_le.mp h)).trans (le_max_left _ _))
  · have hb := (herglotzKernel_tail_bounds ‖u‖ t u h le_rfl).2.1
    rw [one_div] at hb
    exact hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)

-- Subtract the two integrable regularized kernels before dividing. Neither unregularized
-- resolvent needs to be integrable on its own.
private lemma entry_integral (a b : ℝ) (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ)
    {u w : ℂ} (hu : 0 < u.im) (hw : 0 < w.im) :
    Integrable (regularized u) μ ∧ Integrable (mixed u w) μ ∧
      entry a b μ u w = b + ∫ t, mixed u w t ∂μ := by
  have hne : u - conj w ≠ 0 := by
    intro h
    have hm := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.conj_im] at hm
    linarith
  have he : mixed u w = fun t ↦ (regularized u t - conj (regularized w t)) / (u - conj w) := by
    funext t
    have ht := real_sub_ne_zero hu t
    have ht' := ne_conj_of_im_pos hw t
    simp only [mixed, regularized, map_sub, map_inv₀, map_div₀, map_add, map_one, map_pow,
      Complex.conj_ofReal, sub_sub_sub_cancel_right]
    field_simp
    ring
  have hi := regularized_integrable hμ hu
  have hj : Integrable (fun t ↦ conj (regularized w t)) μ :=
    (@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (regularized_integrable hμ hw)
  rw [he]
  refine ⟨hi, (hi.sub hj).div_const _, ?_⟩
  rw [integral_div, integral_sub hi hj, integral_conj]
  simp only [entry, map_add, map_mul, Complex.conj_ofReal]
  field_simp
  ring

private lemma pick_quadratic (a b : ℝ) (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ)
    (hz : ∀ i, 0 < (z i).im) (c : Fin n → ℂ) :
    Integrable (fun t ↦ ‖response z c t‖ ^ 2) μ ∧
    (∑ i, ∑ j, conj (c i) * entry a b μ (z i) (z j) * c j) =
      ((b * ‖∑ i, c i‖ ^ 2 + ∫ t, ‖response z c t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  let f := fun i j t ↦ conj (c i) * mixed (z i) (z j) t * c j
  have hf (i j : Fin n) : Integrable (f i j) μ :=
    (((entry_integral a b hμ (hz i) (hz j)).2.1.const_mul _).mul_const _)
  have hrow (i : Fin n) : Integrable (fun t ↦ ∑ j, f i j t) μ :=
    integrable_finsetSum univ fun j _ ↦ hf i j
  have hs : (fun t ↦ ((‖response z c t‖ ^ 2 : ℝ) : ℂ)) = fun t ↦ ∑ i, ∑ j, f i j t := by
    funext t
    rw [Complex.ofReal_pow, ← Complex.conj_mul', response, map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_inv₀, map_sub, Complex.conj_ofReal, starRingEnd_self_apply, f, mixed,
      div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  constructor
  · have hi : Integrable (fun t ↦ ((‖response z c t‖ ^ 2 : ℝ) : ℂ)) μ := by
      rw [hs]
      exact integrable_finsetSum univ fun i _ ↦ hrow i
    exact hi.norm.congr (Filter.Eventually.of_forall fun t ↦ Complex.norm_of_nonneg (sq_nonneg _))
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
    map_sum, sum_mul_sum, ← integral_complex_ofReal, hs, integral_finsetSum univ (fun i _ ↦ hrow i),
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum univ (fun j _ ↦ hf i j), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [(entry_integral a b hμ (hz i) (hz j)).2.2]
  unfold f
  rw [integral_mul_const, integral_const_mul]
  ring

/-- For real `a`, nonnegative `b`, and a positive Borel measure `μ` on the real line
with integrable weight $(1+t^2)^{-1}$, the regularized Herglotz kernel and the mixed
kernel are integrable at upper half-plane arguments. The divided difference of `F` is
`b` plus the integral of the mixed kernel. For any finite family of upper half-plane
nodes its quadratic form is the nonnegative sum of the slope term and the integral
of the squared norm of the corresponding sum of simple fractions. -/
public theorem pick_kernel_integral (a b : ℝ) (μ : Measure ℝ) (hb : 0 ≤ b)
    (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ) :
    let k := fun (z : ℂ) (t : ℝ) ↦ ((t : ℂ) - z)⁻¹ - t / (1 + (t : ℂ) ^ 2)
    let F := fun z ↦ (a : ℂ) + b * z + ∫ t, k z t ∂μ
    let P := fun z w ↦ (F z - conj (F w)) / (z - conj w)
    (∀ z w : ℂ, 0 < z.im → 0 < w.im →
      let h := fun t : ℝ ↦ (((t : ℂ) - z) * ((t : ℂ) - conj w))⁻¹
      Integrable (k z) μ ∧ Integrable h μ ∧ P z w = b + ∫ t, h t ∂μ) ∧
    ∀ (n : ℕ) (z c : Fin n → ℂ), (∀ i, 0 < (z i).im) →
      let v := b * ‖∑ i, c i‖ ^ 2 + ∫ t : ℝ, ‖∑ i, c i / ((t : ℂ) - conj (z i))‖ ^ 2 ∂μ
      (∑ i, ∑ j, conj (c i) * P (z i) (z j) * c j) = (v : ℂ) ∧ 0 ≤ v := by
  refine ⟨fun _ _ hz hw ↦ entry_integral a b hμ hz hw, fun _ _ c hz ↦ ?_⟩
  exact ⟨(pick_quadratic a b hμ hz c).2,
    add_nonneg (mul_nonneg hb (sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)⟩

private lemma response_zero_iff (hz : ∀ i, 0 < (z i).im) (c : Fin n → ℂ)
    (hi : Integrable (fun t ↦ ‖response z c t‖ ^ 2) μ) :
    (∫ t, ‖response z c t‖ ^ 2 ∂μ) = 0 ↔ ∀ t ∈ μ.support, response z c t = 0 := by
  have hcont : Continuous (response z c) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
      (ne_conj_of_im_pos (hz i))
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi]
  constructor
  · intro h
    apply Measure.support_subset_of_isClosed (isClosed_eq hcont continuous_const)
    filter_upwards [h] with t ht
    simpa using ht
  · intro h
    filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
    simp [h t ht]

private lemma entry_constraints (a : ℝ) (hb : 0 ≤ b)
    (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ) (hz : ∀ i, 0 < (z i).im) :
    let A := of fun i j ↦ entry a b μ (z i) (z j)
    A.PosSemidef ∧ ∀ c, A *ᵥ c = 0 ↔ constraints b μ.support z c := by
  intro A
  have hq (c : Fin n → ℂ) : star c ⬝ᵥ A *ᵥ c =
      ((b * ‖∑ i, c i‖ ^ 2 + ∫ t, ‖response z c t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simpa only [dotProduct, mulVec, A, of_apply, Pi.star_apply, Complex.star_def, mul_sum,
      mul_assoc] using (pick_quadratic a b hμ hz c).2
  have hpos : A.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j ↦ ?_, fun c ↦ ?_⟩
    · simp only [A, of_apply, Complex.star_def, entry, map_div₀, map_sub, starRingEnd_self_apply]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    · rw [hq, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨add_nonneg (mul_nonneg hb (sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _), rfl⟩
  refine ⟨hpos, fun c ↦ ?_⟩
  rw [← hpos.dotProduct_mulVec_zero_iff, hq, Complex.ofReal_eq_zero]
  have hiff := response_zero_iff hz c (pick_quadratic a b hμ hz c).1
  have hi : 0 ≤ ∫ t, ‖response z c t‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hs := mul_nonneg hb (sq_nonneg ‖∑ i, c i‖)
  constructor
  · intro h
    refine ⟨fun hb' ↦ ?_, hiff.mp (by linarith only [h, hi, hs])⟩
    have he : b * ‖∑ i, c i‖ ^ 2 = 0 := by linarith only [h, hi, hs]
    simpa using (mul_eq_zero.mp he).resolve_left hb'.ne'
  · rintro ⟨h, ht⟩
    rw [hiff.mpr ht, add_zero]
    rcases hb.eq_or_lt with he | he
    · rw [← he, zero_mul]
    · simp [h he]

/-- For real `a`, a nonnegative slope `b`, and a positive Borel measure on the real line
integrating $(1+t^2)^{-1}$, take $n ≥ 1$ distinct upper half-plane nodes. Their Pick
matrix is positive semidefinite. Its rank is the smaller of `n` and the cardinality
of the closed support plus one for a positive slope. Infinite support gives positive
definiteness. Zero measure and zero slope give rank zero. The size restriction records
the nonempty case; the proof also applies to the empty matrix. -/
public theorem pick_rank_from_support (a b : ℝ) (μ : Measure ℝ) (hb : 0 ≤ b)
    (hμ : Integrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) μ) :
    let k := fun (z : ℂ) (t : ℝ) ↦ ((t : ℂ) - z)⁻¹ - t / (1 + (t : ℂ) ^ 2)
    let F := fun z ↦ (a : ℂ) + b * z + ∫ t, k z t ∂μ
    let P := fun z w ↦ (F z - conj (F w)) / (z - conj w)
    ∀ (n : ℕ) (z : Fin n → ℂ), 1 ≤ n → (∀ i, 0 < (z i).im) → Function.Injective z →
      let A := of fun i j ↦ P (z i) (z j)
      A.PosSemidef ∧ (A.rank : ℕ∞) = min (n : ℕ∞) (μ.support.encard + if 0 < b then 1 else 0) ∧
        (μ.support.Infinite → A.PosDef) ∧ (μ = 0 → b = 0 → A.rank = 0) := by
  intro k F P n z _hn hz hinj A
  have hr := rank_of_constraints (b := b) (s := μ.support) (entry a b μ)
    (fun _ hy ↦ entry_constraints a hb hμ hy) hz hinj
  refine ⟨(entry_constraints a hb hμ hz).1, hr.1, hr.2, fun hμ₀ hb₀ ↦ ?_⟩
  have he : (A.rank : ℕ∞) = min (n : ℕ∞) (μ.support.encard + if 0 < b then 1 else 0) := hr.1
  simpa [hμ₀, hb₀] using he

end MathlibExt
