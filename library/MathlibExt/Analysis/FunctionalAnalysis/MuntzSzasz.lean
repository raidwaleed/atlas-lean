/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open scoped unitInterval

section
namespace MathlibExt.Analysis.FunctionalAnalysis.MuntzSzaszWanted

section
open Polynomial

/-! ### Coefficients and spans of monomials -/

/-- For any factors `c j`, some real polynomial has `j`-th coefficient `c j * P.coeff j` for all
`j`. -/
private lemma exists_coeff_eq (c : ℕ → ℝ) (P : ℝ[X]) :
    ∃ R : ℝ[X], ∀ j, R.coeff j = c j * P.coeff j := by
  refine ⟨∑ j ∈ P.support, monomial j (c j * P.coeff j), fun j => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, mul_zero]

private lemma coeff_X_mul_derivative (P : ℝ[X]) (n : ℕ) :
    (X * derivative P).coeff n = n * P.coeff n := by
  cases n <;> simp [coeff_X_mul, coeff_derivative, mul_comm]

/-- A real polynomial lies in the span of the monomials `X ^ Λ n` if and only if its coefficients
vanish outside the range of `Λ`. -/
private lemma mem_span_X_pow (Λ : ℕ → ℕ) (P : ℝ[X]) :
    P ∈ Submodule.span ℝ (Set.range fun n => (X : ℝ[X]) ^ Λ n) ↔
      ∀ j ∉ Set.range Λ, P.coeff j = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact fun j hj => (coeff_X_pow _ _).trans (ite_eq_right fun h => hj ⟨n, h.symm⟩)
    | zero => simp
    | add x y _ _ hx hy => exact fun j hj => by simp [hx j hj, hy j hj]
    | smul a x _ hx => exact fun j hj => by simp [hx j hj]
  · intro h
    rw [P.as_sum_support]
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨n, rfl⟩ := not_not.1 (mt (h j) (mem_support_iff.1 hj))
    rw [← smul_X_eq_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma span_eq_map (Λ : ℕ → ℕ) :
    Submodule.span ℝ (Set.range fun n : ℕ => ((X : ℝ[X]) ^ Λ n).toContinuousMapOn I) =
      (Submodule.span ℝ (Set.range fun n => (X : ℝ[X]) ^ Λ n)).map
        (toContinuousMapOnAlgHom I).toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-! ### Sufficiency: von Golitschek's approximants -/

/-- A maximum principle for the Euler operator `x d/dx - lam`, for a natural number `lam > 0`: if
the real polynomial `R` vanishes at `1` and `|x * R' x - lam * R x| ≤ M` for all `x` in `[0, 1]`,
then `|R x| ≤ M / lam` for all `x` in `[0, 1]`. -/
private lemma abs_eval_le (R : ℝ[X]) {lam : ℕ} (hlam : 0 < lam) {M : ℝ} (hR1 : R.eval 1 = 0)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x * R.derivative.eval x - lam * R.eval x| ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |R.eval x| ≤ M / lam := by
  have hlam' : (0 : ℝ) < lam := Nat.cast_pos.2 hlam
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    R.continuous.abs.continuousOn
  intro x hx
  refine (hmax hx).trans ((le_div_iff₀ hlam').2 ?_)
  have key : z * R.derivative.eval z = 0 ∨ R.eval z = 0 := by
    rcases hz.1.eq_or_lt with rfl | h0
    · simp
    rcases hz.2.eq_or_lt with rfl | h1
    · exact .inr hR1
    have hloc : IsLocalMax (fun x => R.eval x ^ 2) z := by
      filter_upwards [Icc_mem_nhds h0 h1] with y hy using sq_le_sq.2 (hmax hy)
    have := hloc.hasDerivAt_eq_zero ((R.hasDerivAt z).pow 2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_eq_zero] at this
    rcases this with (h | h) | h
    · norm_num at h
    · exact .inr h
    · simp [h]
  have hz' := h z hz
  rcases key with h0 | h0
  · rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos hlam'] at hz'
    linarith
  · simpa [h0] using (abs_nonneg _).trans hz'

/-- Finite von Golitschek estimate: if every element of the finite set `S` is larger than `m`, some
real polynomial with exponents in `{m} ∪ S` and coefficient `1` at `X ^ m` is bounded in absolute
value on `[0, 1]` by `∏ s ∈ S, |1 - m / s|`. -/
private lemma exists_golitschek (m : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, m < s) :
    ∃ Q : ℝ[X], Q.coeff m = 1 ∧ (∀ j, j ≠ m → j ∉ S → Q.coeff j = 0) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q.eval x| ≤ ∏ s ∈ S, |1 - (m : ℝ) / s| := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨X ^ m, by simp, fun j hj _ => by simp [coeff_X_pow, hj], fun x hx => ?_⟩
    simpa [abs_of_nonneg hx.1] using pow_le_one₀ hx.1 hx.2
  | insert lam T hlam ih =>
    obtain ⟨Q, hQm, hQ0, hQ⟩ := ih fun s hs => hS s (Finset.mem_insert_of_mem hs)
    have hmlam := hS lam (Finset.mem_insert_self _ _)
    have hsub : 0 < (lam : ℝ) - m := sub_pos.2 (Nat.cast_lt.2 hmlam)
    have hlam0 : (0 : ℝ) < lam := by linarith [m.cast_nonneg (α := ℝ)]
    obtain ⟨R, hR⟩ := exists_coeff_eq (fun j => ((lam : ℝ) - j)⁻¹) Q
    set P : ℝ[X] := R - C (R.eval 1) * X ^ lam with hP
    have hPc (j : ℕ) (hj : j ≠ lam) : P.coeff j = ((lam : ℝ) - j)⁻¹ * Q.coeff j := by
      simp [hP, coeff_X_pow, hj, hR]
    have hode : X * derivative P - C (lam : ℝ) * P = -Q := by
      ext n
      rw [coeff_sub, coeff_X_mul_derivative, coeff_C_mul, coeff_neg]
      rcases eq_or_ne n lam with rfl | hn
      · simp [hQ0 n hmlam.ne' hlam]
      · have : (lam : ℝ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.symm)
        rw [hPc n hn]
        field_simp
        ring
    refine ⟨C ((lam : ℝ) - m) * P, ?_, fun j hjm hj => ?_, fun x hx => ?_⟩
    · rw [coeff_C_mul, hPc m hmlam.ne, hQm, mul_one, mul_inv_cancel₀ hsub.ne']
    · rw [Finset.mem_insert, not_or] at hj
      rw [coeff_C_mul, hPc j hj.1, hQ0 j hjm hj.2, mul_zero, mul_zero]
    · have hb := abs_eval_le P (hmlam.pos) (by simp [hP]) (fun y hy => by
        have := congrArg (eval y) hode
        simp only [eval_sub, eval_mul, eval_X, eval_C, eval_neg] at this
        rw [this, abs_neg]
        exact hQ y hy) x hx
      rw [Finset.prod_insert hlam, eval_mul, eval_C, abs_mul, one_sub_div hlam0.ne', abs_div,
        abs_of_pos hlam0, div_mul_eq_mul_div, ← mul_div_assoc']
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private lemma exists_prod_lt {Λ : ℕ → ℕ} (hΛ : StrictMono Λ)
    (hdiv : ¬Summable fun n => (Λ (n + 1) : ℝ)⁻¹) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, ↑S ⊆ Set.range Λ ∧ (∀ s ∈ S, m < s) ∧ ∏ s ∈ S, |1 - (m : ℝ) / s| < ε := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hlt (i : ℕ) : m < Λ (i + m + 1) := by
    have := hΛ.id_le (i + m + 1)
    simp only [id] at this
    omega
  obtain ⟨K, hK⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => by positivity).1
    (mt (summable_nat_add_iff m).1 hdiv)).eventually_gt_atTop (-Real.log ε / m)).exists
  refine ⟨(Finset.range K).image fun i => Λ (i + m + 1), ?_, ?_, ?_⟩
  · simp only [Finset.coe_image, Set.image_subset_iff]
    exact fun i _ => ⟨_, rfl⟩
  · simpa using fun i _ => hlt i
  rw [Finset.prod_image fun a _ b _ h => by simpa using hΛ.injective h]
  calc ∏ i ∈ Finset.range K, |1 - (m : ℝ) / Λ (i + m + 1)|
      ≤ ∏ i ∈ Finset.range K, Real.exp (-(m / Λ (i + m + 1))) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        have : (m : ℝ) / Λ (i + m + 1) ≤ 1 :=
          div_le_one_of_le₀ (Nat.cast_le.2 (hlt i).le) (Nat.cast_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.2 this)]
        exact Real.one_sub_le_exp_neg _
    _ = Real.exp (-(m * ∑ i ∈ Finset.range K, (Λ (i + m + 1) : ℝ)⁻¹)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
        simp only [div_eq_mul_inv]
    _ < Real.exp (Real.log ε) := by
        rw [div_lt_iff₀' hm'] at hK
        exact Real.exp_lt_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

private lemma X_pow_mem_closure {Λ : ℕ → ℕ} (hΛ : StrictMono Λ) (h0 : Λ 0 = 0)
    (hdiv : ¬Summable fun n => (Λ (n + 1) : ℝ)⁻¹) (m : ℕ) :
    toContinuousMapOnAlgHom I ((X : ℝ[X]) ^ m) ∈ (Submodule.span ℝ (Set.range fun n : ℕ =>
      ((X : ℝ[X]) ^ Λ n).toContinuousMapOn I)).topologicalClosure := by
  by_cases hm : m ∈ Set.range Λ
  · obtain ⟨n, rfl⟩ := hm
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨S, hSΛ, hS, hlt⟩ := exists_prod_lt hΛ hdiv
    (Nat.pos_of_ne_zero fun h => hm ⟨0, h0.trans h.symm⟩) hε
  obtain ⟨Q, hQm, hQ0, hQ⟩ := exists_golitschek m S hS
  refine ⟨toContinuousMapOnAlgHom I (X ^ m - Q), ?_, ?_⟩
  · rw [span_eq_map]
    refine Submodule.mem_map_of_mem ((mem_span_X_pow Λ _).2 fun j hj => ?_)
    rcases eq_or_ne j m with rfl | hjm
    · simp [hQm]
    · simp [coeff_X_pow, hjm, hQ0 j hjm fun h => hj (hSΛ h)]
  · refine (ContinuousMap.dist_lt_iff hε).2 fun x => ?_
    simpa [Real.dist_eq] using (hQ x x.2).trans_lt hlt

/-! ### Necessity: a lower bound for the `L²` norm -/

/-- For a natural number `e`, multiplying each coefficient `q.coeff j` of a real polynomial `q` by
`(j - e) / (j + e + 1)` does not increase its `L²` norm on `[0, 1]`. -/
private lemma exists_integral_sq_le (q : ℝ[X]) (e : ℕ) :
    ∃ p : ℝ[X], (∀ j : ℕ, p.coeff j = ((j : ℝ) - e) / (j + e + 1) * q.coeff j) ∧
      ∫ x in (0 : ℝ)..1, p.eval x ^ 2 ≤ ∫ x in (0 : ℝ)..1, q.eval x ^ 2 := by
  obtain ⟨h, hh⟩ := exists_coeff_eq (fun j => ((j : ℝ) + e + 1)⁻¹) q
  have hq : q = X * derivative h + C ((e : ℝ) + 1) * h := by
    ext n
    rw [coeff_add, coeff_X_mul_derivative, coeff_C_mul, hh]
    field_simp
    ring
  refine ⟨q - C (2 * e + 1 : ℝ) * h, fun j => ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, hh]
    field_simp
    ring
  have hd (x : ℝ) : HasDerivAt (fun x => (2 * e + 1) * (x * h.eval x ^ 2))
      (q.eval x ^ 2 - (q - C (2 * e + 1 : ℝ) * h).eval x ^ 2) x := by
    refine (((hasDerivAt_id x).mul ((h.hasDerivAt x).pow 2)).const_mul _).congr_deriv ?_
    rw [hq]
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, id, Pi.pow_apply]
    push_cast
    ring
  have hint (p : ℝ[X]) : IntervalIntegrable (fun x => p.eval x ^ 2) MeasureTheory.volume 0 1 :=
    (p.continuous.pow 2).intervalIntegrable 0 1
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((hint q).sub (hint _))
  rw [intervalIntegral.integral_sub (hint q) (hint _)] at this
  have h1 : 0 ≤ (2 * e + 1) * h.eval 1 ^ 2 := by positivity
  linarith

/-- If the real polynomial `q` has exponents in `{m} ∪ F`, its squared `L²` norm on `[0, 1]` is at
least `q.coeff m ^ 2 / (2 * m + 1)` times `∏ e ∈ F, ((m - e) / (m + e + 1)) ^ 2`. -/
private lemma prod_le_integral_sq (m : ℕ) (F : Finset ℕ) (q : ℝ[X])
    (hq : ∀ j, j ≠ m → j ∉ F → q.coeff j = 0) :
    q.coeff m ^ 2 / (2 * m + 1) * ∏ e ∈ F, (((m : ℝ) - e) / (m + e + 1)) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, q.eval x ^ 2 := by
  induction F using Finset.induction_on generalizing q with
  | empty =>
    obtain ⟨c, rfl⟩ : ∃ c, q = C c * X ^ m := ⟨q.coeff m, by
      ext j
      rcases eq_or_ne j m with rfl | hj
      · simp
      · simp [coeff_X_pow, hj, hq j hj]⟩
    have h (x : ℝ) : (C c * X ^ m).eval x ^ 2 = c ^ 2 * x ^ (2 * m) := by
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      ring
    simp_rw [h, intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  | insert a s ha ih =>
    obtain ⟨p, hp, hle⟩ := exists_integral_sq_le q a
    refine le_trans (le_of_eq ?_) ((ih p fun j hjm hj => ?_).trans hle)
    · rw [Finset.prod_insert ha, hp]
      ring
    · rw [hp]
      rcases eq_or_ne j a with rfl | hja
      · simp
      · rw [hq j hjm (by simp [hja, hj]), mul_zero]

private lemma exists_le_prod {Λ : ℕ → ℕ} (hΛ : StrictMono Λ)
    (hs : Summable fun n => (Λ (n + 1) : ℝ)⁻¹) {m : ℕ} (hm : m ∉ Set.range Λ) :
    ∃ δ > 0, ∀ F : Finset ℕ, ↑F ⊆ Set.range Λ →
      δ ≤ ∏ e ∈ F, (((m : ℝ) - e) / (m + e + 1)) ^ 2 := by
  let g : ℕ → ℝ := fun e => (((m : ℝ) - e) / (m + e + 1)) ^ 2
  have hg1 (e : ℕ) : 1 - g e = (2 * m + 1) * (2 * e + 1) / (m + e + 1) ^ 2 := by
    simp only [g]
    field_simp
    ring
  have hle (e : ℕ) : g e ≤ 1 := sub_nonneg.1 (hg1 e ▸ by positivity)
  have hpos (k : ℕ) : 0 < g (Λ k) := by
    have : (m : ℝ) - Λ k ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne fun h => hm ⟨k, h.symm⟩)
    positivity
  have hsum : Summable fun n => 1 - g (Λ (n + 1)) := by
    have h2 := hs.mul_left (2 * (2 * (m : ℝ) + 1))
    refine .of_nonneg_of_le (fun n => sub_nonneg.2 (hle _)) (fun n => ?_) h2
    have h1 : (0 : ℝ) < Λ (n + 1) := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt (hΛ n.lt_succ_self))
    rw [hg1, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h1]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h1.le, Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) m)) h1.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) m)]
  have hlog : Summable fun k => -Real.log (g (Λ k)) := by
    simpa using (Real.summable_log_one_add_of_summable
      ((summable_nat_add_iff (f := fun k => 1 - g (Λ k)) 1).1 hsum).neg).neg
  refine ⟨Real.exp (-∑' k, -Real.log (g (Λ k))), Real.exp_pos _, fun F hF => ?_⟩
  rw [← Finset.prod_preimage Λ F hΛ.injective.injOn g fun e he h => (h (hF he)).elim,
    ← Real.exp_log (Finset.prod_pos fun k _ => hpos k), Real.log_prod fun k _ => (hpos k).ne',
    Real.exp_le_exp, neg_le, ← Finset.sum_neg_distrib]
  exact hlog.sum_le_tsum _ fun k _ => neg_nonneg.2 (Real.log_nonpos (hpos k).le (hle _))

private lemma exists_notMem_range {Λ : ℕ → ℕ} (hΛ : StrictMono Λ)
    (hs : Summable fun n => (Λ (n + 1) : ℝ)⁻¹) : ∃ m : ℕ, m ∉ Set.range Λ := by
  by_contra! h
  obtain rfl : Λ = id := (hΛ.range_inj_of_wellFoundedLT strictMono_id).1
    ((Set.eq_univ_of_forall h).trans Set.range_id.symm)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hs)

private lemma not_summable_of_closure_eq_top {Λ : ℕ → ℕ} (hΛ : StrictMono Λ)
    (h : (Submodule.span ℝ (Set.range fun n : ℕ =>
      ((X : ℝ[X]) ^ Λ n).toContinuousMapOn I)).topologicalClosure = ⊤) :
    ¬Summable fun n => (Λ (n + 1) : ℝ)⁻¹ := by
  intro hs
  obtain ⟨m, hm⟩ := exists_notMem_range hΛ hs
  obtain ⟨δ, hδ, hδF⟩ := exists_le_prod hΛ hs hm
  have hmem : toContinuousMapOnAlgHom I ((X : ℝ[X]) ^ m) ∈ (Submodule.span ℝ (Set.range
      fun n : ℕ => ((X : ℝ[X]) ^ Λ n).toContinuousMapOn I)).topologicalClosure := h ▸ trivial
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.1 hmem √(δ / (2 * m + 1)) (by positivity)
  rw [span_eq_map] at hf
  obtain ⟨P, hP, rfl⟩ := hf
  rw [SetLike.mem_coe, mem_span_X_pow] at hP
  have hlow := prod_le_integral_sq m P.support (X ^ m - P) fun j hjm hj => by
    simp [coeff_X_pow, hjm, notMem_support_iff.1 hj]
  have hup : ∫ x in (0 : ℝ)..1, (X ^ m - P).eval x ^ 2 ≤
      dist (toContinuousMapOnAlgHom I ((X : ℝ[X]) ^ m)) (toContinuousMapOnAlgHom I P) ^ 2 := by
    set d := dist (toContinuousMapOnAlgHom I ((X : ℝ[X]) ^ m)) (toContinuousMapOnAlgHom I P)
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := d ^ 2) fun x hx => ?_).trans_eq (by rw [sub_zero, abs_one, mul_one]))
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simpa [d, Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := toContinuousMapOnAlgHom I
      ((X : ℝ[X]) ^ m)) (g := toContinuousMapOnAlgHom I P) (⟨x, hx.1.le, hx.2⟩ : I)
  have hlt := (pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero).trans_eq
    (Real.sq_sqrt (by positivity))
  have hge := mul_le_mul_of_nonneg_left (hδF P.support fun j hj => by_contra fun hj' =>
    mem_support_iff.1 hj (hP j hj')) (show (0 : ℝ) ≤ 1 / (2 * m + 1) by positivity)
  rw [coeff_sub, coeff_X_pow_self, hP m hm, sub_zero, one_pow] at hlow
  exact absurd (hge.trans (hlow.trans hup)) (by rw [one_div_mul_eq_div]; exact hlt.not_ge)

end

/--
**Müntz–Szász theorem for integer exponents.** Let $\Lambda : \mathbb{N} \to \mathbb{N}$ be
strictly increasing with $\Lambda(0) = 0$. The real linear span of the monomials
$x \mapsto x^{\Lambda(n)}$, $n \in \mathbb{N}$, restricted to $[0, 1]$, is dense in
$C([0, 1], \mathbb{R})$ with the uniform norm if and only if the series
$\sum_{n \ge 0} 1/\Lambda(n+1)$ diverges, that is, the sequence
$(1/\Lambda(n+1))_{n \in \mathbb{N}}$ is not summable.

Proves `Wanted` entry `muntz_szasz_nat`.

Source: C. Müntz, Festschrift H. A. Schwarz
1914 303-312 and O. Szász, Math. Ann. 77 (1916) 482-496, Müntz-Szász theorem; Rudin Real &
Complex; Lean states integer-exponent `ℕ→ℕ` `StrictMono` with `0∈range` case as closure `= ⊤` iff
non-summable reciprocals.
-/
public theorem muntz_szasz_nat
    (Λ : ℕ → ℕ)
    (hΛ_strict : StrictMono Λ)
    (hΛ_zero : Λ 0 = 0) :
    (Submodule.span ℝ (Set.range (fun n : ℕ =>
        ((Polynomial.X : Polynomial ℝ) ^ Λ n).toContinuousMapOn I))).topologicalClosure = ⊤
    ↔ ¬Summable (fun n : ℕ => ((Λ (n + 1) : ℝ)⁻¹)) := by
  constructor
  · exact not_summable_of_closure_eq_top hΛ_strict
  · refine fun hdiv => top_unique fun f _ => ?_
    have hf : f ∈ closure (polynomialFunctions I : Set C(I, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions_closure_eq_top']
      trivial
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) hf
    rw [polynomialFunctions_coe]
    rintro _ ⟨P, rfl⟩
    rw [P.as_sum_support, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← Polynomial.smul_X_eq_monomial, map_smul]
    exact Submodule.smul_mem _ _ (X_pow_mem_closure hΛ_strict hΛ_zero hdiv j)

end MathlibExt.Analysis.FunctionalAnalysis.MuntzSzaszWanted
