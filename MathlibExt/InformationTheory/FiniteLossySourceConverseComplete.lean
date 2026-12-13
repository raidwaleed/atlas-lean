/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteRateDistortion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Converse for lossy coding of a finite memoryless source

This module proves the finite-alphabet rate-distortion properties and finite-blocklength converse
for a memoryless source $X^n \sim p^{\otimes n}$ (Polyanskiy and Wu, 2024, Theorem 24.3,
Corollary 24.6, and Theorems 24.7–24.8):

* `finiteRateDistortion p d` is antitone and convex on $\mathbb{R}$ (taking values in
  $\mathbb{R}_{\ge 0}^\infty$ so infeasible budgets evaluate to $\infty$);
* any randomized $(n, M)$ block code $(\mathrm{enc}, \mathrm{dec})$ achieving expected average
  per-letter distortion at most $D$ satisfies
  $R(D) \le \frac{\log_2 M}{n}$.
-/

public section

open scoped NNReal ENNReal BigOperators

namespace InformationTheory

section Helpers

private lemma pmf_sum_coe {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, q a = 1 := by
  simpa [tsum_fintype] using q.tsum_coe

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a, (q a).toReal = 1 := by
  have h : (∑ a, q a).toReal = (1 : ℝ≥0∞).toReal := congr_arg ENNReal.toReal (pmf_sum_coe q)
  rw [ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top q a, ENNReal.toReal_one] at h
  exact h

private lemma finiteMutualInformation_nonneg {α β : Type*} [Finite α] [Finite β]
    (q : PMF (α × β)) : 0 ≤ finiteMutualInformation q := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [finiteMutualInformation_eq]
  linarith [shannonEntropy_le_add q]

private lemma finiteMutualInformation_le_shannonEntropy_snd {α β : Type*} [Finite α] [Fintype β]
    (q : PMF (α × β)) : finiteMutualInformation q ≤ shannonEntropy (q.map Prod.snd) := by
  have : Fintype α := Fintype.ofFinite α
  rw [finiteMutualInformation_eq, shannonEntropy_eq_add_finiteConditionalEntropy q]
  linarith [finiteConditionalEntropy_nonneg q]

private lemma shannonEntropy_le_logb_card {M : ℕ} (hM : 0 < M) (q : PMF (Fin M)) :
    shannonEntropy q ≤ Real.logb 2 M := by
  have hMne : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  let u : PMF (Fin M) := PMF.ofFintype (fun _ : Fin M ↦ (M : ℝ≥0∞)⁻¹) <| by
    simp [ENNReal.mul_inv_cancel hMne hMtop]
  have hu : ∀ m : Fin M, u m = (M : ℝ≥0∞)⁻¹ := fun _ ↦ rfl
  have hinv_ne : (M : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hMtop
  have hle := shannonEntropy_le_crossEntropy q u
  have hsurp : ∀ m : Fin M, (surprisal (u m)).toReal = Real.logb 2 M := by
    intro m
    rw [hu m, surprisal_of_ne_zero hinv_ne]
    have hlog : -Real.logb 2 ((M : ℝ≥0∞)⁻¹).toReal = Real.logb 2 M := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.logb_inv, neg_neg]
    rw [hlog, ENNReal.toReal_ofReal (Real.logb_nonneg one_lt_two (by exact_mod_cast hM))]
  have hfin : crossEntropy q u ≠ ⊤ := by
    rw [ne_eq, crossEntropy_eq_top_iff]
    push Not
    intro m hu0
    rw [hu m] at hu0
    exact absurd hu0 hinv_ne
  have hce_eq : (crossEntropy q u).toReal = Real.logb 2 M := by
    unfold crossEntropy
    rw [ENNReal.toReal_sum fun m _ ↦ by
      refine ENNReal.mul_ne_top (PMF.apply_ne_top q m) ?_
      rw [ne_eq, surprisal_eq_top_iff, hu m]
      exact hinv_ne]
    simp_rw [ENNReal.toReal_mul, hsurp, ← Finset.sum_mul, pmf_sum_toReal q, one_mul]
  have hcross : crossEntropy q u = ENNReal.ofReal (Real.logb 2 M) := by
    rw [← ENNReal.ofReal_toReal hfin, hce_eq]
  rw [hcross] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.logb_nonneg one_lt_two (by exact_mod_cast hM))).mp hle

private noncomputable def bernPMF (t : ℝ≥0) (ht : t ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (t : ℝ≥0∞) else ((1 - t : ℝ≥0) : ℝ≥0∞)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, add_tsub_cancel_of_le ht,
      ENNReal.coe_one]

private lemma bernPMF_true (t : ℝ≥0) (ht : t ≤ 1) : bernPMF t ht true = (t : ℝ≥0∞) := by
  simp [bernPMF, PMF.ofFintype_apply]

private lemma bernPMF_false (t : ℝ≥0) (ht : t ≤ 1) :
    bernPMF t ht false = ((1 - t : ℝ≥0) : ℝ≥0∞) := by
  simp [bernPMF, PMF.ofFintype_apply]

private lemma neg_sum_mul_log_eq_sum_negMulLog {γ : Type*} [Fintype γ] (q : PMF γ) :
    -∑ d : γ, (q d).toReal * Real.log (q d).toReal = ∑ d : γ, Real.negMulLog (q d).toReal := by
  simp [Real.negMulLog, Finset.sum_neg_distrib]

private lemma shannonEntropy_bernoulli_mix {α : Type*} [Fintype α]
    (pT pF : PMF α) (t : ℝ≥0) (ht : t ≤ 1) :
    let B : PMF Bool := bernPMF t ht
    let m : PMF (α × Bool) := B.bind fun b ↦ (if b then pT else pF).map fun a ↦ (a, b)
    shannonEntropy m = shannonEntropy B + (t : ℝ) * shannonEntropy pT +
      (1 - (t : ℝ)) * shannonEntropy pF := by
  intro B m
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices h : shannonEntropy m * Real.log 2 =
      (shannonEntropy B + (t : ℝ) * shannonEntropy pT +
        (1 - (t : ℝ)) * shannonEntropy pF) * Real.log 2 by
    exact mul_right_cancel₀ hlog2.ne' h
  rw [add_mul, add_mul, mul_assoc, mul_assoc, shannonEntropy_mul_log_two,
    shannonEntropy_mul_log_two, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two,
    neg_sum_mul_log_eq_sum_negMulLog, neg_sum_mul_log_eq_sum_negMulLog,
    neg_sum_mul_log_eq_sum_negMulLog, neg_sum_mul_log_eq_sum_negMulLog]
  have hmT : ∀ a : α, (m (a, true)).toReal = (t : ℝ) * (pT a).toReal := by
    intro a
    have : m (a, true) = (t : ℝ≥0∞) * pT a := by
      simp only [m, B, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
        bernPMF_true, bernPMF_false, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        split_ifs with h
        · exact False.elim (ha' (Prod.mk.inj h).1.symm)
        · rfl
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [this, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hmF : ∀ a : α, (m (a, false)).toReal = (1 - (t : ℝ)) * (pF a).toReal := by
    intro a
    have : m (a, false) = ((1 - t : ℝ≥0) : ℝ≥0∞) * pF a := by
      simp only [m, B, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
        bernPMF_true, bernPMF_false, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.sum_eq_zero (fun a' _ ↦ by
        split_ifs with h
        · cases (Prod.mk.inj h).2
        · rfl), mul_zero, zero_add]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        split_ifs with h
        · exact False.elim (ha' (Prod.mk.inj h).1.symm)
        · rfl
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [this, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one]
  have hBT : (B true).toReal = (t : ℝ) := by
    rw [show B true = (t : ℝ≥0∞) from bernPMF_true t ht, ENNReal.coe_toReal]
  have hBF : (B false).toReal = 1 - (t : ℝ) := by
    rw [show B false = ((1 - t : ℝ≥0) : ℝ≥0∞) from bernPMF_false t ht,
      ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one]
  have hsplit : ∑ x : α × Bool, Real.negMulLog (m x).toReal =
      (∑ a : α, Real.negMulLog ((t : ℝ) * (pT a).toReal)) +
      (∑ a : α, Real.negMulLog ((1 - (t : ℝ)) * (pF a).toReal)) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp_rw [hmT, hmF]
  have hsum_scale : ∀ (c : ℝ) (q : PMF α),
      ∑ a : α, Real.negMulLog (c * (q a).toReal) =
        Real.negMulLog c + c * ∑ a : α, Real.negMulLog (q a).toReal := by
    intro c q
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      pmf_sum_toReal q, one_mul]
  rw [hsplit, hsum_scale (t : ℝ) pT, hsum_scale (1 - (t : ℝ)) pF, Fintype.sum_bool, hBT, hBF]
  ring

private lemma finiteMutualInformation_convex_channel {X Y : Type*} [Finite X] [Finite Y]
    (p : PMF X) (W₁ W₂ : X → PMF Y) (t : ℝ≥0) (ht : t ≤ 1) :
    let W : X → PMF Y := fun x ↦ (bernPMF t ht).bind fun b ↦ if b then W₁ x else W₂ x
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    let q₁ := p.bind fun x ↦ (W₁ x).map (Prod.mk x)
    let q₂ := p.bind fun x ↦ (W₂ x).map (Prod.mk x)
    finiteMutualInformation q ≤
      (t : ℝ) * finiteMutualInformation q₁ + (1 - (t : ℝ)) * finiteMutualInformation q₂ := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  intro W q q₁ q₂
  let B : PMF Bool := bernPMF t ht
  let r : PMF (X × Y × Bool) :=
    p.bind fun x ↦ B.bind fun b ↦ (if b then W₁ x else W₂ x).map fun y ↦ (x, y, b)
  have hr_comm : r = B.bind fun b ↦ p.bind fun x ↦
      (if b then W₁ x else W₂ x).map fun y ↦ (x, y, b) :=
    PMF.bind_comm p B _
  have hr_xy : r.map (fun z ↦ (z.1, z.2.1)) = q := by
    simp only [r, q, W, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  have hr_x : r.map Prod.fst = p := by
    have : r.map Prod.fst = (r.map fun z ↦ (z.1, z.2.1)).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [this, hr_xy]
    ext x
    simp [q, PMF.map_bind, PMF.map_comp]
  have hq₁_x : q₁.map Prod.fst = p := by
    ext x; simp [q₁, PMF.map_bind, PMF.map_comp]
  have hq₂_x : q₂.map Prod.fst = p := by
    ext x; simp [q₂, PMF.map_bind, PMF.map_comp]
  let r' : PMF (X × Bool × Y) := r.map fun z ↦ (z.1, z.2.2, z.2.1)
  have hchain := finiteMutualInformation_chain_rule r'
  have hcmi_nn := finiteConditionalMutualInformation_nonneg r'
  have hr'_xy : r'.map (fun z ↦ (z.1, z.2.2)) = q := by
    rw [← hr_xy, PMF.map_comp]; rfl
  have hr'_eq : finiteMutualInformation r' = finiteMutualInformation r := by
    rw [finiteMutualInformation_eq, finiteMutualInformation_eq]
    have h1 : r'.map Prod.fst = r.map Prod.fst := by rw [PMF.map_comp]; rfl
    have h2 : shannonEntropy (r'.map Prod.snd) = shannonEntropy (r.map Prod.snd) := by
      rw [PMF.map_comp]
      exact shannonEntropy_map_equiv_comp r Prod.snd (Equiv.prodComm Y Bool)
    have h3 : shannonEntropy r' = shannonEntropy r :=
      shannonEntropy_map_equiv r ((Equiv.refl X).prodCongr (Equiv.prodComm Y Bool))
    rw [h1, h2, h3]
  have hle : finiteMutualInformation q ≤ finiteMutualInformation r := by
    rw [← hr'_xy, ← hr'_eq]; linarith
  have hr_yb : r.map Prod.snd =
      B.bind fun b ↦ (if b then q₁.map Prod.snd else q₂.map Prod.snd).map fun y ↦ (y, b) := by
    rw [hr_comm, PMF.map_bind]
    congr 1; ext b
    cases b <;> simp [q₁, q₂, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hr_xyb : r.map (fun z ↦ ((z.1, z.2.1), z.2.2)) =
      B.bind fun b ↦ (if b then q₁ else q₂).map fun xy ↦ (xy, b) := by
    rw [hr_comm, PMF.map_bind]
    congr 1; ext b
    cases b <;> simp [q₁, q₂, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hHyb : shannonEntropy (r.map Prod.snd) =
      shannonEntropy B + (t : ℝ) * shannonEntropy (q₁.map Prod.snd) +
        (1 - (t : ℝ)) * shannonEntropy (q₂.map Prod.snd) := by
    rw [hr_yb]
    exact shannonEntropy_bernoulli_mix (q₁.map Prod.snd) (q₂.map Prod.snd) t ht
  have hHxyb : shannonEntropy r =
      shannonEntropy B + (t : ℝ) * shannonEntropy q₁ + (1 - (t : ℝ)) * shannonEntropy q₂ := by
    have heq : shannonEntropy r = shannonEntropy (r.map fun z ↦ ((z.1, z.2.1), z.2.2)) :=
      (shannonEntropy_map_equiv r (Equiv.prodAssoc X Y Bool).symm).symm
    rw [heq, hr_xyb]
    exact shannonEntropy_bernoulli_mix q₁ q₂ t ht
  have hIr : finiteMutualInformation r =
      (t : ℝ) * finiteMutualInformation q₁ + (1 - (t : ℝ)) * finiteMutualInformation q₂ := by
    rw [finiteMutualInformation_eq, finiteMutualInformation_eq, finiteMutualInformation_eq,
      hr_x, hq₁_x, hq₂_x, hHyb, hHxyb]
    ring
  linarith

private lemma distortionMean_convex_channel {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) (W₁ W₂ : X → PMF Y) (t : ℝ≥0) (ht : t ≤ 1) :
    let W : X → PMF Y := fun x ↦ (bernPMF t ht).bind fun b ↦ if b then W₁ x else W₂ x
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    let q₁ := p.bind fun x ↦ (W₁ x).map (Prod.mk x)
    let q₂ := p.bind fun x ↦ (W₂ x).map (Prod.mk x)
    distortionMean d q = (t : ℝ) * distortionMean d q₁ + (1 - (t : ℝ)) * distortionMean d q₂ := by
  intro W q q₁ q₂
  have hq_eq : q = (bernPMF t ht).bind fun b ↦ if b then q₁ else q₂ := by
    have h1 : q = p.bind fun x ↦ (bernPMF t ht).bind fun b ↦
        (if b then W₁ x else W₂ x).map (Prod.mk x) := by
      simp [q, W, PMF.map_bind]
    rw [h1, PMF.bind_comm]
    congr 1; ext b
    cases b <;> rfl
  have hq_pt : ∀ xy : X × Y,
      (q xy).toReal = (t : ℝ) * (q₁ xy).toReal + (1 - (t : ℝ)) * (q₂ xy).toReal := by
    intro xy
    have h1 : q xy = (t : ℝ≥0∞) * q₁ xy + ((1 - t : ℝ≥0) : ℝ≥0∞) * q₂ xy := by
      rw [hq_eq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp [bernPMF_true, bernPMF_false]
    rw [h1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_sub ht, NNReal.coe_one]
  unfold distortionMean
  simp_rw [hq_pt, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma finiteRateDistortion_convex {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) (a b : ℝ) (t : ℝ≥0) (ht : t ≤ 1) :
    finiteRateDistortion p d ((t : ℝ) * a + (1 - (t : ℝ)) * b) ≤
      (t : ℝ≥0∞) * finiteRateDistortion p d a +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  by_cases ht1 : t = 1
  · subst ht1; simp
  have h1t0 : (1 - t : ℝ≥0) ≠ 0 := by
    intro h
    apply ht1
    exact le_antisymm ht (tsub_eq_zero_iff_le.mp h)
  have ht_ne : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht0
  have h1t_ne : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr h1t0
  by_cases ha : finiteRateDistortion p d a = ⊤
  · rw [ha, ENNReal.mul_top ht_ne, top_add]; exact le_top
  by_cases hb : finiteRateDistortion p d b = ⊤
  · rw [hb, ENNReal.mul_top h1t_ne, add_top]; exact le_top
  have hpair : ∀ (W₁ W₂ : X → PMF Y),
      distortionMean d (p.bind fun x ↦ (W₁ x).map (Prod.mk x)) ≤ a →
      distortionMean d (p.bind fun x ↦ (W₂ x).map (Prod.mk x)) ≤ b →
      finiteRateDistortion p d ((t : ℝ) * a + (1 - (t : ℝ)) * b) ≤
        (t : ℝ≥0∞) * ENNReal.ofReal (finiteMutualInformation
          (p.bind fun x ↦ (W₁ x).map (Prod.mk x))) +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (finiteMutualInformation
          (p.bind fun x ↦ (W₂ x).map (Prod.mk x))) := by
    intro W₁ W₂ h₁ h₂
    let W : X → PMF Y := fun x ↦ (bernPMF t ht).bind fun b' ↦ if b' then W₁ x else W₂ x
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    let q₁ := p.bind fun x ↦ (W₁ x).map (Prod.mk x)
    let q₂ := p.bind fun x ↦ (W₂ x).map (Prod.mk x)
    have hdist : distortionMean d q ≤ (t : ℝ) * a + (1 - (t : ℝ)) * b := by
      rw [distortionMean_convex_channel p d W₁ W₂ t ht]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
      have h1t_nn : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht)
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ ht_nn) (mul_le_mul_of_nonneg_left h₂ h1t_nn)
    have hmi := finiteMutualInformation_convex_channel p W₁ W₂ t ht
    have hle : finiteRateDistortion p d ((t : ℝ) * a + (1 - (t : ℝ)) * b) ≤
        ENNReal.ofReal (finiteMutualInformation q) :=
      iInf_le_of_le W (iInf_le_of_le hdist le_rfl)
    refine hle.trans ((ENNReal.ofReal_le_ofReal hmi).trans ?_)
    rw [ENNReal.ofReal_add (mul_nonneg t.coe_nonneg (finiteMutualInformation_nonneg q₁))
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) (finiteMutualInformation_nonneg q₂)),
      ENNReal.ofReal_mul t.coe_nonneg,
      ENNReal.ofReal_mul (sub_nonneg.mpr (by exact_mod_cast ht)),
      ENNReal.ofReal_coe_nnreal]
    have hsub : ENNReal.ofReal (1 - (t : ℝ)) = ((1 - t : ℝ≥0) : ℝ≥0∞) := by
      rw [← NNReal.coe_one, ← NNReal.coe_sub ht, ENNReal.ofReal_coe_nnreal]
    rw [hsub]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  have hlt_a : finiteRateDistortion p d a < finiteRateDistortion p d a + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right ha hε0.ne'
  have hlt_b : finiteRateDistortion p d b < finiteRateDistortion p d b + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right hb hε0.ne'
  unfold finiteRateDistortion at hlt_a hlt_b
  obtain ⟨W₁, hW₁⟩ := iInf_lt_iff.mp hlt_a
  obtain ⟨h₁, hmi₁⟩ := iInf_lt_iff.mp hW₁
  obtain ⟨W₂, hW₂⟩ := iInf_lt_iff.mp hlt_b
  obtain ⟨h₂, hmi₂⟩ := iInf_lt_iff.mp hW₂
  calc finiteRateDistortion p d ((t : ℝ) * a + (1 - (t : ℝ)) * b)
      ≤ (t : ℝ≥0∞) * ENNReal.ofReal (finiteMutualInformation
          (p.bind fun x ↦ (W₁ x).map (Prod.mk x))) +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (finiteMutualInformation
          (p.bind fun x ↦ (W₂ x).map (Prod.mk x))) := hpair W₁ W₂ h₁ h₂
    _ ≤ (t : ℝ≥0∞) * (finiteRateDistortion p d a + (ε : ℝ≥0∞)) +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * (finiteRateDistortion p d b + (ε : ℝ≥0∞)) :=
        add_le_add (mul_le_mul_right hmi₁.le _) (mul_le_mul_right hmi₂.le _)
    _ = (t : ℝ≥0∞) * finiteRateDistortion p d a +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b +
        ((t : ℝ≥0∞) + ((1 - t : ℝ≥0) : ℝ≥0∞)) * (ε : ℝ≥0∞) := by ring
    _ = (t : ℝ≥0∞) * finiteRateDistortion p d a +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b + (ε : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le ht, ENNReal.coe_one, one_mul]

private lemma finiteRateDistortion_avg_le {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (d : X → Y → ℝ≥0) :
    ∀ (n : ℕ) (_hn : 0 < n) (f : Fin n → ℝ),
      finiteRateDistortion p d ((∑ i, f i) / n) ≤
        ((n : ℝ≥0∞)⁻¹) * ∑ i, finiteRateDistortion p d (f i) := by
  intro n
  induction n with
  | zero => intro hn; exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    intro _ f
    cases k with
    | zero =>
      simp
    | succ m =>
      let n₁ : ℕ := m + 1
      have hn₁ : 0 < n₁ := Nat.succ_pos m
      have hpos : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
      let t : ℝ≥0 := ⟨1 / ((n₁ : ℝ) + 1), by positivity⟩
      have ht : t ≤ 1 := by
        change (1 / ((n₁ : ℝ) + 1)) ≤ 1
        rw [div_le_one hpos]
        have : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
        linarith
      have h1t : (1 - (t : ℝ)) = (n₁ : ℝ) / ((n₁ : ℝ) + 1) := by
        change 1 - 1 / ((n₁ : ℝ) + 1) = (n₁ : ℝ) / ((n₁ : ℝ) + 1)
        field_simp [hpos.ne']
        ring
      have havg : (∑ i : Fin (n₁ + 1), f i) / ((n₁ : ℝ) + 1) =
          (t : ℝ) * f 0 + (1 - (t : ℝ)) * ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ)) := by
        rw [Fin.sum_univ_succ, h1t]
        change (f 0 + ∑ i : Fin n₁, f i.succ) / ((n₁ : ℝ) + 1) =
          1 / ((n₁ : ℝ) + 1) * f 0 + (n₁ : ℝ) / ((n₁ : ℝ) + 1) *
            ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ))
        have hn₁ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
        field_simp [hn₁ne, hpos.ne']
      have hconv := finiteRateDistortion_convex p d (f 0)
        ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ)) t ht
      have hih := ih hn₁ (fun i ↦ f i.succ)
      have hcast : ((n₁ + 1 : ℕ) : ℝ) = (n₁ : ℝ) + 1 := by push_cast; ring
      change finiteRateDistortion p d ((∑ i : Fin (n₁ + 1), f i) / ((n₁ + 1 : ℕ) : ℝ)) ≤
        ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n₁ + 1), finiteRateDistortion p d (f i)
      rw [hcast, havg]
      refine hconv.trans ?_
      have h1t_enn : ((1 - t : ℝ≥0) : ℝ≥0∞) = (n₁ : ℝ≥0∞) * ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub ht, NNReal.coe_one, h1t,
          div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_inv_of_pos hpos, ← hcast, ENNReal.ofReal_natCast]
      have ht_enn : (t : ℝ≥0∞) = ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal (1 / ((n₁ : ℝ) + 1)) = ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹
        rw [one_div, ENNReal.ofReal_inv_of_pos hpos, ← hcast, ENNReal.ofReal_natCast]
      have hmul : ((1 - t : ℝ≥0) : ℝ≥0∞) *
          finiteRateDistortion p d ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ)) ≤
          ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin n₁, finiteRateDistortion p d (f i.succ) := by
        calc ((1 - t : ℝ≥0) : ℝ≥0∞) *
              finiteRateDistortion p d ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ))
            ≤ ((1 - t : ℝ≥0) : ℝ≥0∞) *
              ((n₁ : ℝ≥0∞)⁻¹ * ∑ i : Fin n₁, finiteRateDistortion p d (f i.succ)) :=
              mul_le_mul_right hih _
          _ = (((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n₁ : ℝ≥0∞) * (n₁ : ℝ≥0∞)⁻¹)) *
              ∑ i : Fin n₁, finiteRateDistortion p d (f i.succ) := by
              rw [h1t_enn]; ring
          _ = ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin n₁, finiteRateDistortion p d (f i.succ) := by
              rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn₁.ne')
                (ENNReal.natCast_ne_top _), mul_one]
      calc (t : ℝ≥0∞) * finiteRateDistortion p d (f 0) +
            ((1 - t : ℝ≥0) : ℝ≥0∞) *
              finiteRateDistortion p d ((∑ i : Fin n₁, f i.succ) / (n₁ : ℝ))
          ≤ ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * finiteRateDistortion p d (f 0) +
            ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin n₁, finiteRateDistortion p d (f i.succ) := by
            rw [ht_enn]; exact add_le_add le_rfl hmul
        _ = ((n₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n₁ + 1), finiteRateDistortion p d (f i) := by
            simp [Fin.sum_univ_succ, mul_add]

/-- Product PMF `p^⊗n` on `Fin n → X`. -/
private noncomputable def prodPMF {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) :
    PMF (Fin n → X) :=
  PMF.ofFintype (fun x ↦ ∏ i : Fin n, p (x i)) <| by
    have h := Fintype.prod_sum (fun (_ : Fin n) (a : X) ↦ p a)
    calc ∑ x : Fin n → X, ∏ i : Fin n, p (x i)
        = ∏ _i : Fin n, ∑ a : X, p a := h.symm
      _ = 1 := by simp [pmf_sum_coe p]

private lemma prodPMF_apply {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) (x : Fin n → X) :
    prodPMF p n x = ∏ i : Fin n, p (x i) := rfl

private lemma prodPMF_map_eval {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) (i : Fin n) :
    (prodPMF p n).map (fun x ↦ x i) = p := by
  ext a
  rw [PMF.map_apply, tsum_fintype]
  let e : (Fin n → X) ≃ X × ({j : Fin n // j ≠ i} → X) :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun z k ↦ if hk : k = i then z.1 else z.2 ⟨k, hk⟩
      left_inv := fun x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun ⟨a₀, y⟩ ↦ by
        ext
        · simp
        · rename_i j; simp [j.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
    have hfact : ∑ y : {j : Fin n // j ≠ i} → X,
        (prodPMF p n) (fun k ↦ if hk : k = i then a else y ⟨k, hk⟩) =
        p a * ∑ y : {j : Fin n // j ≠ i} → X, ∏ j : {j : Fin n // j ≠ i}, p (y j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
        fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hfact]
    have hprod : ∑ y : {j : Fin n // j ≠ i} → X, ∏ j : {j : Fin n // j ≠ i}, p (y j) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {j : Fin n // j ≠ i}) (a : X) ↦ p a)]
      simp [pmf_sum_coe p]
    rw [hprod, mul_one]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hfun : (e.symm (a', y)) i = a' := by simp [e]
    rw [hfun]
    split_ifs with h
    · exact False.elim (ha' h.symm)
    · rfl
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma prodPMF_map_cons {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) :
    (prodPMF p (n + 1)).map (fun x ↦ (x 0, fun i : Fin n ↦ x i.succ)) =
      p.bind fun a ↦ (prodPMF p n).map (Prod.mk a) := by
  ext ⟨a, y⟩
  rw [PMF.map_apply, PMF.bind_apply]
  rw [tsum_eq_single (Fin.cons a y)]
  · simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, prodPMF_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single a]
    · simp only [PMF.map_apply, prodPMF_apply]
      congr 1
      rw [tsum_eq_single y]
      · simp
      · intro y' hy'
        split_ifs with h
        · exact False.elim (hy' (Prod.mk.inj h).2.symm)
        · rfl
    · intro a' ha'
      have h0 : ((prodPMF p n).map (Prod.mk a')) (a, y) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with heq
        · exact False.elim (ha' (Prod.mk.inj heq).1.symm)
        · rfl
      rw [h0, mul_zero]
  · intro x hx
    split_ifs with heq
    · refine False.elim (hx ?_)
      ext k
      refine Fin.cases ?_ ?_ k
      · simpa using (Prod.mk.inj heq).1.symm
      · intro i; simpa using congr_fun (Prod.mk.inj heq).2.symm i
    · rfl

private lemma shannonEntropy_prod_indep {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) :
    shannonEntropy (p.bind fun a ↦ q.map (Prod.mk a)) = shannonEntropy p + shannonEntropy q := by
  let pq : PMF (α × β) := p.bind fun a ↦ q.map (Prod.mk a)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices h : shannonEntropy pq * Real.log 2 =
      (shannonEntropy p + shannonEntropy q) * Real.log 2 from mul_right_cancel₀ hlog2.ne' h
  rw [add_mul, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two,
    neg_sum_mul_log_eq_sum_negMulLog, neg_sum_mul_log_eq_sum_negMulLog,
    neg_sum_mul_log_eq_sum_negMulLog]
  have hpq : ∀ a b, (pq (a, b)).toReal = (p a).toReal * (q b).toReal := by
    intro a b
    have : pq (a, b) = p a * q b := by
      simp only [pq, PMF.bind_apply, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'
          split_ifs with h
          · exact False.elim (hb' (Prod.mk.inj h).2.symm)
          · rfl
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro a' _ ha'
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ ↦ ?_)
        split_ifs with h
        · exact False.elim (ha' (Prod.mk.inj h).1.symm)
        · rfl
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [this, ENNReal.toReal_mul]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α, ∑ b : β, Real.negMulLog ((p a).toReal * (q b).toReal) =
      (p a).toReal * ∑ b : β, Real.negMulLog (q b).toReal + Real.negMulLog (p a).toReal := by
    intro a
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      pmf_sum_toReal q, one_mul]
    ring
  simp_rw [hpq, hinner, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal p, one_mul]
  ring

private lemma finiteMutualInformation_pair_ge_add {X₀ X₁ Y₀ Y₁ : Type*}
    [Fintype X₀] [Fintype X₁] [Finite Y₀] [Finite Y₁]
    (Q : PMF ((X₀ × X₁) × (Y₀ × Y₁)))
    (hindep : shannonEntropy (Q.map Prod.fst) =
      shannonEntropy (Q.map fun z ↦ z.1.1) + shannonEntropy (Q.map fun z ↦ z.1.2)) :
    finiteMutualInformation (Q.map fun z ↦ (z.1.1, z.2.1)) +
      finiteMutualInformation (Q.map fun z ↦ (z.1.2, z.2.2)) ≤
      finiteMutualInformation Q := by
  have : Fintype Y₀ := Fintype.ofFinite Y₀
  have : Fintype Y₁ := Fintype.ofFinite Y₁
  have h1 := finiteConditionalMutualInformation_nonneg (Q.map fun z ↦ (z.1.1, z.2.2, z.2.1))
  have h2 := finiteConditionalMutualInformation_nonneg
    (Q.map fun z ↦ (z.1.2, (z.1.1, z.2.1), z.2.2))
  rw [finiteConditionalMutualInformation_eq] at h1 h2
  rw [finiteMutualInformation_eq, finiteMutualInformation_eq, finiteMutualInformation_eq]
  simp only [PMF.map_comp, Function.comp_def] at h1 h2 ⊢
  have e1 : shannonEntropy (Q.map fun z ↦ (z.2.2, z.2.1)) = shannonEntropy (Q.map Prod.snd) :=
    shannonEntropy_map_equiv_comp Q Prod.snd (Equiv.prodComm Y₀ Y₁)
  have e2 : shannonEntropy (Q.map fun z ↦ ((z.1.1, z.2.1), z.2.2)) =
      shannonEntropy (Q.map fun z ↦ (z.1.1, z.2.2, z.2.1)) :=
    shannonEntropy_map_equiv_comp Q (fun z ↦ (z.1.1, z.2.2, z.2.1))
      ((Equiv.refl X₀).prodCongr (Equiv.prodComm Y₁ Y₀) |>.trans (Equiv.prodAssoc X₀ Y₀ Y₁).symm)
  have e3 : shannonEntropy (Q.map fun z ↦ (z.1.2, (z.1.1, z.2.1), z.2.2)) = shannonEntropy Q := by
    let eqv : (X₀ × X₁) × (Y₀ × Y₁) ≃ X₁ × (X₀ × Y₀) × Y₁ :=
      { toFun := fun z ↦ (z.1.2, (z.1.1, z.2.1), z.2.2)
        invFun := fun w ↦ ((w.2.1.1, w.1), (w.2.1.2, w.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl }
    exact shannonEntropy_map_equiv Q eqv
  rw [e1] at h1
  rw [e2, e3] at h2
  linarith

private lemma sum_finiteMutualInformation_le_block {X Y : Type*} [Fintype X] [Finite Y]
    (p : PMF X) : ∀ (n : ℕ) (Q : PMF ((Fin n → X) × (Fin n → Y))),
      Q.map Prod.fst = prodPMF p n →
      ∑ i : Fin n, finiteMutualInformation (Q.map fun z ↦ (z.1 i, z.2 i)) ≤
        finiteMutualInformation Q := by
  have : Fintype Y := Fintype.ofFinite Y
  intro n
  induction n with
  | zero =>
    intro Q _
    simp [finiteMutualInformation_nonneg Q]
  | succ m ih =>
    intro Q hQfst
    let eX : (Fin (m + 1) → X) ≃ X × (Fin m → X) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := fun x ↦ by ext k; exact Fin.cases (by simp) (fun i ↦ by simp) k
        right_inv := fun ⟨a, y⟩ ↦ by ext <;> simp }
    let eY : (Fin (m + 1) → Y) ≃ Y × (Fin m → Y) :=
      { toFun := fun y ↦ (y 0, fun i ↦ y i.succ)
        invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := fun y ↦ by ext k; exact Fin.cases (by simp) (fun i ↦ by simp) k
        right_inv := fun ⟨a, y⟩ ↦ by ext <;> simp }
    let Q' : PMF ((X × (Fin m → X)) × (Y × (Fin m → Y))) :=
      Q.map fun z ↦ (eX z.1, eY z.2)
    have hQ'fst : Q'.map Prod.fst = p.bind fun a ↦ (prodPMF p m).map (Prod.mk a) := by
      have : Q'.map Prod.fst = (Q.map Prod.fst).map eX := by rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [this, hQfst]
      exact prodPMF_map_cons p m
    have hindep : shannonEntropy (Q'.map Prod.fst) =
        shannonEntropy (Q'.map fun z ↦ z.1.1) + shannonEntropy (Q'.map fun z ↦ z.1.2) := by
      rw [hQ'fst, shannonEntropy_prod_indep]
      have h1 : Q'.map (fun z ↦ z.1.1) = p := by
        have : Q'.map (fun z ↦ z.1.1) = (Q'.map Prod.fst).map Prod.fst :=
          (PMF.map_comp Prod.fst Q' Prod.fst).symm
        rw [this, hQ'fst]
        ext a; simp [PMF.map_bind, PMF.map_comp]
      have h2 : Q'.map (fun z ↦ z.1.2) = prodPMF p m := by
        have : Q'.map (fun z ↦ z.1.2) = (Q'.map Prod.fst).map Prod.snd :=
          (PMF.map_comp Prod.fst Q' Prod.snd).symm
        rw [this, hQ'fst]
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
        exact PMF.map_id _
      rw [h1, h2]
    have hpair := finiteMutualInformation_pair_ge_add Q' hindep
    have htail_fst : (Q'.map fun z ↦ (z.1.2, z.2.2)).map Prod.fst = prodPMF p m := by
      have : (Q'.map fun z ↦ (z.1.2, z.2.2)).map Prod.fst = (Q'.map Prod.fst).map Prod.snd := by
        rw [PMF.map_comp (fun z ↦ (z.1.2, z.2.2)) Q' Prod.fst, PMF.map_comp Prod.fst Q' Prod.snd]
        rfl
      rw [this, hQ'fst]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact PMF.map_id _
    have hih := ih (Q'.map fun z ↦ (z.1.2, z.2.2)) htail_fst
    have hQ'_mi : finiteMutualInformation Q' = finiteMutualInformation Q := by
      rw [finiteMutualInformation_eq, finiteMutualInformation_eq]
      have h1 : shannonEntropy (Q'.map Prod.fst) = shannonEntropy (Q.map Prod.fst) := by
        have : Q'.map Prod.fst = (Q.map Prod.fst).map eX := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [this]; exact shannonEntropy_map_equiv _ eX
      have h2 : shannonEntropy (Q'.map Prod.snd) = shannonEntropy (Q.map Prod.snd) := by
        have : Q'.map Prod.snd = (Q.map Prod.snd).map eY := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [this]; exact shannonEntropy_map_equiv _ eY
      have h3 : shannonEntropy Q' = shannonEntropy Q :=
        shannonEntropy_map_equiv Q (eX.prodCongr eY)
      rw [h1, h2, h3]
    have hhead : Q'.map (fun z ↦ (z.1.1, z.2.1)) = Q.map (fun z ↦ (z.1 0, z.2 0)) := by
      rw [PMF.map_comp]; rfl
    have hsucc : ∀ i : Fin m,
        (Q'.map fun z ↦ (z.1.2, z.2.2)).map (fun z ↦ (z.1 i, z.2 i)) =
          Q.map (fun z ↦ (z.1 i.succ, z.2 i.succ)) := by
      intro i; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [Fin.sum_univ_succ]
    simp_rw [← hsucc]
    rw [← hhead, ← hQ'_mi]
    linarith

private lemma exists_channel_of_fst_eq {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y]
    (p : PMF X) (Q : PMF (X × Y)) (hfst : Q.map Prod.fst = p) :
    ∃ W : X → PMF Y, p.bind (fun x ↦ (W x).map (Prod.mk x)) = Q := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hsum_y : ∀ x : X, ∑ y : Y, Q (x, y) = p x := by
    intro x
    have h := congr_fun (congr_arg DFunLike.coe hfst) x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single x] at h
    · simpa using h
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with heq
      · exact False.elim (hx' heq.symm)
      · rfl
    · intro hx; exact absurd (Finset.mem_univ x) hx
  let W : X → PMF Y := fun x ↦
    if hx : p x = 0 then PMF.pure y₀
    else PMF.ofFintype (fun y ↦ Q (x, y) / p x) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum_y x, ENNReal.mul_inv_cancel hx (PMF.apply_ne_top p x)])
  refine ⟨W, ?_⟩
  ext ⟨x, y⟩
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single x]
  · rw [tsum_eq_single y]
    · simp only [↓reduceIte, W]
      by_cases hx : p x = 0
      · simp only [hx, ↓reduceDIte, zero_mul]
        have hle : Q (x, y) ≤ p x := by
          rw [← hsum_y x]
          exact Finset.single_le_sum (f := fun y' ↦ Q (x, y')) (fun _ _ ↦ zero_le)
            (Finset.mem_univ y)
        rw [hx] at hle
        exact (le_antisymm hle bot_le).symm
      · simp only [hx, ↓reduceDIte, PMF.ofFintype_apply,
          ENNReal.mul_div_cancel hx (PMF.apply_ne_top p x)]
    · intro y' hy'
      split_ifs with heq
      · exact False.elim (hy' (Prod.mk.inj heq).2.symm)
      · rfl
  · intro x' hx'
    refine mul_eq_zero_of_right _ ?_
    rw [tsum_fintype]
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    split_ifs with heq
    · exact False.elim (hx' (Prod.mk.inj heq).1.symm)
    · rfl

end Helpers

/-- The finite-alphabet rate-distortion function is nonincreasing and convex (including
infeasible budgets), and a block code attaining a distortion budget has at least this rate.
The blocklength and message count are positive. The two logarithms use the same bit unit. -/
theorem finiteLossySourceConverse {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PMF X) (d : X → Y → ℝ≥0) :
    Antitone (finiteRateDistortion p d) ∧
    (∀ (a b : ℝ) (t : ℝ≥0), t ≤ 1 →
      finiteRateDistortion p d (t * a + (1 - (t : ℝ)) * b) ≤
        (t : ℝ≥0∞) * finiteRateDistortion p d a +
          ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b) ∧
    (∀ (n M : ℕ), 0 < n → 0 < M →
      ∀ (enc : (Fin n → X) → PMF (Fin M)) (dec : Fin M → PMF (Fin n → Y)) (D : ℝ),
        (∑ x : Fin n → X, (∏ i, (p (x i)).toReal) *
          ∑ m : Fin M, ((enc x) m).toReal *
            ∑ y : Fin n → Y, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / n)) ≤ D →
          finiteRateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 M / n)) := by
  refine ⟨finiteRateDistortion_antitone p d,
    fun a b t ht ↦ finiteRateDistortion_convex p d a b t ht, ?_⟩
  intro n M hn hM enc dec D hdist_le
  let PX : PMF (Fin n → X) := prodPMF p n
  let J : PMF ((Fin n → X) × (Fin M × (Fin n → Y))) :=
    PX.bind fun x ↦ (enc x).bind fun m ↦ (dec m).map fun y ↦ (x, m, y)
  have hJ : ∀ x m y, J (x, m, y) = PX x * enc x m * dec m y := by
    intro x m y
    simp only [J, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single y]
        · simp [mul_assoc]
        · intro y' _ hy'
          split_ifs with h
          · exact False.elim (hy' (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
          · rfl
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro m' _ hm'
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y' _ ↦ ?_)
        split_ifs with h
        · exact False.elim (hm' (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
        · rfl
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro x' _ hx'
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' _ ↦
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y' _ ↦ ?_))
      split_ifs with h
      · exact False.elim (hx' (Prod.mk.inj h).1.symm)
      · rfl
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Step 1: Data processing inequality `I(X^n; Y^n) ≤ I(X^n; M)`
  have hmarkov : finiteConditionalMutualInformation (J.map fun t ↦ (t.1, t.2.2, t.2.1)) = 0 := by
    rw [finiteConditionalMutualInformation_eq_zero_iff]
    intro x y m
    have hxm : (J.map fun t ↦ (t.1, t.2.1)) (x, m) = PX x * enc x m := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hJ]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single m]
        · simp [← Finset.mul_sum, pmf_sum_coe]
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun y' _ ↦ ?_
          split_ifs with h
          · exact False.elim (hm' (Prod.mk.inj h).2.symm)
          · rfl
        · intro hm; exact absurd (Finset.mem_univ m) hm
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with h
        · exact False.elim (hx' (Prod.mk.inj h).1.symm)
        · rfl
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hm : (J.map fun t ↦ t.2.1) m = ∑ x' : Fin n → X, PX x' * enc x' m := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hJ]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp [← Finset.mul_sum, pmf_sum_coe]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with h
        · exact False.elim (hm' h.symm)
        · rfl
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hmy : (J.map fun t ↦ (t.2.2, t.2.1)) (y, m) = (J.map fun t ↦ t.2.1) m * dec m y := by
      rw [hm, Finset.sum_mul, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hJ]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'
          split_ifs with h
          · exact False.elim (hy' (Prod.mk.inj h).1.symm)
          · rfl
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        split_ifs with h
        · exact False.elim (hm' (Prod.mk.inj h).2.symm)
        · rfl
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have h1 : (J.map fun t ↦ (t.1, t.2.2, t.2.1)) (x, y, m) = J (x, m, y) := by
      rw [PMF.map_apply, tsum_eq_single (x, m, y)]
      · simp
      · intro ⟨x', m', y'⟩ hne
        split_ifs with heq
        · refine False.elim (hne ?_)
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
          simp [h1, h2, h3]
        · rfl
    have h2 : ((J.map fun t ↦ (t.1, t.2.2, t.2.1)).map fun t ↦ (t.1, t.2.2)) (x, m) =
        (J.map fun t ↦ (t.1, t.2.1)) (x, m) := by rw [PMF.map_comp]; rfl
    have h3 : ((J.map fun t ↦ (t.1, t.2.2, t.2.1)).map fun t ↦ t.2) (y, m) =
        (J.map fun t ↦ (t.2.2, t.2.1)) (y, m) := by rw [PMF.map_comp]; rfl
    have h4 : ((J.map fun t ↦ (t.1, t.2.2, t.2.1)).map fun t ↦ t.2.2) m =
        (J.map fun t ↦ t.2.1) m := by rw [PMF.map_comp]; rfl
    rw [h1, h2, h3, h4, hJ, hxm, hmy]
    ring
  have hdpi := finiteMutualInformation_le_left_of_markov J hmarkov
  -- Step 2: Cardinality bound `I(X^n; M) ≤ log₂ M`
  have hcard : finiteMutualInformation (J.map fun t ↦ (t.1, t.2.1)) ≤ Real.logb 2 M := by
    have h1 := finiteMutualInformation_le_shannonEntropy_snd (J.map fun t ↦ (t.1, t.2.1))
    have h2 := shannonEntropy_le_logb_card hM ((J.map fun t ↦ (t.1, t.2.1)).map Prod.snd)
    exact h1.trans h2
  -- Step 3: Block mutual information ≥ sum of coordinate mutual informations
  let Q : PMF ((Fin n → X) × (Fin n → Y)) := J.map fun t ↦ (t.1, t.2.2)
  have hQxy : ∀ x y, Q (x, y) = PX x * ∑ m : Fin M, enc x m * dec m y := by
    intro x y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hJ]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [mul_assoc]
      · intro y' _ hy'
        split_ifs with h
        · exact False.elim (hy' (Prod.mk.inj h).2.symm)
        · rfl
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun y' _ ↦ ?_
      split_ifs with h
      · exact False.elim (hx' (Prod.mk.inj h).1.symm)
      · rfl
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hQfst : Q.map Prod.fst = prodPMF p n := by
    ext x
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, hQxy, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, pmf_sum_coe, PX]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      split_ifs with h
      · exact False.elim (hx' h.symm)
      · rfl
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have htensor := sum_finiteMutualInformation_le_block p n Q hQfst
  -- Step 4: Each coordinate marginal `Q_i` gives `R(D_i) ≤ I(Q_i)`, average `D_i` ≤ `D`
  let Qi : Fin n → PMF (X × Y) := fun i ↦ Q.map fun z ↦ (z.1 i, z.2 i)
  have hQi_fst : ∀ i, (Qi i).map Prod.fst = p := by
    intro i
    have : (Qi i).map Prod.fst = (Q.map Prod.fst).map (fun x ↦ x i) := by
      rw [PMF.map_comp (fun z ↦ (z.1 i, z.2 i)) Q Prod.fst, PMF.map_comp Prod.fst Q (fun x ↦ x i)]
      rfl
    rw [this, hQfst, prodPMF_map_eval]
  have hRi : ∀ i : Fin n,
      finiteRateDistortion p d (distortionMean d (Qi i)) ≤
        ENNReal.ofReal (finiteMutualInformation (Qi i)) := by
    intro i
    obtain ⟨Wi, hWi⟩ := exists_channel_of_fst_eq p (Qi i) (hQi_fst i)
    exact iInf_le_of_le Wi (iInf_le_of_le (by rw [hWi]) (by rw [hWi]))
  have havg_dist : (∑ i : Fin n, distortionMean d (Qi i)) / (n : ℝ) =
      ∑ x : Fin n → X, (∏ i, (p (x i)).toReal) *
        ∑ m : Fin M, ((enc x) m).toReal *
          ∑ y : Fin n → Y, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / n) := by
    have hQi_dist : ∀ i : Fin n, distortionMean d (Qi i) =
        ∑ z : (Fin n → X) × (Fin n → Y), (Q z).toReal * (d (z.1 i) (z.2 i) : ℝ) := by
      intro i
      unfold distortionMean
      exact (sum_toReal_mul_comp Q (fun z ↦ (z.1 i, z.2 i)) (fun xy ↦ (d xy.1 xy.2 : ℝ))).symm
    simp_rw [hQi_dist]
    rw [Finset.sum_comm, Finset.sum_div]
    have hQ_pt : ∀ x : Fin n → X, ∀ y : Fin n → Y,
        (Q (x, y)).toReal = (∏ i, (p (x i)).toReal) *
          ∑ m : Fin M, ((enc x) m).toReal * ((dec m) y).toReal := by
      intro x y
      rw [hQxy, ENNReal.toReal_mul, prodPMF_apply, ENNReal.toReal_prod,
        ENNReal.toReal_sum fun m _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)]
      simp_rw [ENNReal.toReal_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [← Finset.mul_sum, mul_div_assoc, hQ_pt, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have h1 : finiteRateDistortion p d D ≤
      finiteRateDistortion p d ((∑ i : Fin n, distortionMean d (Qi i)) / (n : ℝ)) :=
    finiteRateDistortion_antitone p d (havg_dist.symm ▸ hdist_le)
  have h2 := finiteRateDistortion_avg_le p d n hn (fun i ↦ distortionMean d (Qi i))
  have h3 : ((n : ℝ≥0∞)⁻¹) * ∑ i : Fin n, finiteRateDistortion p d (distortionMean d (Qi i)) ≤
      ((n : ℝ≥0∞)⁻¹) * ∑ i : Fin n, ENNReal.ofReal (finiteMutualInformation (Qi i)) :=
    mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ hRi i) _
  have h4 : ((n : ℝ≥0∞)⁻¹) * ∑ i : Fin n, ENNReal.ofReal (finiteMutualInformation (Qi i)) =
      ENNReal.ofReal ((∑ i : Fin n, finiteMutualInformation (Qi i)) / (n : ℝ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ finiteMutualInformation_nonneg (Qi i),
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
  have h5 : (∑ i : Fin n, finiteMutualInformation (Qi i)) / (n : ℝ) ≤ Real.logb 2 M / (n : ℝ) :=
    div_le_div_of_nonneg_right (htensor.trans (hdpi.trans hcard)) (Nat.cast_nonneg n)
  exact (h1.trans h2).trans (h3.trans (by rw [h4]; exact ENNReal.ofReal_le_ofReal h5))

end InformationTheory
