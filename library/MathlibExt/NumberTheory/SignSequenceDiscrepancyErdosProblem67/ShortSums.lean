/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Correlations on average over the shifts, uniformly in the function

`averaged_shifts_uniform`: for `η > 0` and every large `H` there are `Q` and `B` such that, for all
large `X`, every `1`-bounded multiplicative function `f` with `FarFromTwists f Q B 1 X` satisfies
`∑_{h < H} |∑_{n < X} f(n) f̄(n + h)| ≤ η H X`.

`AIMAnalyticNumberTheoryProblem41Question1.lean` proves this for one function at a time, from short
exponential sums that are small in mean square at all frequencies at once. The steps that depend on
the function are restated here, with all bounds chosen before it.

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset Filter Topology
open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted

/- `P f X` holds at every large scale `X`, for every `1`-bounded multiplicative `f` that is far from
all twists of modulus at most `Q` and height at most `X`; the bounds do not depend on `f`. -/
def UniformGood (P : ArithmeticFunction ℂ → ℕ → Prop) : Prop :=
  ∃ (Q : ℕ) (B : ℝ), ∀ᶠ X : ℕ in atTop, ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
    (∀ n, ‖f n‖ ≤ 1) → FarFromTwists f Q B 1 X → P f X

/- Finitely many uniform properties hold at once. -/
lemma uniformGood_finset {A : Type} (s : Finset A) (P : A → ArithmeticFunction ℂ → ℕ → Prop)
    (h : ∀ i ∈ s, UniformGood (P i)) : UniformGood (fun f X => ∀ i ∈ s, P i f X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, Eventually.of_forall fun _ _ _ _ _ i hi => (notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨Q, B, hs⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨Q', B', hi⟩ := h _ (mem_insert_self _ _)
    refine ⟨max Q Q', max B B', ?_⟩
    filter_upwards [hs, hi] with X hx hx' f hm hb hgood j hj
    rcases mem_insert.mp hj with rfl | hjs
    · exact hx' f hm hb (hgood.mono (le_max_right _ _) (le_max_right _ _) le_rfl)
    · exact hx f hm hb (hgood.mono (le_max_left _ _) (le_max_left _ _) le_rfl) j hjs

-- A uniform property may be weakened at large scales.
private lemma UniformGood.mono {P P' : ArithmeticFunction ℂ → ℕ → Prop} (h : UniformGood P)
    (hP : ∀ᶠ X : ℕ in atTop, ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → P f X → P' f X) : UniformGood P' := by
  obtain ⟨Q, B, h⟩ := h
  refine ⟨Q, B, ?_⟩
  filter_upwards [h, hP] with X hX hX' f hm hb hgood
  exact hX' f hm hb (hX f hm hb hgood)

-- A large energy at low discrete frequencies is carried by one frequency.
private lemma spectral_concentration_uniform (A : ℕ) (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℕ) (δ : ℝ), 0 < P ∧ 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ,
      g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) → (η * X) ^ 2 < bandMass g X A (4 * (X / P)) →
      ∃ t : ℝ, |t| ≤ X / 2 ∧ δ * X ≤ ‖dirichletValue (Ioc (X / A) X) g t‖ := by
  let ε := η ^ 2 / 8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r, C, hr, hC, hrb⟩ := sparse_boxes A hA hε
  obtain ⟨P, hP, hp⟩ := sparse_chain A r hA hr hε
  let δ := ε / C
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨P, δ, by omega, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hrb, hp] with X hX hR hchain g hm hb hlarge
  let D := 4 * (X / P)
  have hD : 2 * D ≤ X := by
    have he := (Nat.mul_le_mul_left (X / P) hP).trans (Nat.div_mul_le_self X P)
    unfold D
    omega
  obtain ⟨J, E, c, h₀, hcard, hsum, hstep⟩ := hchain g hb hm.map_one
  obtain ⟨hsub, hbound⟩ := chain_bound hm hb hA hX h₀ hstep
  obtain ⟨s, W, R, hs, hu⟩ := hR D (by omega) (E J) hsub hcard
  by_contra! hn
  have hsmall (k : ℤ) (hk : k ∈ E J) : ‖sampled g X A k‖ ≤ δ * X := by
    refine (hn (k / (A : ℝ)) ?_).le
    have hk' : |k| ≤ (D : ℤ) := abs_le.mpr (mem_Icc.mp (hsub hk))
    rw [abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast hA.le : (1 : ℝ) ≤ A)).trans ?_
    have h : |(k : ℝ)| ≤ D := by exact_mod_cast hk'
    exact h.trans (by rw [le_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast hD)
  have ht := terminal_bound hm hb hA hX R hδ hs (E J) hsub (hu g hb) hsmall
  have heq : δ * C = ε := div_mul_cancel₀ _ hC.ne'
  rw [mul_assoc 2 δ C, heq] at ht
  unfold ε at ht hsum
  linarith only [ht, hbound, hlarge, mul_le_mul_of_nonneg_right hsum (sq_nonneg (X : ℝ)),
    sq_nonneg (η * X)]

-- Far from all archimedean twists, the energy at low discrete frequencies is small.
private lemma low_band_uniform (A : ℕ) (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ (P : ℕ) (B : ℝ), 0 < P ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ,
      g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
      (∀ t : ℝ, |t| ≤ X → ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) ∧
        B < ∑ p ∈ s, phaseCost g t p) → bandMass g X A (4 * (X / P)) ≤ (η * X) ^ 2 := by
  obtain ⟨P, δ, hP, hδ, he⟩ := spectral_concentration_uniform A hA hη
  obtain ⟨B, hi⟩ := inverse_mean (half_pos hδ)
  refine ⟨P, B, hP, ?_⟩
  filter_upwards [he, hi, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * B))] with X hX hI hlarge g hm hb hfar
  by_contra! h
  obtain ⟨t, ht, hc⟩ := hX g hm hb h
  obtain ⟨Y, hY, hsum⟩ := large_endpoint (archTwist g t) (X / A) X (Nat.div_le_self _ _) hc
  obtain ⟨u, hu, hus⟩ := hI _ (archTwist_mult g hm t) (archTwist_bound g hb t) Y hY hsum
  have htu : |t + u| ≤ (X : ℝ) := by
    change 2 * B ≤ (X : ℝ) at hlarge
    linarith only [abs_add_le t u, ht, hu, hlarge]
  obtain ⟨s, hs, hb'⟩ := hfar (t + u) htu
  exact hb'.not_ge (by simpa only [cost_twist_shift] using hus s hs)

-- Mean absolute sums over short windows of one fixed length.
private lemma short_mean_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (B : ℝ), 0 < M ∧ ∀ᶠ X : ℕ in atTop, ∀ g : ArithmeticFunction ℂ,
      g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
      (∀ t : ℝ, |t| ≤ X → ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ X) ∧
        B < ∑ p ∈ s, phaseCost g t p) → blockMass g X M 1 ≤ δ * M * X := by
  obtain ⟨A, hA⟩ := exists_nat_gt (max 1 (4 / δ))
  obtain ⟨hA, hcut⟩ := max_lt_iff.mp hA
  have hA' : 1 < A := by exact_mod_cast hA
  have hA₀ := Nat.zero_lt_of_lt hA'
  rw [div_lt_iff₀ hδ, mul_comm (A : ℝ)] at hcut
  let η := δ / 512
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨P, B, hP, he⟩ := low_band_uniform A hA' hη
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (A : ℝ) * P / η)
  have hm₀ : 0 < M := by exact_mod_cast (lt_trans (by positivity) hM : (0 : ℝ) < M)
  rw [div_lt_iff₀ hη] at hM
  refine ⟨M, B, hm₀, ?_⟩
  filter_upwards [he, eventually_ge_atTop P,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4 * M / δ))]
    with X hX hpX hx g hm hb hfit
  have hk : 0 < X / P := Nat.div_pos hpX hP
  have hsize : 8 * (A : ℝ) * X ≤ η * M * (4 * ((X / P : ℕ) : ℝ)) := by
    have hx' : (X : ℝ) ≤ 2 * P * ((X / P : ℕ) : ℝ) := by
      have hr := Nat.mod_lt X hP
      have hdiv := Nat.mod_add_div X P
      have hmul := Nat.le_mul_of_pos_right P hk
      exact_mod_cast (by rw [mul_assoc]; omega : X ≤ 2 * P * (X / P))
    linarith only [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (X / P)),
      mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg A)]
  obtain ⟨a, ha, hd⟩ := dual_window g hb (norm_one (α := ℂ)) X M
  simp only [one_pow, mul_one] at hd
  have hu := band_cancellation hb hA₀ hk hδ hcut.le hsize (hX g hm hb hfit) a ha
  have h₁ := (div_le_iff₀ hδ).mp (show 4 * M / δ ≤ (X : ℝ) from hx)
  linarith only [hd, hu, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg M)]

-- Cancellation of `G f` against slowly varying weights, with an arbitrary endpoint, uniformly
-- over the functions `f` far from twists.
private def UniformCancels (G : ArithmeticFunction ℂ → ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, UniformGood (fun f X =>
    ∀ Y ≤ X, ∀ a : ℕ → ℂ, SmoothWindow L a → ‖∑ n ∈ Icc 1 Y, G f n * a n‖ ≤ δ * L * X)

private lemma UniformCancels.mul_bounded {G : ArithmeticFunction ℂ → ℕ → ℂ}
    (h : UniformCancels G) (c : ArithmeticFunction ℂ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ f : ArithmeticFunction ℂ, (∀ n, ‖f n‖ ≤ 1) → ‖c f‖ ≤ C) :
    UniformCancels (fun f n => c f * G f n) := by
  intro δ hδ
  have hC' : 0 < C + 1 := by positivity
  filter_upwards [h _ (div_pos hδ hC')] with L hL
  refine hL.mono (Eventually.of_forall fun X f _ hb hX Y hY a ha => ?_)
  simp only [mul_assoc (c f), ← mul_sum, norm_mul]
  refine (mul_le_mul (hc f hb) (hX Y hY a ha) (norm_nonneg _) hC).trans ?_
  have he : C * (δ / (C + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hC']
    linarith
  rw [← mul_assoc, ← mul_assoc]
  gcongr

private lemma uniformCancels_sum {A : Type} (s : Finset A) (G : A → ArithmeticFunction ℂ → ℕ → ℂ)
    (h : ∀ i ∈ s, UniformCancels (G i)) : UniformCancels (fun f n => ∑ i ∈ s, G i f n) := by
  intro δ hδ
  let η := δ / (s.card + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have he := (eventually_all_finite s.finite_toSet).mpr fun i hi => h i hi η hη
  filter_upwards [he] with L hL
  refine (uniformGood_finset s (fun i f X => ∀ Y ≤ X, ∀ a : ℕ → ℂ, SmoothWindow L a →
    ‖∑ n ∈ Icc 1 Y, G i f n * a n‖ ≤ η * L * X) hL).mono
    (Eventually.of_forall fun X f _ _ hX Y hY a ha => ?_)
  simp only [sum_mul]
  rw [sum_comm]
  refine (norm_sum_le_of_le _ fun i hi => hX i hi Y hY a ha).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  have hc : (s.card : ℝ) * η ≤ δ := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  gcongr

private lemma UniformCancels.dilated {G : ArithmeticFunction ℂ → ℕ → ℂ} (h : UniformCancels G)
    {d : ℕ} (hd : 0 < d) : UniformCancels (fun f n => if d ∣ n then G f (n / d) else 0) := by
  intro δ hδ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  filter_upwards [h _ (div_pos hδ hd')] with L hL
  refine hL.mono (Eventually.of_forall fun X f _ _ hX Y hY a ha => ?_)
  let b (m : ℕ) := a (d * m) / (d : ℂ)
  have hb : SmoothWindow L b := by
    constructor
    · intro n
      unfold b
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans (ha.1 _)
    · intro n
      unfold b
      rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hd', Nat.mul_succ]
      exact smooth_step ha _ _
  have he : (∑ n ∈ Icc 1 Y, (if d ∣ n then G f (n / d) else 0) * a n) =
      (d : ℂ) * ∑ m ∈ Icc 1 (Y / d), G f m * b m := by
    simp only [ite_mul, zero_mul]
    rw [sum_over_dvd (fun n => G f (n / d) * a n) hd, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold b
    rw [Nat.mul_div_cancel_left _ hd]
    field_simp
  rw [he, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (hX _ ((Nat.div_le_self Y d).trans hY) b hb) hd'.le).trans ?_
  exact le_of_eq (by field_simp)

private lemma uniformCancels_of_approx {G : ArithmeticFunction ℂ → ℕ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ G' : ArithmeticFunction ℂ → ℕ → ℂ, UniformCancels G' ∧
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ Y : ℕ, (∑ n ∈ Icc 1 Y, ‖G f n - G' f n‖) ≤ δ * Y) : UniformCancels G := by
  intro δ hδ
  obtain ⟨G', hc, he⟩ := h _ (half_pos hδ)
  filter_upwards [hc _ (half_pos hδ)] with L hL
  refine hL.mono (Eventually.of_forall fun X f hm hb hX Y hY a ha => ?_)
  have hbound : ‖(∑ n ∈ Icc 1 Y, G f n * a n) - ∑ n ∈ Icc 1 Y, G' f n * a n‖ ≤
      δ / 2 * X * L := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((he f hm hb Y).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY) (half_pos hδ).le)) (Nat.cast_nonneg _))
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (ha.1 _) (norm_nonneg _)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hbound (hX Y hY a ha)).trans
    (le_of_eq (by ring)))

-- The short means of a twisted function give cancellation against slowly varying weights.
private lemma twist_cancels_uniform {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    UniformCancels (fun f => twistFn f χ) := by
  intro δ hδ
  obtain ⟨M, B, hM, he⟩ := short_mean_uniform (half_pos hδ)
  have hlarge : ∀ᶠ n : ℕ in atTop, 8 * (M : ℝ) ≤ δ * n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (8 * M / δ))] with n hn
    rw [mul_comm δ, ← div_le_iff₀ hδ]
    exact hn
  filter_upwards [hlarge, eventually_gt_atTop 0] with L hL hl
  refine ⟨q, B, ?_⟩
  filter_upwards [hlarge, he] with X hX hmean f hm hb hfar Y hY a ha
  have hblock : blockMass (twistFn f χ) X M 1 ≤ δ / 2 * M * X := by
    apply hmean _ (twistFn_mult hm χ) (twistFn_bound hb χ)
    intro t ht
    exact hfar q (mem_Icc.mpr ⟨hq, le_rfl⟩) χ t (by rwa [one_mul])
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hM : 0 < (M : ℝ))
  refine (smooth_by_blocks (twistFn f χ) (twistFn_bound hb χ) hl hY ha).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hblock (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (M : ℝ) * X),
    mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ (M : ℝ) * L)]

private lemma lifted_cancels_uniform {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : z ^ q = 1) :
    UniformCancels (fun f n => f n * liftedPhase q z n) := by
  let : NeZero q := ⟨hq.ne'⟩
  have he : (starRingEnd ℂ z) ^ q = 1 := by rw [← map_pow, hz, map_one]
  obtain ⟨c, hc⟩ := periodic_expansion he
  have heq (n : ℕ) : liftedPhase q z n =
      starRingEnd ℂ (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) := by
    rw [← hc]
    unfold liftedPhase
    split <;> simp
  let G (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℂ) (n : ℕ) :=
    starRingEnd ℂ (c χ) * twistFn f χ n
  have hfun : (fun (f : ArithmeticFunction ℂ) (n : ℕ) => f n * liftedPhase q z n) =
      fun f n => ∑ χ, G χ f n := by
    funext f n
    rw [heq, map_sum, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [map_mul]
    unfold G
    rw [twistFn_apply, mul_left_comm]
  rw [hfun]
  exact uniformCancels_sum _ G fun χ _ => (twist_cancels_uniform hq χ).mul_bounded
    (fun _ => starRingEnd ℂ (c χ)) (norm_nonneg (starRingEnd ℂ (c χ))) fun _ _ => le_rfl

private lemma periodic_cancels_uniform {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : z ^ q = 1) : UniformCancels (fun f n => f n * z ^ n) := by
  refine uniformCancels_of_approx fun ε hε => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q.primeFactors.card : ℝ) / ε)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨fun f => truncatedPhase f z q k, ?_,
    fun f hm hb Y => (approximation_error hm hb hq hz k Y).trans ?_⟩
  · unfold truncatedPhase
    refine uniformCancels_sum (q ^ k).divisors _ ?_
    intro d hd
    have hd₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (pow_pos hq k)
    have hpow : (z ^ d) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp, one_pow]
    exact ((lifted_cancels_uniform hq hpow).mul_bounded (fun f => f d) zero_le_one
      fun f hb => hb d).dilated hd₀
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le (Nat.cast_nonneg Y)]

-- At a root of unity: expansion of the phase into characters.
private lemma periodic_window_uniform {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : z ^ q = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ UniformGood (fun f X => blockMass f X L z ≤ δ * L * X) := by
  obtain ⟨L, hL, h⟩ := ((eventually_gt_atTop 0).and
    (periodic_cancels_uniform hq hz hp _ (half_pos hδ))).exists
  obtain ⟨K, hk⟩ := exists_nat_gt (4 * (L : ℝ) / δ)
  refine ⟨L, hL, h.mono ?_⟩
  filter_upwards [eventually_ge_atTop K] with X hK f _ hb hX
  obtain ⟨a, ha, hbound⟩ := dual_window f hb hz X L
  have he := (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast hK : (K : ℝ) ≤ X))
  linarith only [hbound, hX X le_rfl a ha,
    mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg L)]

-- At any other frequency: orthogonality of the prime dilations of the phase (Kátai's criterion).
private lemma slow_katai_uniform (z : ℂ) (hz : ‖z‖ = 1)
    (hinj : Function.Injective (fun m : ℕ => z ^ m)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ X : ℕ in atTop, ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ a : ℕ → ℂ, SmoothWindow L a →
        ‖∑ m ∈ Icc 1 X, f m * z ^ m * a m‖ ≤ δ * L * X := by
  obtain ⟨s, D, hA, hD, hs, hs', hsum, hδD⟩ := large_prime_weight hδ
  obtain ⟨L, hL⟩ := exists_nat_gt (totalCost z s)
  have hpos : 0 < L := by
    have hn : 0 ≤ totalCost z s :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => crossCost_nonneg _ _ _
    exact_mod_cast hn.trans_lt hL
  refine ⟨L, hpos, ?_⟩
  filter_upwards [eventually_ge_atTop s.card, eventually_ge_atTop L] with X hX hXL f hm hb a ha
  let g (m : ℕ) := f m * z ^ m * a m
  have hg (m : ℕ) : ‖g m‖ ≤ L := by
    simp only [g, norm_mul, norm_pow, hz, one_pow, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (ha.1 m)
  let U := ∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), g (p * m)
  let V := ∑ p ∈ s, ∑ m ∈ Icc 1 (X / p), f m * (amplitude f a p m * (z ^ (p : ℕ)) ^ m)
  have hw : ‖(harmonicMass s : ℂ) * (∑ m ∈ Icc 1 X, g m) - U‖ ≤ D * X * L :=
    weighted_omega_error s hX hD hs g hg
  have he : ‖U - V‖ ≤ D * X * L := by
    unfold U V g
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun p _ => dilate_exception hm hb ha hz X p).trans ?_
    rw [← sum_mul, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hv : ‖V‖ ≤ D * X * L := dilate_cauchy hb ha hXL hz hinj s hL.le hD hs'
  have hu := (norm_le_norm_sub_add U V).trans (add_le_add he hv)
  have ht := (norm_le_norm_sub_add _ U).trans (add_le_add hw hu)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le] at ht
  apply le_of_mul_le_mul_left _ hA
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hδD (by positivity : 0 ≤ (X : ℝ) * L)]

-- At each frequency some window length works, for all functions at once.
private lemma some_window_uniform (z : ℂ) (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ UniformGood (fun f X => blockMass f X L z ≤ δ * L * X) := by
  by_cases hp : ∃ m : ℕ, 0 < m ∧ z ^ m = 1
  · obtain ⟨q, hq, hper⟩ := hp
    exact periodic_window_uniform hq hz hper hδ
  have hneq (i j : ℕ) (hij : i < j) : z ^ i ≠ z ^ j := by
    intro he
    refine hp ⟨j - i, by omega, ?_⟩
    have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    apply mul_left_cancel₀ (pow_ne_zero i hn)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
  have hinj : Function.Injective (fun m : ℕ => z ^ m) := by
    intro i j h
    rcases lt_trichotomy i j with hl | he | hg
    · exact (hneq i j hl h).elim
    · exact he
    · exact (hneq j i hg h.symm).elim
  obtain ⟨L, hL, h⟩ := slow_katai_uniform z hz hinj (half_pos hδ)
  obtain ⟨K, hk⟩ := exists_nat_gt (4 * (L : ℝ) / δ)
  refine ⟨L, hL, 0, 0, ?_⟩
  filter_upwards [h, eventually_ge_atTop K] with X hX hK f hm hb _
  obtain ⟨a, ha, hbound⟩ := dual_window f hb hz X L
  have he := (div_lt_iff₀ hδ).mp (hk.trans_le (by exact_mod_cast hK : (K : ℝ) ≤ X))
  linarith only [hbound, hX f hm hb a ha, mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg L)]

-- Short exponential sums are small in mean square, at all frequencies at once and uniformly over
-- the functions far from twists.
private lemma short_interval_phases_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, UniformGood (fun f X => ∀ z : ℂ, ‖z‖ = 1 →
      (∑ n ∈ range X, ‖shortSum f M n z‖ ^ 2) ≤ ε ^ 2 * M ^ 2 * X) := by
  classical
  let δ := ε ^ 2 / 4
  have hδ : 0 < δ := by unfold δ; positivity
  let S := Metric.sphere (0 : ℂ) 1
  have hz (z : S) : ‖(z : ℂ)‖ = 1 := by simp [S]
  choose L hL hwin using fun z : S => some_window_uniform z (hz z) hδ
  let U (z : S) := Metric.ball (z : ℂ) (δ / L z)
  have hc : S ⊆ ⋃ z : S, U z := by
    intro z h
    have := hL ⟨z, h⟩
    exact Set.mem_iUnion.mpr ⟨⟨z, h⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hc
  have hall := uniformGood_finset s
    (fun z f X => blockMass f X (L z) z ≤ δ * L z * X) (fun z _ => hwin z)
  have hl (l : ℕ) : ∀ᶠ m : ℕ in atTop, (l : ℝ) ≤ δ * m := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((l : ℝ) / δ)
    filter_upwards [eventually_ge_atTop k] with m hm'
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact hk.le.trans (by exact_mod_cast hm')
  filter_upwards [hl (s.sup L)] with M hM
  refine hall.mono ?_
  filter_upwards [hl M] with X hMX f _ hb hX z hnorm
  have hmem : z ∈ S := by simpa [S] using hnorm
  obtain ⟨w, hw, he⟩ := Set.mem_iUnion₂.mp (hs hmem)
  have h₁ := blockMass_near hb hnorm (hz w) (hL w) (Metric.mem_ball.mp he) X
  have h₂ := hX w hw
  rw [show ε ^ 2 = 4 * δ from by unfold δ; ring]
  refine blockMass_square hb hnorm (hL w) hδ (by linarith only [h₁, h₂]) ?_ hMX
  exact (Nat.cast_le.mpr (le_sup (f := L) hw)).trans hM

/- Correlations are small on average over the shifts, uniformly over the functions far from
twists. -/
theorem averaged_shifts_uniform {η : ℝ} (hη : 0 < η) :
    ∀ᶠ H : ℕ in atTop, UniformGood (fun f X =>
      ∑ h ∈ range H, ‖∑ n ∈ range X, f n * starRingEnd ℂ (f (n + h))‖ ≤ η * H * X) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (short_interval_phases_uniform
    (show 0 < η / 4 by positivity))
  filter_upwards [eventually_ge_atTop L, eventually_gt_atTop 0] with H hH hp
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * H / η)
  refine (hL (2 * H) (by omega)).mono ?_
  filter_upwards [eventually_ge_atTop N] with X hNX f _ hb hX
  refine average_from_linear f hb H X hp hη ?_ hX
  rw [mul_comm η, ← div_le_iff₀ hη]
  exact hN.le.trans (by exact_mod_cast hNX)

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
