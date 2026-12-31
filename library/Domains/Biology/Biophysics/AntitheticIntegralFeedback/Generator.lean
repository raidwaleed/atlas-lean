/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The generator on linear forms and their squared positive parts -/

@[expose] public noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Matrix Set Filter

variable {d K : ℕ}

lemma plus_sq (x y : ℝ) : max y 0 ^ 2 - max x 0 ^ 2 ≤
    2 * max x 0 * (y-x) + (y-x)^2 := by
  simp only [max_def]
  split_ifs <;> nlinarith [sq_nonneg (y-x)]

lemma gen_add {σ : Type} [DecidableEq σ] {q : σ → σ → ℝ} (h : Rates q)
    (f g : σ → ℝ) (x : σ) : gen q (fun y => f y + g y) x = gen q f x + gen q g x := by
  rw [gen, gen, gen, ← (h.sum x (fun y => f y - f x)).tsum_add (h.sum x (fun y => g y - g x))]
  exact tsum_congr fun _ => by ring

lemma gen_mul {σ : Type} [DecidableEq σ] (q : σ → σ → ℝ) (c : ℝ) (f : σ → ℝ) (x : σ) :
    gen q (fun y => c * f y) x = c * gen q f x := by
  rw [gen, gen, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

namespace Problem

variable (P : Problem d K)

lemma expand (p : State d) (g : State d → ℝ) :
    HasSum (fun y => P.q p y * g y)
      ((∑ j, P.net.prop j p.1 * g (P.openStep p j)) + P.μ * g (ref p) +
        P.θ * p.1 P.ℓ * g (sense p) + P.pairRate p * g (down p) + P.k * p.2.1 * g (raise p)) := by
  have term (x : State d) (a : ℝ) : HasSum (fun y => (if y = x then a else 0) * g y) (a * g x) := by
    refine (hasSum_ite_eq x (a * g x)).congr_fun fun y => ?_
    by_cases hy : y = x <;> simp [hy]
  have ho := hasSum_sum (s := Finset.univ) (fun j _ => term (P.openStep p j) (P.net.prop j p.1))
  refine ((((ho.add (term (ref p) P.μ)).add (term (sense p) (P.θ * p.1 P.ℓ))).add
    (term (down p) (P.pairRate p))).add (term (raise p) (P.k * p.2.1))).congr_fun fun y => ?_
  simp only [q, closedLoopRate, openStep, ref, sense, down, raise, up, pairRate, add_mul,
    Finset.sum_mul]
  rfl

private lemma gen_eq (g : State d → ℝ) (p : State d) :
    gen P.q g p = (∑ j, P.net.prop j p.1 * (g (P.openStep p j) - g p)) +
      P.μ * (g (ref p) - g p) + P.θ * p.1 P.ℓ * (g (sense p) - g p) +
      P.pairRate p * (g (down p) - g p) + P.k * p.2.1 * (g (raise p) - g p) := by
  refine ((P.expand p (fun y => g y - g p)).congr_fun (g := fun y =>
    edge P.q p y * (g y - g p)) fun y => ?_).tsum_eq
  by_cases hy : y = p <;> simp [edge, hy]

lemma exit_le (p : State d) : totalRate P.q p ≤ P.freq p + P.pairRate p := by
  have e := P.expand p (fun _ => 1)
  have he : totalRate P.q p ≤ ∑' y, P.q p y * 1 := by
    rw [← (P.rates.row p).tsum_eq]
    refine (P.rates.row p).summable.tsum_le_tsum (fun y => ?_) e.summable
    rw [mul_one, edge]
    split
    · exact P.q_nn _ _
    · exact le_rfl
  rw [e.tsum_eq] at he
  simp only [mul_one] at he
  unfold freq total
  linarith

private lemma down_eq (x : State d) (f : ℝ → ℝ) :
    P.pairRate x * (f (diff (down x)) - f (diff x)) = 0 := by
  by_cases ha : x.2.1 = 0
  · simp [pairRate, ha]
  by_cases hb : x.2.2 = 0
  · simp [pairRate, hb]
  have he : diff (down x) = diff x := by
    simp only [diff, Nat.cast_sub (show 1 ≤ x.2.1 by omega),
      Nat.cast_sub (show 1 ≤ x.2.2 by omega)]; ring
  rw [he, sub_self, mul_zero]

lemma gen_a (p : State d) : gen P.q (fun y => y.2.1) p = P.μ - P.pairRate p := by
  rw [P.gen_eq]
  simp only [sub_self, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
  by_cases h : p.2.1 = 0
  · simp [h, pairRate]
  rw [Nat.cast_sub (show 1 ≤ p.2.1 by omega), Nat.cast_one]; ring

private lemma delta_lin (v : Vec d) {x : CountVec d} {j : Fin K} (hj : 0 < P.net.prop j x) :
    linForm v (shift x (P.net.ζ j)) - linForm v x = v ⬝ᵥ P.zeta j := by
  have he : realVec (shift x (P.net.ζ j)) - realVec x = P.zeta j := by
    funext i
    have hs : (shift x (P.net.ζ j) i : ℤ) = (x i : ℤ) + P.net.ζ j i :=
      Int.toNat_of_nonneg (P.net.admissible _ _ hj _)
    have ht := congrArg (fun z : ℤ => (z : ℝ)) hs
    simp only [Int.cast_natCast, Int.cast_add] at ht
    simp only [realVec, Pi.sub_apply, zeta, ht, add_sub_cancel_left]
  rw [linForm, linForm, ← dotProduct_sub, he]

private lemma linear (v : Vec d) {x : CountVec d} (hx : x ∈ P.S) :
    (∑ j, P.net.prop j x * (linForm v (shift x (P.net.ζ j)) - linForm v x)) =
      v ⬝ᵥ (P.A *ᵥ realVec x) + v ⬝ᵥ P.b := by
  let ratesAt := fun j => P.net.prop j x
  have he : ratesAt = P.W *ᵥ realVec x + P.w := funext fun j => P.lin j x hx
  calc
    _ = ∑ j, (v ᵥ* P.net.stoichMatrix) j * ratesAt j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [ratesAt]
      rcases (P.net.prop_nonneg j x).eq_or_lt with h | h
      · rw [← h, zero_mul, mul_zero]
      rw [P.delta_lin v h, mul_comm]; rfl
    _ = v ⬝ᵥ (P.net.stoichMatrix *ᵥ ratesAt) := (dotProduct_mulVec _ _ _).symm
    _ = _ := by rw [he, mulVec_add, mulVec_mulVec, dotProduct_add]

lemma gen_obs (v : Vec d) (t : ℝ) (p : State d) (hp : p ∈ P.space) :
    gen P.q (obs v t) p = v ⬝ᵥ (P.A *ᵥ realVec p.1) + v ⬝ᵥ P.b +
      t * (P.μ - P.θ * p.1 P.ℓ) + P.k * p.2.1 * v 0 := by
  have hd := P.down_eq p (fun a => linForm v p.1 + t * a)
  change P.pairRate p * (obs v t (down p) - obs v t p) = 0 at hd
  have ho (j) : obs v t (P.openStep p j) - obs v t p =
      linForm v (shift p.1 (P.net.ζ j)) - linForm v p.1 := by
    simp only [obs, diff, add_sub_add_right_eq_sub]
  have hr : obs v t (ref p) - obs v t p = t := by simp [obs, diff]; ring
  have hm : obs v t (sense p) - obs v t p = -t := by simp [obs, diff]; ring
  have ha : obs v t (raise p) - obs v t p = v 0 := by
    simp only [obs, diff, add_sub_add_right_eq_sub, increment]
  rw [P.gen_eq, hd, hr, hm, ha]
  simp_rw [ho, P.linear v hp.1]; ring

private lemma inv_mul : P.A⁻¹ * P.A = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero]
  intro h
  have he : (P.A.map (fun x : ℝ => (x : ℂ))).det = 0 := by
    change (Complex.ofRealHom.mapMatrix P.A).det = 0
    rw [← RingHom.map_det, h, map_zero]
  obtain ⟨x, hx, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have := P.hur 0 x hx (by rw [zero_smul]; exact hm)
  simp at this

lemma inv_linear (i : Fin (d + 1)) (x : CountVec d) :
    P.A⁻¹ i ⬝ᵥ (P.A *ᵥ realVec x) = x i := by
  change (P.A⁻¹ *ᵥ (P.A *ᵥ realVec x)) i = _
  rw [mulVec_mulVec, P.inv_mul, one_mulVec]; rfl

lemma jump_bound (v : Vec d) (t : ℝ) : ∃ B : ℝ, 0 < B ∧
    ∀ p y, 0 < edge P.q p y → |obs v t y - obs v t p| ≤ B := by
  obtain ⟨C, hc, hj⟩ := exists_bound (fun j => v ⬝ᵥ P.zeta j)
  refine ⟨C + |t| + |v 0|, by positivity, fun p y hy => ?_⟩
  rcases P.cases_edge hy with ⟨j, h, rfl⟩ | rfl | rfl | ⟨rfl,ha,hb⟩ | rfl
  · simp only [obs, diff, add_sub_add_right_eq_sub, P.delta_lin v h]
    linarith [hj j, abs_nonneg t, abs_nonneg (v 0)]
  · have he : obs v t (ref p) - obs v t p = t := by simp [obs, diff]; ring
    rw [he]; linarith [abs_nonneg (v 0)]
  · have he : obs v t (sense p) - obs v t p = -t := by simp [obs, diff]; ring
    rw [he, abs_neg]; linarith [abs_nonneg (v 0)]
  · have he : diff (down p) = diff p := by
      simp only [diff, Nat.cast_sub (show 1 ≤ p.2.1 by omega),
        Nat.cast_sub (show 1 ≤ p.2.2 by omega)]; ring
    rw [obs, obs, he]
    simp only [sub_self, abs_zero]; positivity
  · simp only [obs, diff, add_sub_add_right_eq_sub, increment]
    linarith [abs_nonneg t]

end Problem
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
