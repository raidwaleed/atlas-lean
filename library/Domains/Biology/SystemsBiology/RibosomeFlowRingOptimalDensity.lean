/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.RibosomeFlowRing
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Optimal total density of the ribosome flow model on a ring

Throughout: the ring has `n ≥ 2` sites with rates `λᵢ > 0`, and the indices are taken modulo `n`.
The occupancies `xᵢ ∈ [0, 1]` follow `xᵢ' = fᵢ₋₁ - fᵢ` with the fluxes `fᵢ = λᵢ xᵢ (1 - xᵢ₊₁)`
(`flux`, `vectorField`).

## Main result

* `optimal_total_density`: for every `s ∈ [0, n]` there is exactly one equilibrium `e(s)` in the
  unit cube with the total occupancy `s`. Its fluxes have a common value `R(s)`, and every solution
  in the cube with the total occupancy `s` converges to `e(s)`. For almost every `s` the function
  `R` has a derivative with the sign of `∏ᵢ (1 - eᵢ(s)) - ∏ᵢ eᵢ(s)`. There is exactly one maximizer
  `s*` of `R` on `[0, n]`. It lies in `(0, n)`, the two products agree there, and
  `R(s*)ⁿ = ∏ᵢ λᵢ (∏ᵢ eᵢ(s*))²`.

## Proof

* Equilibria: for small `δ > 0` the map `x ↦ x + δ x'` sends the points of the cube with the total
  occupancy `s` to such points, and Brouwer's theorem gives a fixed point (`exists_equilibrium`).
  Any two equilibria in the cube are comparable site by site, and strictly if they differ
  (`le_or_le`, `lt_of_le_of_ne'`). So `e(s)` is unique, each `eᵢ` is strictly increasing, and
  `eᵢ(t) - eᵢ(s) ≤ t - s` for `s ≤ t`.
* Slope: at a point of differentiability in `(0, n)` the derivatives `dᵢ` of the `eᵢ` are
  nonnegative and add up to `1`, and `R' = λᵢ (dᵢ (1 - eᵢ₊₁) - eᵢ dᵢ₊₁)` for every `i`. If
  `R' > 0`, the product over `i` of the inequalities `dᵢ (1 - eᵢ₊₁) > eᵢ dᵢ₊₁` gives
  `∏ᵢ (1 - eᵢ) > ∏ᵢ eᵢ`; the cases `R' = 0` and `R' < 0` are similar (`ae_slope`).
* Maximizer: the same products for the differences of `e` at two totals show that `R` increases up
  to the only total with equal products and decreases after it (`prod_le_of_top_le`, `exists_max`).
* Convergence: let `x` be a solution in the cube with the total `s > 0`. After some time all its
  sites are occupied, so it is above some `e(σ)` with `0 < σ ≤ s`, and it stays above it
  (`eventually_pos`, `comparison`). The differences `xᵢ - eᵢ(σ)` add up to `s - σ`, and after unit
  time each of them is at least `κ (s - σ)`, with a constant `κ > 0` for all larger `σ` (`push`).
  So `x` is then above `e(σ + κ (s - σ))`. The iteration gives equilibria below `x` with totals
  that tend to `s`.

## References

* Y. Zarai, M. Margaliot and T. Tuller, *On the ribosomal density that maximizes protein
  translation rate*, PLoS ONE 11 (2016), e0166481, Section 2.1, Propositions 1 and 5 (not read;
  unverified). The proof is derived here.
-/

@[expose] public section

namespace Biology.RibosomeFlowRing

open Filter MeasureTheory Set Topology

section Ring

variable {n : ℕ} [NeZero n] {rates x y : Fin n → ℝ}

/-! ### Equilibria -/

/-- On the ring of `n ≥ 1` sites, a property that passes from each site to the next one holds at all
sites if it holds at one. -/
private theorem forall_of_succ {p : Fin n → Prop} (h : ∀ i, p i → p (i + 1)) {i : Fin n}
    (hi : p i) (j : Fin n) : p j := by
  have h1 : ∀ k : ℕ, p (Fin.ofNat n (i.val + k)) := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have h2 : Fin.ofNat n (i.val + (k + 1)) = Fin.ofNat n (i.val + k) + 1 := by
        refine Fin.ext ?_
        simp [Fin.val_add, ← add_assoc]
      rw [h2]
      exact h _ ih
  have h3 := h1 (j.val + n - i.val)
  have h4 : Fin.ofNat n (i.val + (j.val + n - i.val)) = j := by
    refine Fin.ext ?_
    have h5 : i.val + (j.val + n - i.val) = j.val + n := by omega
    simp [h5, Nat.mod_eq_of_lt j.isLt]
  rwa [h4] at h3

/-- At an equilibrium of the flow on the ring all fluxes are equal. -/
private theorem flux_eq (h : vectorField rates x = 0) (i j : Fin n) :
    flux rates x i = flux rates x j := by
  refine forall_of_succ (p := fun i => flux rates x i = flux rates x j) (fun i hi => ?_) rfl i
  have h1 := congrFun h (i + 1)
  rw [vectorField, add_sub_cancel_right, Pi.zero_apply] at h1
  linarith

private theorem vectorField_eq_zero {R : ℝ} (h : ∀ i, flux rates x i = R) :
    vectorField rates x = 0 := by
  funext i
  simp [vectorField, h]

/-- For positive rates, if all fluxes on the ring are `0`, then all occupancies are `0` or all are
`1`. -/
private theorem eq_zero_or_one (hr : ∀ i, 0 < rates i) (h : ∀ i, flux rates x i = 0) :
    x = 0 ∨ x = 1 := by
  have h0 : ∀ i, x i = 0 ∨ x (i + 1) = 1 := fun i => by
    rcases mul_eq_zero.1 (h i) with h1 | h1
    · exact .inl ((mul_eq_zero.1 h1).resolve_left (hr i).ne')
    · exact .inr (by linarith)
  by_cases hx : ∃ i, x i ≠ 0
  · obtain ⟨i, hi⟩ := hx
    have h1 : ∀ j, x j ≠ 0 := forall_of_succ (fun j hj hj' => by
      have h2 := (h0 j).resolve_left hj
      rw [hj'] at h2
      exact zero_ne_one h2) hi
    refine .inr (funext fun j => ?_)
    have h2 := (h0 (j - 1)).resolve_left (h1 _)
    rwa [sub_add_cancel] at h2
  · push Not at hx
    exact .inl (funext hx)

private theorem pos_of_flux_pos (hx : x ∈ Icc 0 1) {i : Fin n}
    (h : 0 < flux rates x i) : 0 < x i := by
  have h1 : 0 ≤ x i := hx.1 i
  refine lt_of_le_of_ne h1 fun h0 => ?_
  rw [flux, ← h0] at h
  simp at h

/-- For positive rates, two equilibria in the unit cube are comparable: one is at most the other at
every site. -/
private theorem le_or_le (hr : ∀ i, 0 < rates i) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (h1 : vectorField rates x = 0) (h2 : vectorField rates y = 0) : x ≤ y ∨ y ≤ x := by
  wlog hR : flux rates y 0 ≤ flux rates x 0 generalizing x y
  · exact (this hy hx h2 h1 (le_of_not_ge hR)).symm
  have hR' : ∀ i, flux rates y i ≤ flux rates x i := fun i => by
    rw [flux_eq h1 i 0, flux_eq h2 i 0]
    exact hR
  have hy0 : 0 ≤ flux rates y 0 := mul_nonneg (mul_nonneg (hr 0).le (hy.1 0))
    (sub_nonneg.2 (hy.2 _))
  rcases (hy0.trans hR).eq_or_lt with h0 | h0
  · rcases eq_zero_or_one hr fun i => (flux_eq h1 i 0).trans h0.symm with rfl | rfl
    · exact .inl hy.1
    · exact .inr hy.2
  · by_cases h : ∃ i, x i ≤ y i
    · obtain ⟨i, hi⟩ := h
      refine .inl fun j => forall_of_succ (p := fun j => x j ≤ y j) (fun j hj => ?_) hi j
      by_contra hcon
      rw [not_le] at hcon
      have hxj : 0 < x j := pos_of_flux_pos hx (by rwa [flux_eq h1 j 0])
      have h3 := hR' j
      simp only [flux, mul_assoc] at h3
      have h4 := le_of_mul_le_mul_left h3 (hr j)
      have h5 : x (j + 1) ≤ 1 := hx.2 _
      nlinarith [mul_nonneg (sub_nonneg.2 hj) (sub_nonneg.2 h5)]
    · push Not at h
      exact .inr fun j => (h j).le

/-- For positive rates, if `x ≤ y` are different equilibria in the unit cube, then `x i < y i` at
every site. -/
private theorem lt_of_le_of_ne' (hr : ∀ i, 0 < rates i) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (h1 : vectorField rates x = 0) (h2 : vectorField rates y = 0) (hxy : x ≤ y) (hne : x ≠ y)
    (i : Fin n) : x i < y i := by
  refine lt_of_le_of_ne (hxy i) fun hi => hne ?_
  have hsub : ∀ j, flux rates y j - flux rates x j =
      rates j * ((y j - x j) * (1 - y (j + 1)) - x j * (y (j + 1) - x (j + 1))) := fun j => by
    simp only [flux]
    ring
  have hR : flux rates y 0 = flux rates x 0 := by
    refine le_antisymm ?_ ?_
    · have h3 := hsub i
      rw [hi, sub_self, zero_mul, zero_sub, flux_eq h1 i 0, flux_eq h2 i 0] at h3
      have h4 := mul_nonneg (hr i).le (mul_nonneg (hy.1 i) (sub_nonneg.2 (hxy (i + 1))))
      linarith
    · have h3 := hsub (i - 1)
      rw [sub_add_cancel, hi, sub_self, mul_zero, sub_zero, flux_eq h1 _ 0, flux_eq h2 _ 0] at h3
      have h4 := mul_nonneg (hr (i - 1)).le (mul_nonneg (sub_nonneg.2 (hxy (i - 1)))
        (sub_nonneg.2 (hy.2 i)))
      simp only [Pi.one_apply] at h4
      linarith
  have hx0 : 0 ≤ flux rates x 0 := mul_nonneg (mul_nonneg (hr 0).le (hx.1 0))
    (sub_nonneg.2 (hx.2 _))
  rcases hx0.eq_or_lt with h0 | h0
  · rcases eq_zero_or_one hr fun i => (flux_eq h1 i 0).trans h0.symm with h5 | h5 <;>
      rcases eq_zero_or_one hr fun i => (flux_eq h2 i 0).trans (hR.trans h0.symm) with h6 | h6 <;>
      rw [h5, h6] at hi ⊢ <;> simp at hi
  · refine funext fun j => forall_of_succ (p := fun j => x j = y j) (fun j hj => ?_) hi j
    have hxj : 0 < x j := pos_of_flux_pos hx (by rwa [flux_eq h1 j 0])
    have h3 := hsub j
    rw [flux_eq h1 j 0, flux_eq h2 j 0, hR, sub_self, hj, sub_self, zero_mul, zero_sub] at h3
    rw [hj] at hxj
    have h4 : y (j + 1) - x (j + 1) = 0 := by
      by_contra hcon
      have : rates j * -(y j * (y (j + 1) - x (j + 1))) ≠ 0 :=
        mul_ne_zero (hr j).ne' (neg_ne_zero.2 (mul_ne_zero hxj.ne' hcon))
      exact this h3.symm
    linarith

/-- For positive rates and `s ∈ [0, n]` there is an equilibrium in the unit cube with the total
occupancy `s`. -/
private theorem exists_equilibrium (hr : ∀ i, 0 < rates i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) n) :
    ∃ x ∈ Icc (0 : Fin n → ℝ) 1, ∑ i, x i = s ∧ vectorField rates x = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  let K : Set (Fin n → ℝ) := Icc 0 1 ∩ {x | ∑ i, x i = s}
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hKcv : Convex ℝ K := by
    refine (convex_Icc 0 1).inter fun x hx y hy a b _ _ hab => ?_
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hx hy ⊢
    rw [hx, hy, ← add_mul, hab, one_mul]
  have hKne : K.Nonempty := by
    refine ⟨fun _ => s / n, ⟨fun i => div_nonneg hs.1 hn.le, fun i => (div_le_one hn).2 hs.2⟩, ?_⟩
    simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, rates i ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range rates).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  have hM0 : 0 < M := (hr 0).trans_le (hM 0)
  have hmap : MapsTo (fun x i => x i + M⁻¹ * vectorField rates x i) K K := by
    intro x hx
    have hx0 : ∀ i, 0 ≤ x i := hx.1.1
    have hx1 : ∀ i, x i ≤ 1 := hx.1.2
    have hq : ∀ i, 0 ≤ M⁻¹ * rates i ∧ M⁻¹ * rates i ≤ 1 := fun i =>
      ⟨mul_nonneg (inv_nonneg.2 hM0.le) (hr i).le, by
        rw [inv_mul_le_iff₀ hM0, mul_one]; exact hM i⟩
    have hf : ∀ i, M⁻¹ * vectorField rates x i =
        (M⁻¹ * rates (i - 1)) * (x (i - 1) * (1 - x i)) -
          (M⁻¹ * rates i) * (x i * (1 - x (i + 1))) := fun i => by
      simp only [vectorField, flux, sub_add_cancel]
      ring
    have h1 : ∀ i j, 0 ≤ x i * (1 - x j) := fun i j =>
      mul_nonneg (hx0 i) (sub_nonneg.2 (hx1 j))
    have h2 : ∀ i j, x i * (1 - x j) ≤ x i ∧ x i * (1 - x j) ≤ 1 - x j := fun i j =>
      ⟨mul_le_of_le_one_right (hx0 i) (by linarith [hx0 j]),
        mul_le_of_le_one_left (sub_nonneg.2 (hx1 j)) (hx1 i)⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have h3 := mul_nonneg (hq (i - 1)).1 (h1 (i - 1) i)
      have h4 := mul_le_of_le_one_left (h1 i (i + 1)) (hq i).2
      simp only [Pi.zero_apply]
      rw [hf]
      linarith [(h2 i (i + 1)).1]
    · have h3 := mul_nonneg (hq i).1 (h1 i (i + 1))
      have h4 := mul_le_of_le_one_left (h1 (i - 1) i) (hq (i - 1)).2
      simp only [Pi.one_apply]
      rw [hf]
      linarith [(h2 (i - 1) i).2]
    · have hsum : ∑ i, vectorField rates x i = 0 := by
        simp only [vectorField, Finset.sum_sub_distrib, sub_eq_zero]
        exact Equiv.sum_comp (Equiv.subRight 1) (flux rates x)
      simp only [mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
      exact hx.2
  obtain ⟨x, hx, hfx⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hKc
    hKcv hKne (f := fun x i => x i + M⁻¹ * vectorField rates x i)
    (by unfold vectorField flux; fun_prop) hmap
  refine ⟨x, hx.1, hx.2, funext fun i => ?_⟩
  have h3 := congrFun hfx i
  have h4 : M⁻¹ * vectorField rates x i = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left (inv_ne_zero hM0.ne')

/-! ### The curve of equilibria -/

/-- A family of equilibria `e s` in the unit cube, with the total occupancy `s` for `s ∈ [0, n]`,
extended to all real `s` by its values at `0` and at `n`. -/
private structure Curve (rates : Fin n → ℝ) (e : ℝ → Fin n → ℝ) : Prop where
  mem : ∀ s, e s ∈ Icc (0 : Fin n → ℝ) 1
  sum : ∀ s ∈ Icc (0 : ℝ) n, ∑ i, e s i = s
  eq : ∀ s, vectorField rates (e s) = 0
  proj : ∀ s, e s = e (max 0 (min s n))

private theorem exists_curve (hr : ∀ i, 0 < rates i) : ∃ e, Curve rates e := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : ∀ s : ℝ, max 0 (min s n) ∈ Icc (0 : ℝ) n := fun s =>
    ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  choose e h1 h2 h3 using fun s : ℝ => exists_equilibrium (rates := rates) hr (hp s)
  have hid : ∀ s ∈ Icc (0 : ℝ) n, max 0 (min s n) = s := fun s hs => by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  refine ⟨fun s => e (max 0 (min s n)), fun s => h1 _, fun s hs => ?_, fun s => h3 _, fun s => ?_⟩
  · rw [h2, hid _ (hp s), hid _ hs]
  · rw [hid _ (hp s)]

namespace Curve

variable {e : ℝ → Fin n → ℝ}

private theorem unique (hr : ∀ i, 0 < rates i) (he : Curve rates e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) n) (hy : y ∈ Icc 0 1) (hsum : ∑ i, y i = s)
    (h0 : vectorField rates y = 0) : y = e s := by
  have h1 : ∑ i, y i = ∑ i, e s i := by rw [hsum, he.sum s hs]
  rcases le_or_le hr hy (he.mem s) h0 (he.eq s) with h | h
  · exact funext fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 h1 i (Finset.mem_univ i)
  · exact funext fun i =>
      ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 h1.symm i (Finset.mem_univ i)).symm

private theorem mono (hr : ∀ i, 0 < rates i) (he : Curve rates e) : Monotone e := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : ∀ s : ℝ, max 0 (min s n) ∈ Icc (0 : ℝ) n := fun s =>
    ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  intro s t hst
  rw [he.proj s, he.proj t]
  have hst' : max 0 (min s n) ≤ max (0 : ℝ) (min t n) :=
    max_le_max le_rfl (min_le_min_right _ hst)
  rcases le_or_le hr (he.mem _) (he.mem _) (he.eq (max 0 (min s n))) (he.eq (max 0 (min t n)))
    with h | h
  · exact h
  · have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    rw [he.sum _ (hp s), he.sum _ (hp t)] at h1
    rw [le_antisymm hst' h1]

private theorem sub_le (hr : ∀ i, 0 < rates i) (he : Curve rates e) {s t : ℝ} (hst : s ≤ t)
    (i : Fin n) : e t i - e s i ≤ t - s := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : ∀ s : ℝ, max 0 (min s n) ∈ Icc (0 : ℝ) n := fun s =>
    ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  have h1 : e t i - e s i ≤ ∑ j, (e t j - e s j) :=
    Finset.single_le_sum (f := fun j => e t j - e s j)
      (fun j _ => sub_nonneg.2 (he.mono hr hst j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, he.proj s, he.proj t, he.sum _ (hp s), he.sum _ (hp t)] at h1
  rw [he.proj s, he.proj t]
  refine h1.trans ?_
  rcases le_total s n with h2 | h2 <;> rcases le_total t n with h3 | h3 <;>
    rcases le_total 0 s with h4 | h4 <;> rcases le_total 0 t with h5 | h5 <;>
    simp only [min_eq_left, min_eq_right, h2, h3, max_eq_left, max_eq_right, h4, h5, hn] <;>
    linarith

private theorem lipschitz (hr : ∀ i, 0 < rates i) (he : Curve rates e) (i : Fin n) :
    LipschitzWith 1 fun s => e s i := by
  refine LipschitzWith.of_le_add fun s t => ?_
  rcases le_total s t with h | h
  · exact (he.mono hr h i).trans (le_add_of_nonneg_right dist_nonneg)
  · have := he.sub_le hr h i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith

private theorem lt (hr : ∀ i, 0 < rates i) (he : Curve rates e) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) n) (ht : t ∈ Icc (0 : ℝ) n) (hst : s < t) (i : Fin n) :
    e s i < e t i := by
  refine lt_of_le_of_ne' hr (he.mem s) (he.mem t) (he.eq s) (he.eq t) (he.mono hr hst.le)
    (fun h => hst.ne ?_) i
  rw [← he.sum s hs, ← he.sum t ht, h]

/-- The flux out of site `0` at `e s`. If `e s` is an equilibrium, this is the common value of its
fluxes. -/
private noncomputable def top (rates : Fin n → ℝ) (e : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  flux rates (e s) 0

private theorem flux_top (he : Curve rates e) (s : ℝ) (i : Fin n) :
    flux rates (e s) i = top rates e s := flux_eq (he.eq s) i 0

private theorem prod_shift (f : Fin n → ℝ) : ∏ i, f (i + 1) = ∏ i, f i :=
  Equiv.prod_comp (Equiv.addRight 1) f

private theorem prod_lt {f g : Fin n → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i < g i) :
    ∏ i, f i < ∏ i, g i := by
  by_cases hf : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    exact Finset.prod_pos fun j _ => (h0 j).trans_lt (h j)
  · push Not at hf
    exact Finset.prod_lt_prod₀ (fun i _ => lt_of_le_of_ne (h0 i) (hf i).symm)
      (fun i _ => (h i).le) ⟨0, Finset.mem_univ 0, h 0⟩

/-- Let the rates be positive and `s < t` in `[0, n]`. If the flux at `e t` is at most that at
`e s`, then `∏ (1 - e t i) ≤ ∏ e s i`. If it is at least that at `e s`, then
`∏ e s i ≤ ∏ (1 - e t i)`. -/
private theorem prod_le_of_top_le (hr : ∀ i, 0 < rates i) (he : Curve rates e) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) n) (ht : t ∈ Icc (0 : ℝ) n) (hst : s < t) :
    (top rates e t ≤ top rates e s → ∏ i, (1 - e t i) ≤ ∏ i, e s i) ∧
      (top rates e s ≤ top rates e t → ∏ i, e s i ≤ ∏ i, (1 - e t i)) := by
  have hd : ∀ i, 0 < e t i - e s i := fun i => sub_pos.2 (he.lt hr hs ht hst i)
  have hD : 0 < ∏ i, (e t i - e s i) := Finset.prod_pos fun i _ => hd i
  have hsub : ∀ i, top rates e t - top rates e s =
      rates i * ((e t i - e s i) * (1 - e t (i + 1)) - e s i * (e t (i + 1) - e s (i + 1))) :=
    fun i => by
      rw [← he.flux_top t i, ← he.flux_top s i]
      simp only [flux]
      ring
  have h0 : ∀ i, 0 ≤ (e t i - e s i) * (1 - e t (i + 1)) := fun i =>
    mul_nonneg (hd i).le (sub_nonneg.2 ((he.mem t).2 _))
  have h1 : ∀ i, 0 ≤ e s i * (e t (i + 1) - e s (i + 1)) := fun i =>
    mul_nonneg ((he.mem s).1 i) (hd _).le
  have hP : ∏ i, (e t i - e s i) * (1 - e t (i + 1)) =
      (∏ i, (e t i - e s i)) * ∏ i, (1 - e t i) := by
    rw [Finset.prod_mul_distrib, prod_shift fun i => 1 - e t i]
  have hQ : ∏ i, e s i * (e t (i + 1) - e s (i + 1)) =
      (∏ i, (e t i - e s i)) * ∏ i, e s i := by
    rw [Finset.prod_mul_distrib, prod_shift fun i => e t i - e s i, mul_comm]
  constructor
  · intro h
    refine le_of_mul_le_mul_left ?_ hD
    rw [← hP, ← hQ]
    refine Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => ?_
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos (hr i) (sub_pos.2 hcon)
    rw [← hsub] at this
    linarith
  · intro h
    refine le_of_mul_le_mul_left ?_ hD
    rw [← hP, ← hQ]
    refine Finset.prod_le_prod₀ (fun i _ => h1 i) fun i _ => ?_
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos (hr i) (sub_pos.2 hcon)
    have h2 := hsub i
    nlinarith

private theorem at_zero (he : Curve rates e) : e 0 = 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := he.sum 0 ⟨le_rfl, hn⟩
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (he.mem 0).1 i).1 h1 i
    (Finset.mem_univ i)

private theorem at_n (he : Curve rates e) : e n = 1 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := he.sum n ⟨hn, le_rfl⟩
  have h2 : ∑ i, (1 - e n i) = 0 := by
    rw [Finset.sum_sub_distrib, h1]
    simp
  refine funext fun i => ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 ((he.mem n).2 i)).1 h2 i
    (Finset.mem_univ i)
  simp only [Pi.one_apply] at h3 ⊢
  linarith

/-- For positive rates the flux of the equilibria has exactly one maximizer on `[0, n]`. It lies in
`(0, n)`, and the products of the occupancies and of the vacancies agree there. -/
private theorem exists_max (hr : ∀ i, 0 < rates i) (he : Curve rates e) :
    ∃ sOpt ∈ Ioo (0 : ℝ) n, (∀ s ∈ Icc (0 : ℝ) n, s ≠ sOpt → top rates e s < top rates e sOpt) ∧
      ∏ i, e sOpt i = ∏ i, (1 - e sOpt i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hc : Continuous fun s => ∏ i, e s i - ∏ i, (1 - e s i) := by
    have h1 : ∀ i, Continuous fun s => e s i := fun i => (he.lipschitz hr i).continuous
    exact (continuous_finsetProd _ fun i _ => h1 i).sub
      (continuous_finsetProd _ fun i _ => continuous_const.sub (h1 i))
  have hn0 : n ≠ 0 := NeZero.ne n
  have h0 : ∏ i, e 0 i - ∏ i, (1 - e 0 i) = -1 := by
    rw [he.at_zero]
    simp [hn0]
  have h1 : ∏ i, e n i - ∏ i, (1 - e n i) = 1 := by
    rw [he.at_n]
    simp [hn0]
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc hn.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ by rw [h0, h1]; norm_num)
  dsimp only at hσ0
  have hbal : ∏ i, e σ i = ∏ i, (1 - e σ i) := by linarith
  have hσ' : σ ∈ Ioo (0 : ℝ) n := by
    refine ⟨lt_of_le_of_ne hσ.1 ?_, lt_of_le_of_ne hσ.2 ?_⟩
    · rintro rfl
      rw [h0] at hσ0
      norm_num at hσ0
    · rintro rfl
      rw [h1] at hσ0
      norm_num at hσ0
  refine ⟨σ, hσ', fun s hs hne => ?_, hbal⟩
  rcases lt_or_gt_of_ne hne with h | h
  · by_contra hcon
    have h2 := (he.prod_le_of_top_le hr hs hσ h).1 (not_lt.1 hcon)
    have h3 := prod_lt (fun i => (he.mem s).1 i) (he.lt hr hs hσ h)
    linarith
  · by_contra hcon
    have h2 := (he.prod_le_of_top_le hr hσ hs h).2 (not_lt.1 hcon)
    have h3 := prod_lt (f := fun i => 1 - e s i) (g := fun i => 1 - e σ i)
      (fun i => sub_nonneg.2 ((he.mem s).2 i)) fun i => sub_lt_sub_left (he.lt hr hσ hs h i) 1
    linarith

/-- For positive rates and almost every `s ∈ [0, n]` the flux at `e s` has a derivative in `s`, with
the sign of `∏ (1 - e s i) - ∏ e s i`. -/
private theorem ae_slope (hr : ∀ i, 0 < rates i) (he : Curve rates e) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) n), ∃ d, HasDerivAt (top rates e) d s ∧
      Real.sign d = Real.sign ((∏ i, (1 - e s i)) - ∏ i, e s i) := by
  have h1 : ∀ᵐ s : ℝ, ∀ i, DifferentiableAt ℝ (fun s => e s i) s :=
    ae_all_iff.2 fun i => (he.lipschitz hr i).ae_differentiableAt
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1] with s hs hsI
  have hd : ∀ i, HasDerivAt (fun s => e s i) (deriv (fun s => e s i) s) s := fun i =>
    (hs i).hasDerivAt
  set d : Fin n → ℝ := fun i => deriv (fun s => e s i) s with hdd
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    have h2 : Monotone fun s => e s i := fun a b hab => he.mono hr hab i
    exact h2.deriv_nonneg
  have hsum : ∑ i, d i = 1 := by
    have h2 : HasDerivAt (fun s => ∑ i, e s i) (∑ i, d i) s :=
      HasDerivAt.fun_sum fun i _ => hd i
    have h3 : (fun s => ∑ i, e s i) =ᶠ[𝓝 s] id := by
      filter_upwards [Icc_mem_nhds hsI.1 hsI.2] with u hu using he.sum u hu
    exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id s)
  set D := rates 0 * (d 0 * (1 - e s (0 + 1)) - e s 0 * d (0 + 1)) with hD
  have hDi : ∀ i, HasDerivAt (top rates e)
      (rates i * (d i * (1 - e s (i + 1)) - e s i * d (i + 1))) s := fun i => by
    have h2 := (((hd i).const_mul (rates i)).mul ((hd (i + 1)).const_sub 1))
    have h3 : (top rates e) = fun s => rates i * e s i * (1 - e s (i + 1)) :=
      funext fun u => (he.flux_top u i).symm
    rw [h3]
    convert h2 using 1
    ring
  have hDeq : ∀ i, D = rates i * (d i * (1 - e s (i + 1)) - e s i * d (i + 1)) := fun i =>
    (hDi 0).unique (hDi i)
  refine ⟨D, hDi 0, ?_⟩
  have hx0 : ∀ i, 0 ≤ e s i := fun i => (he.mem s).1 i
  have hx1 : ∀ i, 0 ≤ 1 - e s i := fun i => sub_nonneg.2 ((he.mem s).2 i)
  have ha : ∀ i, 0 ≤ d i * (1 - e s (i + 1)) := fun i => mul_nonneg (hd0 i) (hx1 _)
  have hb : ∀ i, 0 ≤ e s i * d (i + 1) := fun i => mul_nonneg (hx0 i) (hd0 _)
  have hP : ∏ i, d i * (1 - e s (i + 1)) = (∏ i, d i) * ∏ i, (1 - e s i) := by
    rw [Finset.prod_mul_distrib, prod_shift fun i => 1 - e s i]
  have hQ : ∏ i, e s i * d (i + 1) = (∏ i, d i) * ∏ i, e s i := by
    rw [Finset.prod_mul_distrib, prod_shift d, mul_comm]
  rcases lt_trichotomy D 0 with h | h | h
  · have h2 : ∀ i, d i * (1 - e s (i + 1)) < e s i * d (i + 1) := fun i => by
      have h3 := hDeq i
      by_contra hcon
      have := mul_nonneg (hr i).le (sub_nonneg.2 (not_lt.1 hcon))
      linarith
    have h3 : ∀ i, 0 < d i := fun i => by
      have h4 := (ha (i - 1)).trans_lt (h2 (i - 1))
      rw [sub_add_cancel] at h4
      exact lt_of_le_of_ne (hd0 i) fun h5 => by simp [← h5] at h4
    have h4 := prod_lt ha h2
    rw [hP, hQ] at h4
    have h5 := lt_of_mul_lt_mul_left h4 (Finset.prod_nonneg fun i _ => hd0 i)
    rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
  · have h2 : ∀ i, d i * (1 - e s (i + 1)) = e s i * d (i + 1) := fun i => by
      have h3 := hDeq i
      rw [h] at h3
      have := (mul_eq_zero.1 h3.symm).resolve_left (hr i).ne'
      linarith
    have h3 : ∀ i, d i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      have hsI' : s ∈ Icc (0 : ℝ) n := Ioo_subset_Icc_self hsI
      have h4 : ∀ j, d j = 0 := forall_of_succ (fun j hj => by
        have h5 := h2 j
        have h6 : 0 < e s j :=
          ((he.mem 0).1 j).trans_lt (he.lt hr ⟨le_rfl, n.cast_nonneg⟩ hsI' hsI.1 j)
        rw [hj, zero_mul] at h5
        exact (mul_eq_zero.1 h5.symm).resolve_left h6.ne') hi
      simp [h4] at hsum
    have h4 : (∏ i, d i) * ∏ i, (1 - e s i) = (∏ i, d i) * ∏ i, e s i := by
      rw [← hP, ← hQ]
      exact Finset.prod_congr rfl fun i _ => h2 i
    have h5 := mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => h3 i) h4
    rw [h, h5, sub_self]
  · have h2 : ∀ i, e s i * d (i + 1) < d i * (1 - e s (i + 1)) := fun i => by
      have h3 := hDeq i
      by_contra hcon
      have := mul_nonneg (hr i).le (sub_nonneg.2 (not_lt.1 hcon))
      linarith
    have h4 := prod_lt hb h2
    rw [hP, hQ] at h4
    have h5 := lt_of_mul_lt_mul_left h4 (Finset.prod_nonneg fun i _ => hd0 i)
    rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]

end Curve

/-! ### Convergence -/

/-- Let `0 ≤ a ≤ b`. A function with derivatives within `[0, ∞)` that are nonnegative on `[a, b]`
has a value at `b` at least that at `a`. -/
private theorem le_of_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h' : ∀ t ∈ Icc a b, 0 ≤ f' t) : f a ≤ f b := by
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t := fun t ht =>
    (h t (ha.trans ht.1)).mono fun u hu => ha.trans hu.1
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (h1 t ht).continuousWithinAt)
    (fun t ht => (h1 t (interior_subset ht)).mono interior_subset)
    (fun t ht => h' t (interior_subset ht)) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- The function `u ↦ min(u, 0)²` has the derivative `2 min(u, 0)`. -/
private theorem hasDerivAt_min_sq (u : ℝ) :
    HasDerivAt (fun u : ℝ => min u 0 ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have h1 : (fun u : ℝ => min u 0 ^ 2) =ᶠ[𝓝 u] fun u => u ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with v hv
      rw [min_eq_left (le_of_lt hv)]
    rw [min_eq_left h.le]
    simpa using (hasDerivAt_pow 2 u).congr_of_eventuallyEq h1
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [min_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun u : ℝ => u ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun u => ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      rcases le_total u 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        nlinarith
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) one_lt_two
  · have h1 : (fun u : ℝ => min u 0 ^ 2) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [min_eq_right (le_of_lt hv)]
      simp
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq h1

variable {e : ℝ → Fin n → ℝ} {X : ℝ → Fin n → ℝ}

/-- The equation for the difference between a solution `X` and the equilibrium `e σ`. It is linear
in the difference, with coefficients that depend on `X`. -/
private theorem hasDeriv_sub (he : Curve rates e)
    (hX : IsIntegralCurveOn X (fun _ => vectorField rates) (Ici 0)) (σ : ℝ) (i : Fin n) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun t => X t i - e σ i)
      (rates (i - 1) * (1 - X t i) * (X t (i - 1) - e σ (i - 1)) +
        rates i * e σ i * (X t (i + 1) - e σ (i + 1)) -
        (rates (i - 1) * e σ (i - 1) + rates i * (1 - X t (i + 1))) * (X t i - e σ i))
      (Ici 0) t := by
  have h1 := (hasDerivWithinAt_pi.1 (hX t ht) i).sub_const (e σ i)
  have h2 := congrFun (he.eq σ) i
  convert h1 using 1
  change _ = vectorField rates (X t) i
  simp only [Pi.zero_apply] at h2
  rw [← sub_zero (vectorField rates (X t) i), ← h2]
  simp only [vectorField, flux, sub_add_cancel]
  ring

/-- Let the rates be positive and let `X` be a solution in the unit cube. If `X` is at least the
equilibrium `e σ` at a time `a ≥ 0`, then also at every later time. -/
private theorem comparison (hr : ∀ i, 0 < rates i) (he : Curve rates e)
    (hX : IsIntegralCurveOn X (fun _ => vectorField rates) (Ici 0))
    (hXc : ∀ t, 0 ≤ t → X t ∈ Icc 0 1) {σ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : e σ ≤ X a) : e σ ≤ X b := by
  obtain ⟨L, hL⟩ : ∃ L, ∀ i, rates i ≤ L := by
    obtain ⟨L, hL⟩ := (Set.finite_range rates).bddAbove
    exact ⟨L, fun i => hL ⟨i, rfl⟩⟩
  have hL0 : 0 < L := (hr 0).trans_le (hL 0)
  set w : ℝ → Fin n → ℝ := fun t i => X t i - e σ i with hw
  set m : ℝ → Fin n → ℝ := fun t i => min (w t i) 0 with hm
  set N : ℝ → ℝ := fun t => ∑ i, m t i ^ 2 with hN
  set w' : ℝ → Fin n → ℝ := fun t i => rates (i - 1) * (1 - X t i) * w t (i - 1) +
    rates i * e σ i * w t (i + 1) -
    (rates (i - 1) * e σ (i - 1) + rates i * (1 - X t (i + 1))) * w t i with hw'
  have hNd : ∀ t, 0 ≤ t → HasDerivWithinAt N (∑ i, 2 * m t i * w' t i) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => HasDerivAt.comp_hasDerivWithinAt
      (h₂ := fun u : ℝ => min u 0 ^ 2) (h := fun t => w t i) t (hasDerivAt_min_sq (w t i))
      (hasDeriv_sub he hX σ i ht)
  have hNb : ∀ t, 0 ≤ t → ∑ i, 2 * m t i * w' t i ≤ 4 * L * N t := by
    intro t ht
    have hX0 : ∀ i, 0 ≤ X t i := (hXc t ht).1
    have hX1 : ∀ i, X t i ≤ 1 := (hXc t ht).2
    have he0 : ∀ i, 0 ≤ e σ i := (he.mem σ).1
    have he1 : ∀ i, e σ i ≤ 1 := (he.mem σ).2
    have hprod : ∀ (i j : Fin n) (q : ℝ), 0 ≤ q → q ≤ L →
        2 * m t i * (q * w t j) ≤ L * (m t i ^ 2 + m t j ^ 2) := by
      intro i j q hq0 hqL
      have h1 : m t i ≤ 0 := min_le_right _ _
      have h2 : m t j ≤ w t j := min_le_left _ _
      have h3 : m t j ≤ 0 := min_le_right _ _
      have h4 : m t i * w t j ≤ m t i * m t j := mul_le_mul_of_nonpos_left h2 h1
      have h5 : 0 ≤ m t i * m t j := mul_nonneg_of_nonpos_of_nonpos h1 h3
      have h6 : q * (m t i * w t j) ≤ L * (m t i * m t j) :=
        (mul_le_mul_of_nonneg_left h4 hq0).trans (mul_le_mul_of_nonneg_right hqL h5)
      nlinarith [mul_nonneg hL0.le (sq_nonneg (m t i - m t j))]
    have hterm : ∀ i, 2 * m t i * w' t i ≤
        L * (m t i ^ 2 + m t (i - 1) ^ 2) + L * (m t i ^ 2 + m t (i + 1) ^ 2) := by
      intro i
      have h1 := hprod i (i - 1) (rates (i - 1) * (1 - X t i))
        (mul_nonneg (hr _).le (sub_nonneg.2 (hX1 i)))
        ((mul_le_of_le_one_right (hr _).le (by linarith [hX0 i])).trans (hL _))
      have h2 := hprod i (i + 1) (rates i * e σ i) (mul_nonneg (hr _).le (he0 i))
        ((mul_le_of_le_one_right (hr _).le (he1 i)).trans (hL _))
      have h3 : 0 ≤ rates (i - 1) * e σ (i - 1) + rates i * (1 - X t (i + 1)) :=
        add_nonneg (mul_nonneg (hr _).le (he0 _)) (mul_nonneg (hr _).le (sub_nonneg.2 (hX1 _)))
      have h4 : 0 ≤ m t i * w t i := by
        rcases le_total (w t i) 0 with h5 | h5
        · rw [hm]
          simp only [min_eq_left h5]
          exact mul_self_nonneg _
        · rw [hm]
          simp only [min_eq_right h5, zero_mul, le_refl]
      have h5 := mul_nonneg h3 h4
      simp only [hw']
      nlinarith
    refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
    have h1 : ∑ i, m t (i - 1) ^ 2 = N t :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin n)) fun i => m t i ^ 2
    have h2 : ∑ i, m t (i + 1) ^ 2 = N t :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i => m t i ^ 2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    change L * (N t + N t) + L * (N t + N t) = _
    ring
  have hNa : N a = 0 := Finset.sum_eq_zero fun i _ => by
    simp only [hm, hw]
    rw [min_eq_right (sub_nonneg.2 (h i))]
    simp
  have h1 := le_of_hasDeriv (f := fun t => -(N t * Real.exp (-(4 * L * t)))) ha hab
    (fun t ht => ((hNd t ht).mul
      ((((hasDerivAt_id t).const_mul (4 * L)).fun_neg).exp.hasDerivWithinAt)).fun_neg)
    (fun t ht => by
      have h2 := hNb t (ha.trans ht.1)
      have h3 := Real.exp_pos (-(4 * L * t))
      simp only [id]
      nlinarith)
  rw [hNa, zero_mul, neg_zero, neg_nonneg] at h1
  have h2 : N b ≤ 0 := by
    by_contra hcon
    exact absurd h1 (not_le.2 (mul_pos (not_le.1 hcon) (Real.exp_pos _)))
  intro i
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (m b i)).1
    (le_antisymm h2 (Finset.sum_nonneg fun i _ => sq_nonneg _)) i (Finset.mem_univ i)
  have h4 : min (w b i) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
  exact sub_nonneg.1 (min_eq_right_iff.1 h4)

/-- Let `0 < c ≤ 1`, let the functions `w i` be nonnegative from the time `a ≥ 0` on, and let
`w' i ≥ c * w (i + 1) - C * w i` there. Then each `w i` at the time `a + 1` is at least a fixed
positive multiple of each `w j` at the time `a`. -/
private theorem push {w w' : ℝ → Fin n → ℝ} {a c C : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hw : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun t => w t i) (w' t i) (Ici 0) t)
    (h0 : ∀ i, ∀ t, a ≤ t → 0 ≤ w t i)
    (h : ∀ i, ∀ t, a ≤ t → c * w t (i + 1) - C * w t i ≤ w' t i) (i j : Fin n) :
    Real.exp (-C) * (c / n) ^ n * w a j ≤ w (a + 1) i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set u : ℝ → Fin n → ℝ := fun t i => w t i * Real.exp (C * (t - a)) with hu
  have hu0 : ∀ i, ∀ t, a ≤ t → 0 ≤ u t i := fun i t ht =>
    mul_nonneg (h0 i t ht) (Real.exp_pos _).le
  have hud : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun t => u t i)
      ((w' t i + C * w t i) * Real.exp (C * (t - a))) (Ici 0) t := fun i t ht => by
    have h2 : HasDerivAt (fun t => Real.exp (C * (t - a))) (Real.exp (C * (t - a)) * C) t := by
      have h3 : HasDerivAt (fun t => C * (t - a)) C t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul C
      exact h3.exp
    have h1 := (hw i t ht).fun_mul (h2.hasDerivWithinAt (s := Ici 0))
    convert h1 using 1
    ring
  have hlow : ∀ i t, a ≤ t →
      c * u t (i + 1) ≤ (w' t i + C * w t i) * Real.exp (C * (t - a)) := fun i t ht => by
    simp only [hu]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h i t ht]) (Real.exp_pos _).le
  have hmono : ∀ i {t t' : ℝ}, a ≤ t → t ≤ t' → u t i ≤ u t' i := fun i t t' ht htt' =>
    le_of_hasDeriv (ha.trans ht) htt' (hud i) fun v hv =>
      (mul_nonneg hc.le (hu0 _ v (ht.trans hv.1))).trans (hlow i v (ht.trans hv.1))
  have hstep : ∀ i {t t' : ℝ}, a ≤ t → t ≤ t' → c * (t' - t) * u t (i + 1) ≤ u t' i := by
    intro i t t' ht htt'
    have h1 := le_of_hasDeriv (f := fun v => u v i - c * u t (i + 1) * v) (ha.trans ht) htt'
      (fun v hv => (hud i v hv).sub (((hasDerivAt_id v).const_mul _).hasDerivWithinAt))
      (fun v hv => by
        have h2 := hlow i v (ht.trans hv.1)
        have h3 := mul_le_mul_of_nonneg_left (hmono (i + 1) ht hv.1) hc.le
        linarith)
    have h2 := hu0 i t ht
    linarith
  -- `n` steps of the length `1 / n`
  have hk : ∀ k : ℕ, (c / n) ^ k * u a j ≤ u (a + k / n) (Fin.ofNat n (j.val + k * (n - 1))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Fin.ofNat n (j.val + (k + 1) * (n - 1)) + 1 =
          Fin.ofNat n (j.val + k * (n - 1)) := by
        refine Fin.ext ?_
        have h2 : j.val + (k + 1) * (n - 1) + 1 = j.val + k * (n - 1) + n := by
          have := Nat.pos_of_neZero n
          rw [add_mul]
          omega
        simp [Fin.val_add, h2]
      have h3 := hstep (Fin.ofNat n (j.val + (k + 1) * (n - 1)))
        (t := a + k / n) (t' := a + (k + 1 : ℕ) / n) (le_add_of_nonneg_right (by positivity))
        (by push_cast; gcongr; linarith)
      rw [h1] at h3
      have h4 : c * (a + ((k + 1 : ℕ) : ℝ) / n - (a + k / n)) = c / n := by
        push_cast
        field_simp
        ring
      rw [h4] at h3
      refine le_trans ?_ h3
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  -- the number of steps from `j` to `i`
  obtain ⟨k, hkn, hki⟩ : ∃ k ≤ n, Fin.ofNat n (j.val + k * (n - 1)) = i := by
    have key : ∀ m K a b : ℕ, 0 < m → b + (m - 1) = a + K → b + (K + 1) * (m - 1) = a + m * K := by
      intro m K a b hm h1
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp only [Nat.succ_eq_add_one, add_tsub_cancel_right] at h1 ⊢
      linarith
    have hi := i.isLt
    have hj := j.isLt
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨0, by omega, Fin.ext (by simp)⟩
    have hij' : i.val ≠ j.val := fun h1 => hij (Fin.ext h1)
    rcases le_or_gt i.val j.val with h1 | h1
    · refine ⟨j.val - i.val, by omega, Fin.ext ?_⟩
      have h2 : j.val + (j.val - i.val) * (n - 1) = i.val + n * (j.val - i.val) := by
        obtain ⟨K, hK⟩ : ∃ K, j.val - i.val = K + 1 := ⟨j.val - i.val - 1, by omega⟩
        rw [hK, key n K (i.val + n) j.val (by omega) (by omega)]
        ring
      simp [h2, Nat.mod_eq_of_lt hi]
    · refine ⟨j.val + n - i.val - 1 + 1, by omega, Fin.ext ?_⟩
      simp [key n (j.val + n - i.val - 1) i.val j.val (by omega) (by omega),
        Nat.mod_eq_of_lt hi]
  have hq : 0 ≤ c / n := by positivity
  have hq1 : c / n ≤ 1 := by
    rw [div_le_one hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
    linarith
  have h1 := hk k
  rw [hki] at h1
  have h2 : a ≤ a + (k : ℝ) / n := le_add_of_nonneg_right (by positivity)
  have h3 : a + (k : ℝ) / n ≤ a + 1 := by
    have : (k : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hkn)
    linarith
  have h4 := h1.trans (hmono i h2 h3)
  have h5 : u a j = w a j := by simp [hu]
  have h6 : u (a + 1) i = w (a + 1) i * Real.exp C := by simp [hu]
  rw [h5, h6] at h4
  have h7 : (c / n) ^ n * w a j ≤ w (a + 1) i * Real.exp C :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 hkn) (h0 j a le_rfl)).trans h4
  calc Real.exp (-C) * (c / n) ^ n * w a j = Real.exp (-C) * ((c / n) ^ n * w a j) := by ring
    _ ≤ Real.exp (-C) * (w (a + 1) i * Real.exp C) :=
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = w (a + 1) i := by
        rw [mul_comm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Let the rates be positive and let `X` be a solution in the unit cube with a positive total
occupancy. Then at some time all sites have a positive occupancy. -/
private theorem eventually_pos (hr : ∀ i, 0 < rates i)
    (hX : IsIntegralCurveOn X (fun _ => vectorField rates) (Ici 0))
    (hXc : ∀ t, 0 ≤ t → X t ∈ Icc 0 1) (h0 : 0 < ∑ i, X 0 i) :
    ∃ T, 0 ≤ T ∧ ∀ i, 0 < X T i := by
  obtain ⟨L, hL⟩ : ∃ L, ∀ i, rates i ≤ L := by
    obtain ⟨L, hL⟩ := (Set.finite_range rates).bddAbove
    exact ⟨L, fun i => hL ⟨i, rfl⟩⟩
  have hXd : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun t => X t i) (vectorField rates (X t) i)
      (Ici 0) t := fun i t ht => hasDerivWithinAt_pi.1 (hX t ht) i
  have hf0 : ∀ i t, 0 ≤ t → 0 ≤ flux rates (X t) i := fun i t ht =>
    mul_nonneg (mul_nonneg (hr i).le ((hXc t ht).1 i)) (sub_nonneg.2 ((hXc t ht).2 _))
  -- an occupied site stays occupied
  have hstay : ∀ i {a b : ℝ}, 0 ≤ a → a ≤ b → 0 < X a i → 0 < X b i := by
    intro i a b ha hab hpos
    have h1 := le_of_hasDeriv (f := fun t => X t i * Real.exp (L * t)) ha hab
      (fun t ht => (hXd i t ht).fun_mul
        (((hasDerivAt_id t).const_mul L).exp.hasDerivWithinAt))
      (fun t ht => by
        have ht0 := ha.trans ht.1
        have h2 : flux rates (X t) i ≤ L * X t i := by
          have h3 := (hXc t ht0).1 i
          have h4 := (hXc t ht0).1 (i + 1)
          have h5 : rates i * X t i ≤ L * X t i := mul_le_mul_of_nonneg_right (hL i) h3
          refine le_trans ?_ h5
          exact mul_le_of_le_one_right (mul_nonneg (hr i).le h3) (by
            simp only [Pi.zero_apply] at h4; linarith)
        have h3 := hf0 (i - 1) t ht0
        have h4 := Real.exp_pos (L * t)
        simp only [vectorField, id]
        nlinarith)
    have h2 := mul_pos hpos (Real.exp_pos (L * a))
    exact pos_of_mul_pos_left (h2.trans_le h1) (Real.exp_pos _).le
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : Fin n => (0 : ℝ)) (g := fun i => X 0 i) (by simpa using h0)
  have h1 : ∀ i, ∃ T, 0 ≤ T ∧ 0 < X T i := by
    refine forall_of_succ (fun i hi => ?_) ⟨0, le_rfl, hi₀⟩
    obtain ⟨T, hT, hpos⟩ := hi
    by_contra hcon
    push Not at hcon
    have h2 : ∀ t, 0 ≤ t → X t (i + 1) = 0 := fun t ht =>
      le_antisymm (hcon t ht) ((hXc t ht).1 _)
    have h3 : HasDerivWithinAt (fun t => X t (i + 1)) 0 (Ici 0) T :=
      (hasDerivWithinAt_const T (Ici 0) (0 : ℝ)).congr (fun t ht => h2 t ht) (h2 T hT)
    have h4 := (uniqueDiffOn_Ici (0 : ℝ) T hT).eq_deriv _ (hXd (i + 1) T hT) h3
    simp only [vectorField, flux, add_sub_cancel_right, h2 T hT] at h4
    have := mul_pos (hr i) hpos
    linarith
  choose T hT0 hT using h1
  refine ⟨∑ i, T i, Finset.sum_nonneg fun i _ => hT0 i, fun i => ?_⟩
  exact hstay i (hT0 i) (Finset.single_le_sum (fun i _ => hT0 i) (Finset.mem_univ i)) (hT i)

/-- Let the rates be positive and `s ∈ [0, n]`. A solution in the unit cube with the total occupancy
`s` converges to the equilibrium `e s`. -/
private theorem tendsto_curve (hr : ∀ i, 0 < rates i) (he : Curve rates e)
    (hX : IsIntegralCurveOn X (fun _ => vectorField rates) (Ici 0))
    (hXc : ∀ t, 0 ≤ t → X t ∈ Icc 0 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) n) (h0 : ∑ i, X 0 i = s) :
    Tendsto X atTop (𝓝 (e s)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hsum : ∀ t, 0 ≤ t → ∑ i, X t i = s := fun t ht => (sum_eq_initial hX ht).trans h0
  rcases hs.1.eq_or_lt with rfl | hs0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [he.at_zero]
    exact funext fun i => ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hXc t ht).1 i).1
      (hsum t ht) i (Finset.mem_univ i)).symm
  -- an equilibrium below the solution
  obtain ⟨T, hT, hpos⟩ := eventually_pos hr hX hXc (h0 ▸ hs0)
  obtain ⟨σ₀, hσ0, hσs, hσT⟩ : ∃ σ₀, 0 < σ₀ ∧ σ₀ ≤ s ∧ e σ₀ ≤ X T := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (X T)
      ⟨0, Finset.mem_univ 0⟩
    refine ⟨min (X T i₀) s, lt_min (hpos i₀) hs0, min_le_right _ _, fun i => ?_⟩
    have h1 := he.sub_le hr (lt_min (hpos i₀) hs0).le i
    rw [he.at_zero, Pi.zero_apply, sub_zero, sub_zero] at h1
    exact (h1.trans (min_le_left _ _)).trans (hi₀ i (Finset.mem_univ i))
  obtain ⟨L, hL⟩ : ∃ L, ∀ i, rates i ≤ L := by
    obtain ⟨L, hL⟩ := (Set.finite_range rates).bddAbove
    exact ⟨L, fun i => hL ⟨i, rfl⟩⟩
  have hL0 : 0 < L := (hr 0).trans_le (hL 0)
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ i, c ≤ rates i * e σ₀ i := by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
      (fun i => rates i * e σ₀ i) ⟨0, Finset.mem_univ 0⟩
    have h1 : 0 < rates i₀ * e σ₀ i₀ := mul_pos (hr i₀) (((he.mem 0).1 i₀).trans_lt
      (he.lt hr ⟨le_rfl, hn.le⟩ ⟨hσ0.le, hσs.trans hs.2⟩ hσ0 i₀))
    exact ⟨min (rates i₀ * e σ₀ i₀) 1, lt_min h1 one_pos, min_le_right _ _, fun i =>
      (min_le_left _ _).trans (hi₀ i (Finset.mem_univ i))⟩
  set κ := Real.exp (-(2 * L)) * (c / n) ^ n / n with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have h1 : Real.exp (-(2 * L)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
    have h2 : (c / n) ^ n ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hn).2 (hc1.trans hn1))
    rw [hκ, div_le_one hn]
    exact ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)).trans hn1
  -- if `X` is above `e σ` at a time `t ≥ T`, then it is above `e (σ + κ * (s - σ))` at the time
  -- `t + 1`
  have hstep : ∀ σ t, σ₀ ≤ σ → σ ≤ s → T ≤ t → e σ ≤ X t →
      e (σ + κ * (s - σ)) ≤ X (t + 1) := by
    intro σ t h1 h2 h3 h4 i
    have ht0 : 0 ≤ t := hT.trans h3
    have hcmp : ∀ i, ∀ t', t ≤ t' → 0 ≤ X t' i - e σ i := fun i t' ht' =>
      sub_nonneg.2 (comparison hr he hX hXc ht0 ht' h4 i)
    have hp : ∀ j, Real.exp (-(2 * L)) * (c / n) ^ n * (X t j - e σ j) ≤
        X (t + 1) i - e σ i := fun j => by
      refine push (w := fun t i => X t i - e σ i) ht0 hc0 hc1
        (fun i t ht => hasDeriv_sub he hX σ i ht) hcmp (fun i t' ht' => ?_) i j
      have hXt := hXc t' (ht0.trans ht')
      have h5 : 0 ≤ rates (i - 1) * (1 - X t' i) * (X t' (i - 1) - e σ (i - 1)) :=
        mul_nonneg (mul_nonneg (hr _).le (sub_nonneg.2 (hXt.2 i))) (hcmp _ t' ht')
      have h6 : c * (X t' (i + 1) - e σ (i + 1)) ≤
          rates i * e σ i * (X t' (i + 1) - e σ (i + 1)) :=
        mul_le_mul_of_nonneg_right ((hc i).trans
          (mul_le_mul_of_nonneg_left (he.mono hr h1 i) (hr i).le)) (hcmp _ t' ht')
      have h7 : rates (i - 1) * e σ (i - 1) + rates i * (1 - X t' (i + 1)) ≤ 2 * L := by
        have h8 := (mul_le_of_le_one_right (hr (i - 1)).le ((he.mem σ).2 (i - 1))).trans (hL _)
        have h9 := (mul_le_of_le_one_right (hr i).le (show 1 - X t' (i + 1) ≤ 1 by
          have := hXt.1 (i + 1)
          simp only [Pi.zero_apply] at this
          linarith)).trans (hL i)
        linarith
      have h8 := mul_le_mul_of_nonneg_right h7 (hcmp i t' ht')
      linarith
    have h5 : Real.exp (-(2 * L)) * (c / n) ^ n * (s - σ) ≤ n * (X (t + 1) i - e σ i) := by
      have h6 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hp j
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum t ht0,
        he.sum σ ⟨hσ0.le.trans h1, h2.trans hs.2⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h6
      exact h6
    have h6 : κ * (s - σ) ≤ X (t + 1) i - e σ i := by
      rw [hκ, div_mul_eq_mul_div, div_le_iff₀ hn]
      linarith
    have h7 := he.sub_le hr (le_add_of_nonneg_right (mul_nonneg hκ0.le (sub_nonneg.2 h2))) i
      (s := σ) (t := σ + κ * (s - σ))
    linarith
  have hiter : ∀ k : ℕ, e (s - (1 - κ) ^ k * (s - σ₀)) ≤ X (T + k) := by
    intro k
    induction k with
    | zero => simpa using hσT
    | succ k ih =>
      have h1 : 0 ≤ (1 - κ) ^ k := pow_nonneg (sub_nonneg.2 hκ1) k
      have h2 : (1 - κ) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.2 hκ1) (by linarith)
      have h3 := hstep _ (T + k) (by nlinarith) (by nlinarith) (by simp) ih
      have h4 : s - (1 - κ) ^ k * (s - σ₀) + κ * (s - (s - (1 - κ) ^ k * (s - σ₀))) =
          s - (1 - κ) ^ (k + 1) * (s - σ₀) := by
        rw [pow_succ]
        ring
      rw [h4] at h3
      push_cast
      rwa [← add_assoc]
  have hlow : ∀ (k : ℕ) t, T + k ≤ t → ∀ i, e s i - (1 - κ) ^ k * (s - σ₀) ≤ X t i := by
    intro k t ht i
    have h1 := comparison hr he hX hXc (by positivity) ht (hiter k) i
    have h2 : 0 ≤ (1 - κ) ^ k * (s - σ₀) :=
      mul_nonneg (pow_nonneg (sub_nonneg.2 hκ1) k) (sub_nonneg.2 hσs)
    have h3 := he.sub_le hr (sub_le_self s h2) i
    linarith
  have hlim : Tendsto (fun k : ℕ => (n : ℝ) * ((1 - κ) ^ k * (s - σ₀))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hκ1)
      (by linarith : 1 - κ < 1)).mul_const (s - σ₀)
    simpa using h1.const_mul (n : ℝ)
  refine tendsto_pi_nhds.2 fun i => Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨T + k, fun t ht => ?_⟩
  have hη : 0 ≤ (1 - κ) ^ k * (s - σ₀) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 hκ1) k) (sub_nonneg.2 hσs)
  set η := (1 - κ) ^ k * (s - σ₀)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 := hlow k t ht
  have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ T + k).trans ht
  have h2 : X t i - e s i + η ≤ ∑ j, (X t j - e s j + η) :=
    Finset.single_le_sum (f := fun j => X t j - e s j + η)
      (fun j _ => by linarith [h1 j]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum t ht0, he.sum s hs, sub_self, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith [h1 i]
  · linarith

end Ring

/-- For $n \ge 2$ sites with positive rates, the ring has exactly one equilibrium $e(s)$
in the unit cube at each total occupancy $s \in [0,n]$. Its edge fluxes all equal $R(s)$.
Every forward solution in the cube starting with total occupancy $s$ retains that total
and converges to $e(s)$. Time derivatives at zero are taken from the right.

For Lebesgue-almost every $s \in [0,n]$, $R$ has a derivative whose sign is that of
$\prod_i(1-e_i(s)) - \prod_i e_i(s)$. There is a unique maximizer $s^*$ on $[0,n]$,
and it lies in $(0,n)$. At $s^*$ the two products agree and
$R(s^*)^n = (\prod_i \lambda_i)(\prod_i e_i(s^*))^2$.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (model,
Propositions 5 and 1). -/
theorem optimal_total_density (n : ℕ) (hn : 2 ≤ n)
    (rates : Fin n → ℝ) (hrates : ∀ i, 0 < rates i) :
    letI : NeZero n := ⟨by omega⟩
    ∃ (e : ℝ → Fin n → ℝ) (R : ℝ → ℝ),
      (∀ s ∈ Icc (0 : ℝ) n,
        e s ∈ Icc 0 1 ∧ (∑ i, e s i) = s ∧ vectorField rates (e s) = 0 ∧
        (∀ y ∈ Icc (0 : Fin n → ℝ) 1, (∑ i, y i) = s → vectorField rates y = 0 →
          y = e s) ∧
        (∀ i, flux rates (e s) i = R s) ∧
        (∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => vectorField rates) (Ici 0) →
          (∀ t ≥ 0, x t ∈ Icc 0 1) → (∑ i, x 0 i) = s →
          (∀ t ≥ 0, (∑ i, x t i) = s) ∧ Tendsto x atTop (𝓝 (e s)))) ∧
      (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) n), ∃ d, HasDerivAt R d s ∧
        Real.sign d = Real.sign ((∏ i, (1 - e s i)) - ∏ i, e s i)) ∧
      ∃ sOpt ∈ Ioo (0 : ℝ) n,
        (∀ s ∈ Icc (0 : ℝ) n, s ≠ sOpt → R s < R sOpt) ∧
        (∏ i, e sOpt i) = (∏ i, (1 - e sOpt i)) ∧
        R sOpt ^ n = (∏ i, rates i) * (∏ i, e sOpt i) ^ 2 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ := exists_curve hrates
  obtain ⟨sOpt, hsOpt, hmax, hbal⟩ := he.exists_max hrates
  refine ⟨e, Curve.top rates e, fun s hs => ⟨he.mem s, he.sum s hs, he.eq s,
    fun y hy h1 h2 => he.unique hrates hs hy h1 h2, he.flux_top s, fun X hX hXc h0 =>
      ⟨fun t ht => (sum_eq_initial hX ht).trans h0, tendsto_curve hrates he hX hXc hs h0⟩⟩,
    he.ae_slope hrates, sOpt, hsOpt, hmax, hbal, pow_eq_of_balance (he.flux_top sOpt) hbal⟩

end Biology.RibosomeFlowRing
