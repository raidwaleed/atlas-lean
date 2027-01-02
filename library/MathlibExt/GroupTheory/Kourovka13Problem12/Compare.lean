/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Transport
import MathlibExt.GroupTheory.Kourovka13Problem12.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Comparing weighted orbit counts through an injective kernel
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction ContinuousLinearMap

variable {X Y : Type*}

/- Square-summable real functions. -/
private abbrev L (X : Type*) := lp (fun _ : X => ℝ) 2

private theorem two_pos : 0 < (2 : ENNReal).toReal := by norm_num

/- The Schur test for a kernel with finite rows and columns. -/
private theorem exists_operator (F : X → Y → ℝ) (h₂ : ∀ y, (fun x => F x y).support.Finite)
    (R S : ℝ) (hR : ∀ y, ∑ᶠ x, |F x y| ≤ R) (hS : ∀ x, ∀ s : Finset Y, ∑ y ∈ s, |F x y| ≤ S)
    (h0 : 0 ≤ R) (h1 : R * S ≤ 1) :
    ∃ Φ : L X →L[ℝ] L Y, ‖Φ‖ ≤ 1 ∧ ∀ f y, Φ f y = ∑ᶠ x, F x y * f x := by
  classical
  let N (y : Y) := (h₂ y).toFinset
  have hN (y : Y) (f : X → ℝ) : ∑ᶠ x, F x y * f x = ∑ x ∈ N y, F x y * f x :=
    finsum_eq_sum_of_support_subset _ fun x hx => by
      simp only [N, Set.Finite.coe_toFinset, Function.mem_support]
      exact left_ne_zero_of_mul hx
  have hN' (y : Y) : ∑ᶠ x, |F x y| = ∑ x ∈ N y, |F x y| :=
    finsum_eq_sum_of_support_subset _ fun x hx => by
      simp only [N, Set.Finite.coe_toFinset, Function.mem_support]
      exact abs_ne_zero.mp hx
  have bound (f : L X) (s : Finset Y) : ∑ y ∈ s, ‖∑ᶠ x, F x y * f x‖ ^ (2 : ENNReal).toReal ≤
      ‖f‖ ^ (2 : ENNReal).toReal := by
    have hf := lp.sum_rpow_le_norm_rpow two_pos f (s.biUnion N)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at hf ⊢
    have h (y : Y) : (∑ᶠ x, F x y * f x) ^ 2 ≤ R * ∑ x ∈ N y, |F x y| * f x ^ 2 := by
      rw [hN]
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (N y) (f := fun x => |F x y|)
        (g := fun x => |F x y| * f x ^ 2) (fun _ _ => abs_nonneg _)
        (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun x _ => ?_).trans ?_
      · rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
      · refine mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        rw [← hN']; exact hR y
    have h' (y) (hy : y ∈ s) : ∑ x ∈ N y, |F x y| * f x ^ 2 =
        ∑ x ∈ s.biUnion N, |F x y| * f x ^ 2 := by
      refine Finset.sum_subset (Finset.subset_biUnion_of_mem N hy) fun x _ hx => ?_
      have : F x y = 0 := by simpa [N] using hx
      rw [this, abs_zero, zero_mul]
    calc ∑ y ∈ s, (∑ᶠ x, F x y * f x) ^ 2
        ≤ ∑ y ∈ s, R * ∑ x ∈ s.biUnion N, |F x y| * f x ^ 2 :=
          Finset.sum_le_sum fun y hy => (h y).trans_eq (by rw [h' y hy])
      _ = R * ∑ x ∈ s.biUnion N, (∑ y ∈ s, |F x y|) * f x ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [Finset.sum_mul]
      _ ≤ R * ∑ x ∈ s.biUnion N, S * f x ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) h0
          exact mul_le_mul_of_nonneg_right (hS x s) (sq_nonneg _)
      _ = (R * S) * ∑ x ∈ s.biUnion N, f x ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
      _ ≤ 1 * ∑ x ∈ s.biUnion N, f x ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ‖f‖ ^ 2 := by rw [one_mul]; exact hf
  let T : L X →ₗ[ℝ] L Y :=
    { toFun f := ⟨fun y => ∑ᶠ x, F x y * f x, memℓp_gen' (bound f)⟩
      map_add' f g := by
        ext y
        change ∑ᶠ x, F x y * (f x + g x) = ∑ᶠ x, F x y * f x + ∑ᶠ x, F x y * g x
        rw [hN, hN y (fun x => f x), hN y (fun x => g x), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
      map_smul' c f := by
        ext y
        change ∑ᶠ x, F x y * (c * f x) = c * ∑ᶠ x, F x y * f x
        rw [hN, hN y (fun x => f x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  refine ⟨T.mkContinuous 1 fun f => ?_, T.mkContinuous_norm_le zero_le_one _, fun f y => rfl⟩
  rw [one_mul]
  exact lp.norm_le_of_forall_sum_le two_pos (norm_nonneg _) (bound f)

private theorem single_right [DecidableEq X] (f : L X) (x : X) :
    inner ℝ f (lp.single 2 x (1 : ℝ)) = f x := by
  rw [lp.inner_single_right]; simp

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y]

private theorem weight_le_aux [Finite (orbitRel.Quotient G X)] [∀ x : X, Finite (stabilizer G x)]
    [Finite (orbitRel.Quotient G Y)] [∀ y : Y, Finite (stabilizer G y)]
    (F : X → Y → ℝ) (hF : ∀ (g : G) x y, F (g • x) (g • y) = F x y)
    (h₁ : ∀ x, (F x).support.Finite) (h₂ : ∀ y, (fun x => F x y).support.Finite)
    (Φ : L X →L[ℝ] L Y) (hn : ‖Φ‖ ≤ 1) (hΦ : ∀ f y, Φ f y = ∑ᶠ x, F x y * f x)
    (hinj : ∀ f : X → ℝ, (∀ ε > 0, {x | ε ≤ |f x|}.Finite) →
      (∀ y, ∑ᶠ x, F x y * f x = 0) → f = 0) :
    weight G X ≤ weight G Y := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let _ := Fintype.ofFinite (orbitRel.Quotient G Y)
  let a (x : X) : L X := lp.single 2 x (1 : ℝ)
  let b (y : Y) : L Y := lp.single 2 y (1 : ℝ)
  have ha (x) (y) : Φ (a x) y = F x y := by
    rw [hΦ, finsum_eq_single _ x]
    · simp [a]
    · intro z hz
      simp [a, hz]
  have hadj (h : L Y) (x : X) : adjoint Φ h x = ∑ᶠ y, F x y * h y := by
    rw [← single_right, adjoint_inner_left, lp.inner_eq_tsum,
      ← tsum_eq_finsum (L := SummationFilter.unconditional Y)]
    · refine tsum_congr fun y => ?_
      change inner ℝ (h y) (Φ (a x) y) = _
      rw [ha]; rfl
    · exact (h₁ x).subset fun y hy => left_ne_zero_of_mul hy
  have hb (x) (y) : adjoint Φ (b y) x = F x y := by
    rw [hadj, finsum_eq_single _ y]
    · simp [b]
    · intro z hz
      simp [b, hz]
  let U := (1 : L X →L[ℝ] L X) - adjoint Φ ∘L Φ
  let V := (1 : L Y →L[ℝ] L Y) - Φ ∘L adjoint Φ
  have swap (n : ℕ) (f : L X) : Φ (U^[n] f) = V^[n] (Φ f) := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      congr 1
      change Φ (f - adjoint Φ (Φ f)) = Φ f - Φ (adjoint Φ (Φ f))
      rw [map_sub]
  let M (n : ℕ) (x : X) (y : Y) := (V^[n] (Φ (a x))) y
  have hM (n : ℕ) (g : G) (x y) : M n (g • x) (g • y) = M n x y := by
    induction n generalizing x y with
    | zero => change Φ (a (g • x)) (g • y) = Φ (a x) y; rw [ha, ha, hF]
    | succ n ih =>
      have step (x y) : M (n + 1) x y = M n x y - ∑ᶠ z, F z y * ∑ᶠ w, F z w * M n x w := by
        change (V^[n + 1] (Φ (a x))) y = _
        rw [Function.iterate_succ_apply']
        change M n x y - Φ (adjoint Φ (V^[n] (Φ (a x)))) y = _
        rw [hΦ]
        simp_rw [hadj]
        rfl
      rw [step, step, ih, ← finsum_comp_equiv (MulAction.toPerm g)]
      congr 1
      refine finsum_congr fun z => ?_
      rw [MulAction.toPerm_apply, hF, ← finsum_comp_equiv (MulAction.toPerm g)]
      congr 1
      refine finsum_congr fun w => ?_
      rw [MulAction.toPerm_apply, hF, ih]
  have hU (n : ℕ) (x : X) : (U^[n + 1] (a x)) x = (U^[n] (a x)) x - ∑ᶠ y, F x y * M n x y := by
    rw [Function.iterate_succ_apply']
    change (U^[n] (a x)) x - adjoint Φ (Φ (U^[n] (a x))) x = _
    rw [hadj, swap]
  have hV (n : ℕ) (y : Y) : (V^[n + 1] (b y)) y = (V^[n] (b y)) y - ∑ᶠ x, F x y * M n x y := by
    have hp : ⇑(V ^ n) = V^[n] := FunLike.coe_pow_eq_iterate V n
    let W := (V ^ n) ∘L Φ
    rw [Function.iterate_succ_apply, ← hp]
    change (V ^ n) (b y - Φ (adjoint Φ (b y))) y = _
    rw [map_sub]
    change (V ^ n) (b y) y - W (adjoint Φ (b y)) y = _
    congr 1
    rw [← single_right, ← adjoint_inner_right, lp.inner_eq_tsum,
      ← tsum_eq_finsum (L := SummationFilter.unconditional X)]
    · refine tsum_congr fun x => ?_
      have h : adjoint W (lp.single 2 y (1 : ℝ)) x = M n x y := by
        rw [← single_right, adjoint_inner_left, real_inner_comm, single_right]
        change (V ^ n) (Φ (a x)) y = _
        rw [hp]
      rw [hb, h]
      exact mul_comm _ _
    · exact (h₂ y).subset fun x hx => left_ne_zero_of_mul hx
  have one (x : X) : inner ℝ (a x) (a x) = 1 := by rw [single_right]; simp [a]
  have one' (y : Y) : inner ℝ (b y) (b y) = 1 := by rw [single_right]; simp [b]
  have main := trace_le (fun ω : orbitRel.Quotient G X => a ω.out)
    (fun ω => (Nat.card (stabilizer G ω.out) : ℝ)⁻¹)
    (fun ω : orbitRel.Quotient G Y => b ω.out) (fun ω => (Nat.card (stabilizer G ω.out) : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) Φ hn ?_ ?_
  · simp only [one, one', mul_one] at main
    rwa [weight, weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  · intro f hf
    have h := hinj f ?_ ?_
    · exact lp.ext h
    · intro ε hε
      have hs := ((lp.memℓp f).summable two_pos).tendsto_cofinite_zero
      have he := hs.eventually_lt_const (show (0 : ℝ) < ε ^ 2 by positivity)
      rw [Filter.eventually_cofinite] at he
      refine he.subset fun x hx => ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, not_lt,
        Set.mem_ofPred_eq]
      exact pow_le_pow_left₀ hε.le hx 2
    · intro y
      rw [← hΦ, hf]; rfl
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have tr := transport (G := G) (fun x y => F x y * M n x y)
        (fun g x y => by rw [hF, hM])
        (fun x => (h₁ x).subset fun y hy => left_ne_zero_of_mul hy)
        (fun y => (h₂ y).subset fun x hx => left_ne_zero_of_mul hx)
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at tr
      have s₁ : ∑ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
          inner ℝ (U^[n + 1] (a ω.out)) (a ω.out) =
          ∑ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
            inner ℝ (U^[n] (a ω.out)) (a ω.out) -
          ∑ ω : orbitRel.Quotient G X, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
            ∑ᶠ y, F ω.out y * M n ω.out y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [single_right, single_right, hU, mul_sub]
      have s₂ : ∑ ω : orbitRel.Quotient G Y, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
          inner ℝ (V^[n + 1] (b ω.out)) (b ω.out) =
          ∑ ω : orbitRel.Quotient G Y, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
            inner ℝ (V^[n] (b ω.out)) (b ω.out) -
          ∑ ω : orbitRel.Quotient G Y, (Nat.card (stabilizer G ω.out) : ℝ)⁻¹ *
            ∑ᶠ x, F x ω.out * M n x ω.out := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [single_right, single_right, hV, mul_sub]
      linarith

private theorem bounded_of_invariant [Finite (orbitRel.Quotient G X)] (r : X → ℝ)
    (hr : ∀ (g : G) x, r (g • x) = r x) : ∃ R, ∀ x, r x ≤ R := by
  obtain ⟨R, hR⟩ := (Set.finite_range (fun ω : orbitRel.Quotient G X => r ω.out)).bddAbove
  refine ⟨R, fun x => ?_⟩
  obtain ⟨g, hg⟩ : orbitRel G X (Quotient.mk'' x : orbitRel.Quotient G X).out x :=
    Quotient.exact (Quotient.out_eq _)
  have h : r (Quotient.mk'' x : orbitRel.Quotient G X).out = r x := by rw [← hg]; exact hr g x
  exact h ▸ hR ⟨_, rfl⟩

/- Between sets with finitely many orbits and finite stabilizers, weighted orbit counts can only
grow along an invariant kernel with finite rows and columns which is injective on functions tending
to zero. -/
theorem weight_le [Finite (orbitRel.Quotient G X)] [∀ x : X, Finite (stabilizer G x)]
    [Finite (orbitRel.Quotient G Y)] [∀ y : Y, Finite (stabilizer G y)]
    (F : X → Y → ℝ) (hF : ∀ (g : G) x y, F (g • x) (g • y) = F x y)
    (h₁ : ∀ x, (F x).support.Finite) (h₂ : ∀ y, (fun x => F x y).support.Finite)
    (hinj : ∀ f : X → ℝ, (∀ ε > 0, {x | ε ≤ |f x|}.Finite) →
      (∀ y, ∑ᶠ x, F x y * f x = 0) → f = 0) :
    weight G X ≤ weight G Y := by
  classical
  have h₁' (x : X) : (Function.support fun y => |F x y|).Finite :=
    (h₁ x).subset fun y hy => abs_ne_zero.mp hy
  obtain ⟨R, hR⟩ := bounded_of_invariant (G := G) (fun y => ∑ᶠ x, |F x y|) (fun g y => by
    rw [← finsum_comp_equiv (MulAction.toPerm g)]
    exact finsum_congr fun x => by rw [MulAction.toPerm_apply, hF])
  obtain ⟨S, hS⟩ := bounded_of_invariant (G := G) (fun x => ∑ᶠ y, |F x y|) (fun g x => by
    rw [← finsum_comp_equiv (MulAction.toPerm g)]
    exact finsum_congr fun y => by rw [MulAction.toPerm_apply, hF])
  let K := max (max R S) 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  let F' (x : X) (y : Y) := K⁻¹ * F x y
  have hF' (x : X) (y : Y) : |F' x y| = K⁻¹ * |F x y| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK)]
  have h₂' (y : Y) : (fun x => F' x y).support.Finite :=
    (h₂ y).subset fun x hx => right_ne_zero_of_mul hx
  have hr (y : Y) : ∑ᶠ x, |F' x y| ≤ 1 := by
    simp_rw [hF']
    rw [← mul_finsum, inv_mul_le_one₀ hK]
    exact (hR y).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hs (x : X) (s : Finset Y) : ∑ y ∈ s, |F' x y| ≤ 1 := by
    simp_rw [hF']
    rw [← Finset.mul_sum, inv_mul_le_one₀ hK]
    refine le_trans ?_ ((hS x).trans ((le_max_right _ _).trans (le_max_left _ _)))
    rw [finsum_eq_sum_of_support_subset (s := (h₁' x).toFinset ∪ s) _
      (fun y hy => by simp only [Finset.coe_union]; left; simpa using hy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun _ _ _ => abs_nonneg _
  obtain ⟨Φ, hn, hΦ⟩ := exists_operator F' h₂' 1 1 hr hs zero_le_one (by norm_num)
  refine weight_le_aux (G := G) F' (fun g x y => by rw [show F' _ _ = K⁻¹ * F _ _ from rfl, hF])
    (fun x => (h₁ x).subset fun y hy => right_ne_zero_of_mul hy) h₂' Φ hn hΦ
    fun f hf h => hinj f hf fun y => ?_
  have := h y
  simp_rw [F', mul_assoc] at this
  rw [← mul_finsum] at this
  exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hK.ne')

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
