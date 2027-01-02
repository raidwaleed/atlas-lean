/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.CuspData
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.CKMRVInterpolation.Internal.GrowthRecursion
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Homogeneous
import MathlibExt.Analysis.CKMRVInterpolation.Internal.SingularPart
import MathlibExt.Analysis.CKMRVInterpolation.Internal.StripContour
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Uniqueness

/-!
# Solutions of moderate growth

Let `(k, n₀)` be `(4, 1)` or `(12, 2)`, and let the right-hand sides of the functional equations
form a moderate family of holomorphic functions compatible with the inversion. The holomorphic
solutions given by the Bergman projection are corrected by homogeneous solutions. The conditions at
the cusp are linear and as many as the dimension of the space of explicit homogeneous solutions; by
uniqueness they are independent on this space, so they can be met there. The result is a moderate
family of holomorphic solutions whose periodic parts have no Fourier coefficients below `n₀`.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

public section

/-! ### Auxiliary statements -/

private lemma exists_linear_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (f : V →ₗ[ℂ] W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap f‖, norm_nonneg _,
    fun x ↦ (LinearMap.toContinuousLinearMap f).le_opNorm x⟩

private lemma umod_linear {ι : Type*} {d : ℕ} (L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ))
    (hL : ∀ x, UMod (fun _ : Unit ↦ L x)) {x : ι → Fin d → ℂ} {B : ℝ} (hx : ∀ i, ‖x i‖ ≤ B) :
    UMod fun i ↦ L (x i) := by
  have h1 : (fun i ↦ L (x i)) = fun i z ↦
      ∑ j : Fin d, x i j * L (fun l ↦ if j = l then 1 else 0) z := by
    funext i z
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ L (x i)]
    simp [Finset.sum_apply]
  rw [h1]
  refine UMod.sum _ fun j _ ↦ ?_
  exact (UMod.const_bdd (B := B) fun i ↦ (norm_le_pi_norm (x i) j).trans (hx i)).mul
    ((hL _).reindex fun _ ↦ ())

private lemma hol_linear {d : ℕ} (L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ)) (x y : Fin d → ℂ) (a : ℂ) :
    (L (x + y) = fun z ↦ L x z + L y z) ∧ (L (a • x) = fun z ↦ a * L x z) := by
  constructor
  · rw [map_add]; rfl
  · rw [map_smul]; rfl

private lemma solAt_div {k N : ℕ} {ε : ℂ} {G : ℍ → ℂ} {z : ℍ}
    (h : SolAt (k + 12 * N) ε (fun _ ↦ 0) G z) :
    SolAt k ε (fun _ ↦ 0) (fun z ↦ G z / ModularForm.discriminant z ^ N) z := by
  have h1 : ModularForm.discriminant z ^ N ≠ 0 :=
    pow_ne_zero N (ModularForm.discriminant_ne_zero z)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  constructor
  · simp only [discriminant_T_smul]
    have := h.shift
    field_simp
    linear_combination this
  · simp only [discriminant_S_smul]
    rw [h.inv, pow_add, mul_pow, ← pow_mul]
    field_simp
    ring

private lemma SolAt.sub_hom {k : ℕ} {ε : ℂ} {g F G : ℍ → ℂ} {z : ℍ} (h : SolAt k ε g F z)
    (h' : SolAt k ε (fun _ ↦ 0) G z) : SolAt k ε g (fun z ↦ F z - G z) z :=
  ⟨by linear_combination h.shift - h'.shift, by rw [h.inv, h'.inv]; ring⟩

private lemma third_div_sub (k N : ℕ) (F G : ℍ → ℂ) (z : ℍ) :
    third k (fun z ↦ (F z - G z) / ModularForm.discriminant z ^ N) z =
      third k (fun z ↦ F z / ModularForm.discriminant z ^ N) z -
        third k (fun z ↦ G z / ModularForm.discriminant z ^ N) z := by
  simp only [third]; ring

private lemma perHol_parts {G : ℍ → ℂ} (hG : Hol G) (hU : UMod fun _ : Unit ↦ G)
    (hs : ∀ z, G (T • T • z) - 2 * G (T • z) + G z = 0) : PerHol (gr G) ∧ PerHol (ct G) :=
  ⟨hU.gr.perHol (fun _ ↦ hG.gr) (fun _ ↦ gr_T_smul hs) (),
    hU.ct.perHol (fun _ ↦ hG.ct) (fun _ ↦ ct_T_smul hs) ()⟩

/-! ### The linear conditions at the cusp -/

-- The exponents of the parity of `ε`.
private noncomputable def idx (ε : ℂ) (n : ℕ) : ℕ :=
  open Classical in if ε = 1 then 2 * (n + 1) else 2 * n + 1

private lemma idx_mem {ε : ℂ} {N n : ℕ} (hn : n < N) : idx ε n ∈ Finset.Icc 1 (2 * N) := by
  rw [idx, Finset.mem_Icc]; split_ifs <;> omega

private lemma exists_idx {ε : ℂ} {N j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * N))
    (hp : (-1 : ℂ) ^ j = ε) : ∃ n < N, idx ε n = j := by
  rw [Finset.mem_Icc] at hj
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_one_pow] at hp
    obtain ⟨n, hn⟩ := h
    exact ⟨n - 1, by omega, by rw [idx, ite_eq_left hp.symm]; omega⟩
  · rw [h.neg_one_pow] at hp
    obtain ⟨n, hn⟩ := h
    refine ⟨n, by omega, ?_⟩
    rw [idx, ite_eq_right]
    · omega
    · rw [← hp]; norm_num

section Conditions

variable {k n₀ N : ℕ} {ε : ℂ}

-- The third function of the homogeneous solution `G / Δ ^ N`.
private noncomputable def thirdQ (k N : ℕ) (G : ℍ → ℂ) : ℍ → ℂ :=
  third k (fun z ↦ G z / ModularForm.discriminant z ^ N)

-- Let `G` be a holomorphic moderate solution of the homogeneous functional equations of weight
-- `k + 12 N` such that the Fourier coefficients of both its periodic parts vanish below `N + n₀`.
-- Then the third function `thirdQ k N G` of `G / Δ ^ N` has a singular part, and `G` is zero if the
-- coefficients of this singular part with `(-1) ^ j = ε` vanish.
private lemma exists_sing_of_hom (hk : IsPair k n₀) (hε : ε ^ 2 = 1) {G : ℍ → ℂ} (hG : Hol G)
    (hU : UMod fun _ : Unit ↦ G) (hs : ∀ z, SolAt (k + 12 * N) ε (fun _ ↦ 0) G z)
    (hv : ∀ n < N + n₀, qc n (gr G) = 0 ∧ qc n (ct G) = 0) :
    ∃ c : ℕ → ℂ, HasSing (2 * N) (thirdQ k N G) c ∧
      ((∀ n < N, c (idx ε n) = 0) → G = 0) := by
  have hg : UMod fun (_ : Unit) (_ : ℍ) ↦ (0 : ℂ) := UMod.const 0
  obtain ⟨A, hA, m, h⟩ := exists_cusp_bound hk.even hε (fun _ : Unit ↦ hG) hU hg
    (fun _ z ↦ solAt_div (hs z)) (fun _ ↦ hv)
  have hhol : Hol (thirdQ k N G) :=
    (hG.div (hol_discriminant.pow N) fun z ↦
      pow_ne_zero N (ModularForm.discriminant_ne_zero z)).third k
  obtain ⟨B, hB, m', c, -, hc⟩ := exists_singular_part (U := fun _ : Unit ↦ thirdQ k N G)
    (fun _ ↦ hhol) hA (fun i z hz ↦ (h i z hz).2.2.1) (fun i z hz ↦ (h i z hz).2.2.2.2)
  have hsing : HasSing (2 * N) (thirdQ k N G) (c ()) := ⟨B, m', fun z hz hy ↦ hc () z hz hy⟩
  refine ⟨c (), hsing, fun h0 ↦ ?_⟩
  -- all coefficients vanish
  have hall : ∀ j ∈ Finset.Icc 1 (2 * N), c () j = 0 := by
    intro j hj
    by_cases hp : (-1 : ℂ) ^ j = ε
    · obtain ⟨n, hn, rfl⟩ := exists_idx hj hp
      exact h0 n hn
    · exact hsing.parity (ε := ε) (B := A) (m := m)
        (fun z hz ↦ (h () z (by linarith)).2.2.2.1) j hj hp
  have hzero := eq_zero_of_decay hk hε (F := fun z ↦ G z / ModularForm.discriminant z ^ N)
    (hG.div (hol_discriminant.pow N) fun z ↦
      pow_ne_zero N (ModularForm.discriminant_ne_zero z)) (fun z ↦ solAt_div (hs z))
    (A := A + B) (m := m + m') fun z hy ↦ ?_
  · funext z
    have := hzero z
    rw [div_eq_zero_iff] at this
    exact this.resolve_right (pow_ne_zero N (ModularForm.discriminant_ne_zero z))
  · obtain ⟨h1, h2, -, -, -⟩ := h () z (by linarith)
    have hs0 := size_nonneg z
    have h4 : ∑ j ∈ Finset.Icc 1 (2 * N), c () j * Complex.exp (-(π * Complex.I * j * z)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, zero_mul]
    have e1 : A * size z ^ m ≤ (A + B) * size z ^ (m + m') :=
      mul_le_mul (by linarith) (size_pow_le_size_pow z (by omega)) (pow_nonneg (size_nonneg z) _)
        (by linarith)
    have e2 : B * size z ^ m' ≤ (A + B) * size z ^ (m + m') :=
      mul_le_mul (by linarith) (size_pow_le_size_pow z (by omega)) (pow_nonneg (size_nonneg z) _)
        (by linarith)
    refine ⟨h1.trans ?_, h2.trans ?_, fun hz ↦ ?_⟩
    · gcongr
    · gcongr
    · have h3 := hc () z hz hy
      rw [h4, sub_zero] at h3
      exact h3.trans e2

-- The conditions at the cusp can be met by holomorphic moderate solutions of the homogeneous
-- functional equations of weight `k + 12 N`, linearly in the data: first the conditions on the
-- Fourier coefficients of the periodic parts below `N + n₀`, then those on the coefficients with
-- `(-1) ^ j = ε` of the singular part of the third function `thirdQ`.
private lemma exists_corrections (hk : IsPair k n₀) (hε : ε ^ 2 = 1) (N : ℕ) :
    ∃ (d : ℕ) (L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ)),
      (∀ x, Hol (L x) ∧ UMod (fun _ : Unit ↦ L x) ∧
        ∀ z, SolAt (k + 12 * N) ε (fun _ ↦ 0) (L x) z) ∧
      (∃ R₁ : (Fin (N + n₀) → ℂ × ℂ) →ₗ[ℂ] (Fin d → ℂ), ∀ (a : Fin (N + n₀) → ℂ × ℂ)
        (n : Fin (N + n₀)), qc n (gr (L (R₁ a))) = (a n).1 ∧ qc n (ct (L (R₁ a))) = (a n).2) ∧
      ∃ R₂ : (Fin N → ℂ) →ₗ[ℂ] (Fin d → ℂ), ∀ b : Fin N → ℂ,
        (∀ n < N + n₀, qc n (gr (L (R₂ b))) = 0 ∧ qc n (ct (L (R₂ b))) = 0) ∧
        ∃ c, HasSing (2 * N) (thirdQ k N (L (R₂ b))) c ∧ ∀ n : Fin N, c (idx ε n) = b n := by
  obtain ⟨L, hLinj, hL⟩ := exists_homogeneous hk hε N
  have hparts : ∀ x, PerHol (gr (L x)) ∧ PerHol (ct (L x)) := fun x ↦
    perHol_parts (hL x).1 (hL x).2.1 fun z ↦ ((hL x).2.2 z).shift
  -- the first conditions
  let ℓ₁ : (Fin (3 * N + 2 * n₀) → ℂ) →ₗ[ℂ] (Fin (N + n₀) → ℂ × ℂ) :=
    { toFun := fun x n ↦ (qc n (gr (L x)), qc n (ct (L x)))
      map_add' := fun x y ↦ by
        funext n
        rw [(hol_linear L x y 0).1, gr_add, ct_add, (hparts x).1.qc_add (hparts y).1,
          (hparts x).2.qc_add (hparts y).2]
        rfl
      map_smul' := fun a x ↦ by
        funext n
        rw [(hol_linear L x x a).2, gr_const_mul, ct_const_mul, (hparts x).1.qc_const_mul,
          (hparts x).2.qc_const_mul]
        rfl }
  have hker : ∀ x ∈ LinearMap.ker ℓ₁, ∀ n < N + n₀, qc n (gr (L x)) = 0 ∧ qc n (ct (L x)) = 0 := by
    intro x hx n hn
    have h1 := congrFun (LinearMap.mem_ker.mp hx) ⟨n, hn⟩
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  -- the second conditions
  choose c hc hc0 using fun x : LinearMap.ker ℓ₁ ↦
    exists_sing_of_hom hk hε (hL x).1 (hL x).2.1 (hL x).2.2 (hker x x.2)
  let ℓ₂ : LinearMap.ker ℓ₁ →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun x n ↦ c x (idx ε n)
      map_add' := fun x y ↦ by
        funext n
        have h1 : thirdQ k N (L (x + y : LinearMap.ker ℓ₁)) =
            fun z ↦ thirdQ k N (L x) z + thirdQ k N (L y) z := by
          funext z
          rw [show ((x + y : LinearMap.ker ℓ₁) : Fin (3 * N + 2 * n₀) → ℂ) = x + y from rfl,
            (hol_linear L x y 0).1]
          simp only [thirdQ, third]; ring
        have h2 := (hc x).add (hc y)
        rw [← h1] at h2
        exact (hc (x + y)).unique h2 _ (idx_mem n.2)
      map_smul' := fun a x ↦ by
        funext n
        have h1 : thirdQ k N (L (a • x : LinearMap.ker ℓ₁)) = fun z ↦ a * thirdQ k N (L x) z := by
          funext z
          rw [show ((a • x : LinearMap.ker ℓ₁) : Fin (3 * N + 2 * n₀) → ℂ) = a • x from rfl,
            (hol_linear L x x a).2]
          simp only [thirdQ, third]; ring
        have h2 := (hc x).const_mul a
        rw [← h1] at h2
        exact (hc (a • x)).unique h2 _ (idx_mem n.2) }
  have hinj : Function.Injective ℓ₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hc0 x fun n hn ↦ congrFun hx ⟨n, hn⟩
    have h2 : (x : Fin (3 * N + 2 * n₀) → ℂ) = 0 := hLinj (by rw [h1, map_zero])
    exact Subtype.ext h2
  -- the dimensions
  have hrank := LinearMap.finrank_range_add_finrank_ker ℓ₁
  rw [Module.finrank_fin_fun] at hrank
  have hcod : Module.finrank ℂ (Fin (N + n₀) → ℂ × ℂ) = 2 * (N + n₀) := by
    rw [Module.finrank_pi_fintype]; simp; ring
  have hle1 : Module.finrank ℂ (LinearMap.range ℓ₁) ≤ 2 * (N + n₀) :=
    (Submodule.finrank_le _).trans (le_of_eq hcod)
  have hle2 : Module.finrank ℂ (LinearMap.ker ℓ₁) ≤ N := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun] at this
  have hsurj1 : LinearMap.range ℓ₁ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hcod]; omega
  have hsurj2 : LinearMap.range ℓ₂ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]; omega
  obtain ⟨R₁, hR₁⟩ := ℓ₁.exists_rightInverse_of_surjective hsurj1
  obtain ⟨R₂, hR₂⟩ := ℓ₂.exists_rightInverse_of_surjective hsurj2
  refine ⟨_, L, hL, ⟨R₁, fun a n ↦ ?_⟩, (LinearMap.ker ℓ₁).subtype ∘ₗ R₂, fun b ↦ ⟨?_, ?_⟩⟩
  · have h1 := congrFun (LinearMap.congr_fun hR₁ a) n
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · exact hker _ (R₂ b).2
  · refine ⟨c (R₂ b), hc (R₂ b), fun n ↦ ?_⟩
    exact congrFun (LinearMap.congr_fun hR₂ b) n

end Conditions

/-! ### Moderate solutions -/

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)` and `ε ^ 2 = 1`, and let the right-hand sides `g i` form a
-- moderate family of holomorphic functions compatible with the inversion. Then the functional
-- equations have a moderate family of holomorphic solutions whose two periodic parts have no
-- Fourier coefficients below `n₀`.
theorem exists_moderate_solution {ι : Type*} {k n₀ : ℕ} (hk : IsPair k n₀) {ε : ℂ}
    (hε : ε ^ 2 = 1) {g : ι → ℍ → ℂ} (hh : ∀ i, Hol (g i)) (hc : ∀ i, Compat k ε (g i))
    (hg : UMod g) :
    ∃ F : ι → ℍ → ℂ, (∀ i, Hol (F i)) ∧ UMod F ∧ (∀ i z, SolAt k ε (g i) (F i) z) ∧
      ∀ i, ∀ n < n₀, qc n (gr (F i)) = 0 ∧ qc n (ct (F i)) = 0 := by
  obtain ⟨N, Y, hYh, hYU, hYs⟩ := exists_hol_solution hk.even hε hh hc hg
  obtain ⟨d, L, hL, ⟨R₁, hR₁⟩, R₂, hR₂⟩ := exists_corrections hk hε N
  have hΔ : ∀ z, ModularForm.discriminant z ^ N ≠ 0 := fun z ↦
    pow_ne_zero N (ModularForm.discriminant_ne_zero z)
  have hLs : ∀ x z, SolAt k ε (fun _ ↦ 0)
      (fun z ↦ L x z / ModularForm.discriminant z ^ N) z := fun x z ↦ solAt_div ((hL x).2.2 z)
  have hLparts : ∀ x, PerHol (gr (L x)) ∧ PerHol (ct (L x)) := fun x ↦
    perHol_parts (hL x).1 (hL x).2.1 fun z ↦ ((hL x).2.2 z).shift
  have hshift : ∀ {G g : ℍ → ℂ}, (∀ z, SolAt k ε g
      (fun z ↦ G z / ModularForm.discriminant z ^ N) z) →
      ∀ z, G (T • T • z) - 2 * G (T • z) + G z = 0 := by
    intro G g h z
    have h1 := (h z).shift
    simp only [discriminant_T_smul] at h1
    have h2 := hΔ z
    field_simp at h1
    linear_combination h1
  have hYparts : ∀ i, PerHol (gr (Y i)) ∧ PerHol (ct (Y i)) := fun i ↦
    perHol_parts (hYh i) (hYU.reindex fun _ ↦ i) (hshift (hYs i))
  -- the first correction
  obtain ⟨C₁, hC₁, m₁, hb₁⟩ := hYU.gr.exists_qc_bound (fun i ↦ (hYh i).gr)
    fun i ↦ (hYparts i).1.per
  obtain ⟨C₂, hC₂, m₂, hb₂⟩ := hYU.ct.exists_qc_bound (fun i ↦ (hYh i).ct)
    fun i ↦ (hYparts i).2.per
  set a : ι → Fin (N + n₀) → ℂ × ℂ := fun i n ↦ (qc n (gr (Y i)), qc n (ct (Y i))) with ha
  set E := C₁ * ((N + n₀ : ℕ) + 1) ^ m₁ + C₂ * ((N + n₀ : ℕ) + 1) ^ m₂ with hE
  have hE0 : 0 ≤ E := by positivity
  have hab : ∀ i, ‖a i‖ ≤ E := by
    intro i
    refine (pi_norm_le_iff_of_nonneg hE0).mpr fun n ↦ ?_
    have hn : ((n : ℕ) : ℝ) + 1 ≤ (N + n₀ : ℕ) + 1 := by
      have : ((n : ℕ) : ℝ) ≤ (N + n₀ : ℕ) := by exact_mod_cast n.2.le
      linarith
    have e1 : ‖qc n (gr (Y i))‖ ≤ C₁ * ((N + n₀ : ℕ) + 1) ^ m₁ := (hb₁ i n).trans (by gcongr)
    have e2 : ‖qc n (ct (Y i))‖ ≤ C₂ * ((N + n₀ : ℕ) + 1) ^ m₂ := (hb₂ i n).trans (by gcongr)
    have e3 : 0 ≤ C₁ * (((N + n₀ : ℕ) : ℝ) + 1) ^ m₁ := by positivity
    have e4 : 0 ≤ C₂ * (((N + n₀ : ℕ) : ℝ) + 1) ^ m₂ := by positivity
    exact max_le (by linarith) (by linarith)
  obtain ⟨D₁, hD₁, hD₁b⟩ := exists_linear_bound R₁
  have hx₁ : ∀ i, ‖R₁ (a i)‖ ≤ D₁ * E := fun i ↦
    (hD₁b _).trans (mul_le_mul_of_nonneg_left (hab i) hD₁)
  set Y₁ : ι → ℍ → ℂ := fun i z ↦ Y i z - L (R₁ (a i)) z with hY₁
  have hY₁h : ∀ i, Hol (Y₁ i) := fun i ↦ (hYh i).sub (hL _).1
  have hY₁U : UMod Y₁ := hYU.sub (umod_linear L (fun x ↦ (hL x).2.1) hx₁)
  have hY₁s : ∀ i z, SolAt k ε (g i) (fun z ↦ Y₁ i z / ModularForm.discriminant z ^ N) z := by
    intro i z
    have h1 := (hYs i z).sub_hom (hLs (R₁ (a i)) z)
    have h2 : (fun z ↦ Y₁ i z / ModularForm.discriminant z ^ N) = fun z ↦
        Y i z / ModularForm.discriminant z ^ N -
          L (R₁ (a i)) z / ModularForm.discriminant z ^ N := by
      funext w; simp only [hY₁]; ring
    rw [h2]; exact h1
  have hY₁v : ∀ i, ∀ n < N + n₀, qc n (gr (Y₁ i)) = 0 ∧ qc n (ct (Y₁ i)) = 0 := by
    intro i n hn
    obtain ⟨h1, h2⟩ := hR₁ (a i) ⟨n, hn⟩
    simp only [hY₁, gr_sub, ct_sub]
    rw [(hYparts i).1.qc_sub (hLparts _).1, (hYparts i).2.qc_sub (hLparts _).2]
    exact ⟨sub_eq_zero.mpr h1.symm, sub_eq_zero.mpr h2.symm⟩
  have hhol : ∀ {G : ℍ → ℂ}, Hol G → Hol (thirdQ k N G) := fun hG ↦
    (hG.div (hol_discriminant.pow N) hΔ).third k
  -- the second correction
  obtain ⟨A₁, hA₁, l₁, hq₁⟩ := exists_cusp_bound hk.even hε hY₁h hY₁U hg hY₁s hY₁v
  obtain ⟨B₁, hB₁, l₁', c₁, hc₁, hs₁⟩ := exists_singular_part (U := fun i ↦ thirdQ k N (Y₁ i))
    (fun i ↦ hhol (hY₁h i)) hA₁ (fun i z hz ↦ (hq₁ i z hz).2.2.1)
    (fun i z hz ↦ (hq₁ i z hz).2.2.2.2)
  set b : ι → Fin N → ℂ := fun i n ↦ c₁ i (idx ε n) with hb
  have hbb : ∀ i, ‖b i‖ ≤ B₁ := fun i ↦
    (pi_norm_le_iff_of_nonneg hB₁).mpr fun n ↦ hc₁ i _ (Finset.mem_Icc.mp (idx_mem n.2)).1
  obtain ⟨D₂, hD₂, hD₂b⟩ := exists_linear_bound R₂
  have hx₂ : ∀ i, ‖R₂ (b i)‖ ≤ D₂ * B₁ := fun i ↦
    (hD₂b _).trans (mul_le_mul_of_nonneg_left (hbb i) hD₂)
  set Y₂ : ι → ℍ → ℂ := fun i z ↦ Y₁ i z - L (R₂ (b i)) z with hY₂
  have hY₂h : ∀ i, Hol (Y₂ i) := fun i ↦ (hY₁h i).sub (hL _).1
  have hY₂U : UMod Y₂ := hY₁U.sub (umod_linear L (fun x ↦ (hL x).2.1) hx₂)
  have hY₂s : ∀ i z, SolAt k ε (g i) (fun z ↦ Y₂ i z / ModularForm.discriminant z ^ N) z := by
    intro i z
    have h1 := (hY₁s i z).sub_hom (hLs (R₂ (b i)) z)
    have h2 : (fun z ↦ Y₂ i z / ModularForm.discriminant z ^ N) = fun z ↦
        Y₁ i z / ModularForm.discriminant z ^ N -
          L (R₂ (b i)) z / ModularForm.discriminant z ^ N := by
      funext w; simp only [hY₂]; ring
    rw [h2]; exact h1
  have hY₁parts : ∀ i, PerHol (gr (Y₁ i)) ∧ PerHol (ct (Y₁ i)) := fun i ↦
    perHol_parts (hY₁h i) (hY₁U.reindex fun _ ↦ i) (hshift (hY₁s i))
  have hY₂v : ∀ i, ∀ n < N + n₀, qc n (gr (Y₂ i)) = 0 ∧ qc n (ct (Y₂ i)) = 0 := by
    intro i n hn
    obtain ⟨h1, h2⟩ := (hR₂ (b i)).1 n hn
    obtain ⟨h3, h4⟩ := hY₁v i n hn
    simp only [hY₂, gr_sub, ct_sub]
    rw [(hY₁parts i).1.qc_sub (hLparts _).1, (hY₁parts i).2.qc_sub (hLparts _).2, h1, h2, h3, h4]
    simp
  obtain ⟨A₂, hA₂, l₂, hq₂⟩ := exists_cusp_bound hk.even hε hY₂h hY₂U hg hY₂s hY₂v
  obtain ⟨B₂, hB₂, l₂', c₂, -, hs₂⟩ := exists_singular_part (U := fun i ↦ thirdQ k N (Y₂ i))
    (fun i ↦ hhol (hY₂h i)) hA₂ (fun i z hz ↦ (hq₂ i z hz).2.2.1)
    (fun i z hz ↦ (hq₂ i z hz).2.2.2.2)
  have hsing₂ : ∀ i, HasSing (2 * N) (thirdQ k N (Y₂ i)) (c₂ i) := fun i ↦ ⟨B₂, l₂', hs₂ i⟩
  -- the singular part vanishes
  have hall : ∀ i, ∀ j ∈ Finset.Icc 1 (2 * N), c₂ i j = 0 := by
    intro i j hj
    by_cases hp : (-1 : ℂ) ^ j = ε
    · obtain ⟨n, hn, rfl⟩ := exists_idx hj hp
      obtain ⟨c, hc, hcb⟩ := (hR₂ (b i)).2
      have h1 : HasSing (2 * N) (thirdQ k N (Y₁ i)) (c₁ i) := ⟨B₁, l₁', hs₁ i⟩
      have h2 := h1.sub hc
      have h3 : (fun z ↦ thirdQ k N (Y₁ i) z - thirdQ k N (L (R₂ (b i))) z) =
          thirdQ k N (Y₂ i) := by
        funext z; exact (third_div_sub k N _ _ z).symm
      rw [h3] at h2
      rw [(hsing₂ i).unique h2 _ hj, hcb ⟨n, hn⟩, sub_self]
    · exact (hsing₂ i).parity (ε := ε) (B := A₂) (m := l₂)
        (fun z hz ↦ (hq₂ i z (by linarith)).2.2.2.1) j hj hp
  -- the bounds on the fundamental domain
  set F : ι → ℍ → ℂ := fun i z ↦ Y₂ i z / ModularForm.discriminant z ^ N with hF
  set P := A₂ * Real.exp (π * (2 * N : ℕ)) + B₂ with hP
  have hP0 : 0 ≤ P := by positivity
  have hexp1 : 1 ≤ Real.exp (π * (2 * N : ℕ)) := Real.one_le_exp (by positivity)
  have hbase : ∀ i, ∀ z ∈ (Set.univ : Set ℍ), z ∈ ModularGroup.fd →
      ‖F i z‖ ≤ P * size z ^ (l₂ + l₂') ∧ ‖F i (T • z)‖ ≤ P * size z ^ (l₂ + l₂') ∧
        ‖third k (F i) z‖ ≤ P * size z ^ (l₂ + l₂') := by
    intro i z _ hz
    have him : 1 / 2 ≤ z.im := by
      have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
      nlinarith [z.im_pos]
    obtain ⟨h1, h2, h3, -, -⟩ := hq₂ i z him
    have hs0 := size_nonneg z
    have e1 : A₂ * size z ^ l₂ ≤ A₂ * size z ^ (l₂ + l₂') :=
      mul_le_mul_of_nonneg_left (size_pow_le_size_pow z (by omega)) hA₂
    have e2 : B₂ * size z ^ l₂' ≤ B₂ * size z ^ (l₂ + l₂') :=
      mul_le_mul_of_nonneg_left (size_pow_le_size_pow z (by omega)) hB₂
    have e3 : 0 ≤ size z ^ (l₂ + l₂') := pow_nonneg hs0 _
    have e4 : Real.exp (-2 * π * n₀ * z.im) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ 2 * π * n₀ * z.im := by have := z.im_pos; positivity
      linarith
    have e5 : A₂ * size z ^ l₂ * Real.exp (-2 * π * n₀ * z.im) ≤ P * size z ^ (l₂ + l₂') := by
      have h4 : 0 ≤ A₂ * size z ^ l₂ := by positivity
      calc _ ≤ A₂ * size z ^ l₂ * 1 := by gcongr
        _ ≤ A₂ * size z ^ (l₂ + l₂') := by rw [mul_one]; exact e1
        _ ≤ _ := by
            gcongr
            rw [hP]; nlinarith
    refine ⟨h1.trans e5, h2.trans e5, ?_⟩
    rcases le_or_gt 1 z.im with h | h
    · have h4 := hs₂ i z hz.2 h
      have h5 : ∑ j ∈ Finset.Icc 1 (2 * N), c₂ i j * Complex.exp (-(π * Complex.I * j * z)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hall i j hj, zero_mul]
      rw [h5, sub_zero] at h4
      refine (h4.trans e2).trans ?_
      gcongr
      rw [hP]; have : 0 ≤ A₂ * Real.exp (π * (2 * N : ℕ)) := by positivity
      linarith
    · refine h3.trans ?_
      calc A₂ * size z ^ l₂ * Real.exp (π * (2 * N : ℕ) * z.im)
          ≤ A₂ * size z ^ (l₂ + l₂') * Real.exp (π * (2 * N : ℕ)) := by
            have h4 : Real.exp (π * (2 * N : ℕ) * z.im) ≤ Real.exp (π * (2 * N : ℕ)) := by
              apply Real.exp_le_exp.mpr
              have : 0 ≤ π * (2 * N : ℕ) := by positivity
              nlinarith
            gcongr
        _ = A₂ * Real.exp (π * (2 * N : ℕ)) * size z ^ (l₂ + l₂') := by ring
        _ ≤ _ := by
            gcongr
            rw [hP]; linarith
  obtain ⟨C, m, hfin⟩ := exists_bound_of_solAt (Ω := Set.univ) (fun _ _ _ ↦ Set.mem_univ _) hk.even
    hε hg (fun i z _ ↦ hY₂s i z) hbase
  have hFh : ∀ i, Hol (F i) := fun i ↦ (hY₂h i).div (hol_discriminant.pow N) hΔ
  have hFU : UMod F := ⟨C, m, fun i z ↦ hfin i z (Set.mem_univ z)⟩
  refine ⟨F, hFh, hFU, hY₂s, fun i n hn ↦ ?_⟩
  -- the decay at the cusp
  obtain ⟨p1, p2⟩ := perHol_parts (hFh i) (hFU.reindex fun _ ↦ i) fun z ↦ (hY₂s i z).shift
  constructor
  · refine p1.qc_eq_zero_of_decay (A := 2 * A₂) (m := l₂) (p := n₀) (fun z hz _ ↦ ?_) hn
    obtain ⟨h1, h2, -, -, -⟩ := hq₂ i z (by linarith)
    calc ‖gr (F i) z‖ ≤ ‖F i (T • z)‖ + ‖F i z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  · refine p2.qc_eq_zero_of_decay (A := 3 * A₂) (m := l₂ + 1) (p := n₀) (fun z hz _ ↦ ?_) hn
    obtain ⟨h1, h2, -, -, -⟩ := hq₂ i z (by linarith)
    set q := A₂ * size z ^ l₂ * Real.exp (-2 * π * n₀ * z.im) with hq
    have hq0 : 0 ≤ q := by have := size_nonneg z; positivity
    have hs1 := one_le_size z
    calc ‖ct (F i) z‖ ≤ ‖F i z‖ + ‖(z : ℂ)‖ * ‖gr (F i) z‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ q + size z * (q + q) := by
          have h3 : ‖gr (F i) z‖ ≤ q + q := (norm_sub_le _ _).trans (add_le_add h2 h1)
          have h4 := norm_le_size z
          gcongr
      _ ≤ 3 * q * size z := by nlinarith
      _ = _ := by rw [hq, pow_succ]; ring

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
