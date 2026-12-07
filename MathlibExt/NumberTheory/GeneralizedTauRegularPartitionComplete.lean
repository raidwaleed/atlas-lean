/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.FourRegularPartitionParity
import MathlibExt.NumberTheory.GeneralizedTauCoprime
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.NineRegularPartitionIteration

/-!
# Regular partition congruences and Ramanujan tau divisibility

This module completes the formalization of Sriram and Christopher's congruences for regular
partition functions and generalized tau functions:
* `MetaMathlibExt.generalizedTau_fourteen_six_odd_index_mod_two`: parity of $\tau_{14}(2n+1)$
  and $\tau_6(2n+1)$ via 8-regular and 4-regular partitions.
* `MetaMathlibExt.card_nine_regular_modEq_sigma`: $R_9(n) \equiv \sigma(3n+1) \pmod 3$, proved
  from Ramanujan's differential equation for $E_6$ and the Eisenstein formula for $\Delta$.
* `MetaMathlibExt.ramanujanTau_modEq_divisors_twentyfour`: divisibility of $\tau(24m + r + 1)$
  by divisors of $24$, combining coprime-modulus divisibility with an elementary proof of
  $\tau(24m + 7) \equiv 0 \pmod 8$ via Jacobi's cube identity and a fixed-point-free involution.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39 (arXiv:2509.26559), Theorem 4, Corollary 2, and Proposition 4.
-/

open Complex EisensteinSeries Filter Finset ModularForm PowerSeries
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma Derivative Real Topology Manifold MatrixGroups

namespace MetaMathlibExt

@[expose] public section

namespace GeneralizedTauRegularPartitionComplete

/-! ### Part 1: Parity of `τ_{14}(2n + 1)` and `τ_6(2n + 1)` -/

/-- In `ℤ⟦X⟧`, squaring a power series doubles exponents modulo `2`:
`coeff (2 * n) (f ^ 2) ≡ coeff n f [ZMOD 2]`. -/
private theorem coeff_two_mul_sq_modEq_two (f : ℤ⟦X⟧) (n : ℕ) :
    coeff (2 * n) (f ^ 2) ≡ coeff n f [ZMOD 2] := by
  rw [pow_two, coeff_mul]
  let S := Finset.antidiagonal (2 * n)
  have hmem : (n, n) ∈ S := Finset.mem_antidiagonal.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem]
  have heven : (2 : ℤ) ∣ ∑ x ∈ S.erase (n, n), coeff x.1 f * coeff x.2 f := by
    let T := (S.erase (n, n)).filter fun x : ℕ × ℕ => x.1 < x.2
    have hsplit : ∑ x ∈ S.erase (n, n), coeff x.1 f * coeff x.2 f =
        2 * ∑ x ∈ T, coeff x.1 f * coeff x.2 f := by
      have hdisj : Disjoint T (T.image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx2
        obtain ⟨y, hy, rfl⟩ := hx2
        have h1 : y.2 < y.1 := (Finset.mem_filter.mp hx1).2
        have h2 : y.1 < y.2 := (Finset.mem_filter.mp hy).2
        omega
      have hunion : S.erase (n, n) = T ∪ T.image Prod.swap := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_antidiagonal, S, T, Prod.mk.injEq, Prod.exists, Prod.swap_prod_mk]
        constructor
        · rintro ⟨hne, hab⟩
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact Or.inl ⟨⟨hne, hab⟩, hlt⟩
          · exact absurd (Prod.ext (by omega) (by omega)) hne
          · exact Or.inr ⟨b, a, ⟨⟨fun h => hne (Prod.ext (congrArg Prod.snd h)
              (congrArg Prod.fst h)), by omega⟩, hgt⟩, rfl, rfl⟩
        · rintro (⟨⟨hne, hab⟩, _⟩ | ⟨x, y, ⟨⟨hne, hxy⟩, _⟩, rfl, rfl⟩)
          · exact ⟨hne, hab⟩
          · exact ⟨fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
              by omega⟩
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), two_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_comm]
    rw [hsplit]
    exact dvd_mul_right 2 _
  have hsq : coeff n f * coeff n f ≡ coeff n f [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    have hfac : coeff n f - coeff n f * coeff n f = -(coeff n f * (coeff n f - 1)) := by ring
    rw [hfac, dvd_neg]
    rcases Int.even_or_odd (coeff n f) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (coeff n f - 1), by rw [hk]; ring⟩
    · exact ⟨coeff n f * k, by rw [hk]; ring⟩
  have hzero : ∑ x ∈ S.erase (n, n), coeff x.1 f * coeff x.2 f ≡ 0 [ZMOD 2] :=
    Int.modEq_zero_iff_dvd.mpr heven
  simpa only [add_zero] using hsq.add hzero

/-- `generalizedTau (2 * k) (2 * n + 1) ≡ generalizedTau k (n + 1) [ZMOD 2]`. -/
private theorem generalizedTau_two_mul_modEq_two (k n : ℕ) :
    generalizedTau ((2 * k : ℕ) : ℤ) (2 * n + 1) ≡
      generalizedTau (k : ℤ) (n + 1) [ZMOD 2] := by
  rw [generalizedTau_natCast, generalizedTau_natCast, coeff_succ_X_mul, coeff_succ_X_mul,
    mul_comm 2 k, pow_mul]
  exact coeff_two_mul_sq_modEq_two (pentagonalSeries ℤ ^ k) n

/-! ### Part 2: `R_9(n) ≡ σ(3n + 1) [ZMOD 3]` via `E_2`, `E_4`, `E_6`, and `Δ` -/

private theorem coeff_normalizedDeriv (f : ℍ → ℂ) (hf : MDiff f)
    (hp : Function.Periodic (f ∘ ofComplex) 1) (hb : IsBoundedAtImInfty f)
    (hD : ContinuousAt (cuspFunction 1 (D f)) 0) (n : ℕ) :
    coeff n (qExpansion 1 (D f)) = n * coeff n (qExpansion 1 f) := by
  have hF : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hp hf hb
  let g (q : ℂ) := q * deriv (cuspFunction 1 f) q
  have heq (q : ℂ) (hq : ‖q‖ < 1) (hne : q ≠ 0) : cuspFunction 1 (D f) q = g q := by
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hne⟩
    have hqτ : Function.Periodic.qParam 1 τ = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hne
    have hcomp : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
        cuspFunction 1 f ∘ Function.Periodic.qParam 1 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hz] using
        (eq_cuspFunction (f := f) ⟨z, hz⟩ one_ne_zero hp).symm
    have hparam : Function.Periodic.qParam 1 = fun z : ℂ ↦ exp (2 * π * I * z) := by
      funext z
      simp [Function.Periodic.qParam]
    have hqDeriv : HasDerivAt (Function.Periodic.qParam 1) (q * (2 * π * I)) (τ : ℂ) := by
      rw [← hqτ, hparam]
      simpa only [mul_one, id_eq] using ((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I)).cexp
    have hdF := (differentiableAt_cuspFunction one_pos hp hf hb hq).hasDerivAt
    rw [← hqτ] at hdF
    have hd := (hdF.comp (τ : ℂ) hqDeriv).deriv
    rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hne,
      Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos]
    change (D f) τ = g q
    rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq, hd, hqτ]
    dsimp [g]
    field_simp [two_pi_I_ne_zero]
  have heq' : cuspFunction 1 (D f) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hne hq
    exact heq q (by simpa only [Metric.mem_ball, dist_zero_right] using hq) (by simpa using hne)
  have hzero : cuspFunction 1 (D f) 0 = g 0 :=
    tendsto_nhds_unique (hD.continuousWithinAt.congr' heq')
      (continuousAt_id.mul hF.deriv.continuousAt).continuousWithinAt
  have heq'' : cuspFunction 1 (D f) =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    rcases eq_or_ne q 0 with rfl | hne
    · exact hzero
    · exact heq q (by simpa only [Metric.mem_ball, dist_zero_right] using hq) hne
  rw [qExpansion_coeff, heq''.iteratedDeriv_eq, qExpansion_coeff]
  cases n with
  | zero => simp [g]
  | succ n =>
    dsimp only [g]
    rw [iteratedDeriv_fun_mul (f := fun q : ℂ ↦ q) contDiffAt_id hF.deriv.contDiffAt,
      Finset.sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · have hid : iteratedDeriv 1 (fun q : ℂ ↦ q) 0 = 1 := by
        simp [iteratedDeriv_fun_id_zero]
      rw [Nat.choose_one_right, hid, mul_one, Nat.add_sub_cancel, iteratedDeriv_succ']
      ring
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]

private def divisorSeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (σ k n : ℤ)

private theorem qExpansion_E2 : qExpansion 1 E2 =
    (1 - 24 * divisorSeries 1).map (Int.castRingHom ℂ) := by
  let f : ContinuousMap ℍ ℂ := ⟨E2, E2_mdifferentiable.continuous⟩
  have hE : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2
  ext i
  have hi := UpperHalfPlane.qExpansion_coeff_unique f one_pos hE
    (c := fun i ↦ if i = 0 then 1 else -24 * (σ 1 i : ℂ))
    (fun τ ↦ by
      simpa only [f, ContinuousMap.coe_mk, Function.Periodic.qParam, ofReal_one, div_one]
        using hasSum_qExpansion_E2 τ) i
  change (if i = 0 then 1 else -24 * (σ 1 i : ℂ)) = coeff i (qExpansion 1 E2) at hi
  rw [← hi, coeff_map]
  by_cases hz : i = 0 <;> simp [hz, divisorSeries, coeff_one, coeff_ofNat_mul, neg_mul]

private theorem qExpansion_E4 : qExpansion 1 E₄ =
    (1 + 240 * divisorSeries 3).map (Int.castRingHom ℂ) := by
  ext n
  rw [coeff_map]
  by_cases hn : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, divisorSeries, hn, coeff_one, coeff_ofNat_mul,
      show bernoulli 4 = -1 / 30 by decide +kernel]

private theorem qExpansion_E6 : qExpansion 1 E₆ =
    (1 - 504 * divisorSeries 5).map (Int.castRingHom ℂ) := by
  ext n
  rw [coeff_map]
  by_cases hn : n = 0 <;>
    norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, divisorSeries, hn, coeff_one, coeff_ofNat_mul,
      show bernoulli 6 = 1 / 42 by decide +kernel]

private theorem derivative_E6_coeff (n : ℕ) :
    2 * (n : ℤ) * coeff n (1 - 504 * divisorSeries 5) =
      coeff n ((1 - 24 * divisorSeries 1) * (1 - 504 * divisorSeries 5) -
        (1 + 240 * divisorSeries 3) ^ 2) := by
  have hE : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2
  have h4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have h6 : AnalyticAt ℂ (cuspFunction 1 E₆) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hE6 : AnalyticAt ℂ (cuspFunction 1 (E2 * E₆)) 0 := by
    rw [cuspFunction_mul hE.continuousAt h6.continuousAt]
    exact hE.mul h6
  have h4sq : AnalyticAt ℂ (cuspFunction 1 (E₄ ^ 2)) 0 := by
    rw [pow_two, cuspFunction_mul h4.continuousAt h4.continuousAt]
    exact h4.mul h4
  have hsub : AnalyticAt ℂ (cuspFunction 1 (E2 * E₆ - E₄ ^ 2)) 0 := by
    rw [cuspFunction_sub hE6.continuousAt h4sq.continuousAt]
    exact hE6.sub h4sq
  have hRam : D (E₆ : ℍ → ℂ) = (2⁻¹ : ℂ) • (E2 * E₆ - E₄ ^ 2) :=
    Derivative.normalizedDerivOfComplex_E₆
  have hD : ContinuousAt (cuspFunction 1 (D (E₆ : ℍ → ℂ))) 0 := by
    rw [hRam, cuspFunction_smul hsub.continuousAt]
    exact hsub.continuousAt.const_smul _
  have hseries := congrArg (qExpansion 1) hRam
  rw [qExpansion_smul hsub, qExpansion_sub hE6 h4sq, qExpansion_mul hE h6,
    show qExpansion 1 (E₄ ^ 2) = qExpansion 1 E₄ ^ 2 by
      rw [pow_two, qExpansion_mul h4 h4, pow_two],
    qExpansion_E2, qExpansion_E4, qExpansion_E6, ← map_mul, ← map_pow, ← map_sub] at hseries
  have hc := congrArg (coeff n) hseries
  have h6per : Function.Periodic ((E₆ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL
  have h6md : MDiff (E₆ : ℍ → ℂ) := E₆.holo'
  have h6bd : IsBoundedAtImInfty (E₆ : ℍ → ℂ) := ModularFormClass.bdd_at_infty E₆
  rw [coeff_normalizedDeriv (E₆ : ℍ → ℂ) h6md h6per h6bd hD,
    qExpansion_E6, coeff_smul, smul_eq_mul, coeff_map, coeff_map] at hc
  simp only [Int.coe_castRingHom] at hc
  have hr : (2 : ℂ) * n * ((coeff n (1 - 504 * divisorSeries 5) : ℤ) : ℂ) =
      ((coeff n ((1 - 24 * divisorSeries 1) * (1 - 504 * divisorSeries 5) -
        (1 + 240 * divisorSeries 3) ^ 2) : ℤ) : ℂ) := by
    linear_combination 2 * hc
  exact_mod_cast hr

private theorem tau_eisenstein_coeff (n : ℕ) :
    1728 * generalizedTau 24 n =
      coeff n ((1 + 240 * divisorSeries 3) ^ 3 - (1 - 504 * divisorSeries 5) ^ 2) := by
  let F : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have hF : qExpansion 1 F =
      (((1 + 240 * divisorSeries 3) ^ 3 - (1 - 504 * divisorSeries 5) ^ 2).map
        (Int.castRingHom ℂ)) := by
    simp only [F, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E4, qExpansion_E6, map_sub, map_pow]
  have hmap : (pentagonalSeries ℤ).map (Int.castRingHom ℂ) = pentagonalSeries ℂ := by
    ext i
    by_cases hi : i ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hi
      simp [-Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hi]
  have he (a : ℕ) (z : ℍ) : HasSum
      (fun i ↦ coeff i (pentagonalSeries ℂ ^ a) * Function.Periodic.qParam 1 z ^ i)
      (eulerFunction (Function.Periodic.qParam 1 z) ^ a) := by
    induction a generalizing z with
    | zero => simpa +contextual [coeff_one] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
    | succ a ih =>
      simp only [pow_succ]
      exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ ih
        (fun τ ↦ hasSum_eulerFunction_pentagonalSeries
          (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)) z
  have hx (z : ℍ) : HasSum
      (fun i ↦ coeff i (X : ℂ⟦X⟧) * Function.Periodic.qParam 1 z ^ i)
      (Function.Periodic.qParam 1 z) := by
    simpa +contextual [coeff_X] using
      (hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 z))
  have hc := ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun i ↦ (1728 : ℂ) * (generalizedTau 24 i : ℂ))
    one_pos one_mem_strictPeriods_SL (fun z ↦ by
      have hq := Function.Periodic.norm_qParam_lt_one (h := 1) one_pos z.im_pos
      have hprod := ModularCurve.hasSum_qParam_mul 1 one_pos _ _ _ _ hx (he 24) z
      have hz : F z = 1728 * (Function.Periodic.qParam 1 z *
          eulerFunction (Function.Periodic.qParam 1 z) ^ 24) := by
        change E₄ z ^ 3 - E₆ z ^ 2 = _
        rw [← ((hasProd_eulerFunction hq).pow 24).tprod_eq, ← discriminant_eq_q_prod]
        linear_combination -1728 * discriminant_eq_E₄_cube_sub_E₆_sq z
      rw [hz]
      convert hprod.mul_left (1728 : ℂ) using 1
      ext i
      rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast]
      have hm := congrArg (coeff i) (show (X * pentagonalSeries ℤ ^ 24).map
        (Int.castRingHom ℂ) = X * pentagonalSeries ℂ ^ 24 by simp [hmap])
      simp only [coeff_map, Int.coe_castRingHom] at hm
      rw [hm]
      ring) n
  rw [hF, coeff_map] at hc
  simp only [Int.coe_castRingHom] at hc
  exact_mod_cast hc

/-- Exact integer identity combining `1728 * Δ = E_4^3 - E_6^2` and `2 D E_6 = E_2 E_6 - E_4^2`
to eliminate `S_3^2`. -/
private theorem twentyfour_mul_tau_eq (m : ℕ) (hm : 0 < m) :
    24 * generalizedTau 24 m =
      -(σ 1 m : ℤ) - 10 * (σ 3 m : ℤ) - 7 * (σ 5 m : ℤ) + 42 * (m : ℤ) * (σ 5 m : ℤ) +
        504 * coeff m (divisorSeries 1 * divisorSeries 5) +
        192000 * coeff m (divisorSeries 3 ^ 3) -
        3528 * coeff m (divisorSeries 5 ^ 2) := by
  have h1 := tau_eisenstein_coeff m
  have h2 := derivative_E6_coeff m
  have hexp1 : (1 + 240 * divisorSeries 3) ^ 3 - (1 - 504 * divisorSeries 5) ^ 2 =
      720 * divisorSeries 3 + 1008 * divisorSeries 5 + 172800 * divisorSeries 3 ^ 2 +
        13824000 * divisorSeries 3 ^ 3 - 254016 * divisorSeries 5 ^ 2 := by ring
  have hexp2 : (1 - 24 * divisorSeries 1) * (1 - 504 * divisorSeries 5) -
      (1 + 240 * divisorSeries 3) ^ 2 =
      -24 * divisorSeries 1 - 504 * divisorSeries 5 + 12096 * (divisorSeries 1 * divisorSeries 5) -
        480 * divisorSeries 3 - 57600 * divisorSeries 3 ^ 2 := by ring
  rw [hexp1] at h1
  rw [hexp2] at h2
  have hc1 : coeff m (1 - 504 * divisorSeries 5) = -504 * (σ 5 m : ℤ) := by
    simp [divisorSeries, coeff_one, hm.ne', coeff_ofNat_mul]
  rw [hc1] at h2
  simp only [map_add, map_sub, map_neg, coeff_ofNat_mul, neg_mul] at h1 h2
  have hs1 : coeff m (divisorSeries 1) = (σ 1 m : ℤ) := by simp [divisorSeries]
  have hs3 : coeff m (divisorSeries 3) = (σ 3 m : ℤ) := by simp [divisorSeries]
  have hs5 : coeff m (divisorSeries 5) = (σ 5 m : ℤ) := by simp [divisorSeries]
  rw [hs3, hs5] at h1
  rw [hs1, hs3, hs5] at h2
  linarith

/-- In `ℤ⟦X⟧`, cubing a power series gives `3 ∣ coeff m (f ^ 3)` whenever `¬ 3 ∣ m`. -/
private theorem coeff_cube_modEq_zero_of_not_dvd (f : ℤ⟦X⟧) {m : ℕ} (hm : ¬ 3 ∣ m) :
    (3 : ℤ) ∣ coeff m (f ^ 3) := by
  let T := ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m + 1)).filter
    fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 + p.2 = m
  let val (p : (ℕ × ℕ) × ℕ) : ℤ := coeff p.1.1 f * coeff p.1.2 f * coeff p.2 f
  have hcoeff : coeff m (f ^ 3) = ∑ p ∈ T, val p := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, coeff_mul]
    simp_rw [pow_two, coeff_mul, Finset.sum_mul]
    rw [← Finset.sum_sigma (Finset.antidiagonal m) (fun x => Finset.antidiagonal x.1)
      (fun q => coeff q.2.1 f * coeff q.2.2 f * coeff q.1.2 f)]
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.2.2), q.1.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, c⟩, ⟨x, y⟩⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨⟨a1, c1⟩, ⟨x1, y1⟩⟩ h1 ⟨⟨a2, c2⟩, ⟨x2, y2⟩⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h1 h2
      simp only [Prod.mk.injEq] at heq
      have ha : a1 = a2 := by omega
      ext <;> simp [ha, heq.1.1, heq.1.2, heq.2]
    · rintro ⟨⟨x, y⟩, c⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp
      refine ⟨⟨(x + y, c), (x, y)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro q _; rfl
  let rot (p : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ := ((p.1.2, p.2), p.1.1)
  have hrot_inj : Function.Injective rot := by
    rintro ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ h
    simp only [rot, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2 h.1.1) h.1.2
  have hrot_val (p : (ℕ × ℕ) × ℕ) : val (rot p) = val p := by
    simp only [val, rot]; ring
  let T0 := T.filter fun p => p.1.1 ≤ p.1.2 ∧ p.1.1 < p.2
  let T1 := T0.image rot
  let T2 := T1.image rot
  have hd01 : Disjoint T0 T1 := by
    rw [Finset.disjoint_left]; intro p h0 h1
    rw [Finset.mem_image] at h1; obtain ⟨q, hq, rfl⟩ := h1
    have hp := (Finset.mem_filter.mp h0).2; have hq' := (Finset.mem_filter.mp hq).2
    simp only [rot] at hp; omega
  have hd02 : Disjoint T0 T2 := by
    rw [Finset.disjoint_left]; intro p h0 h2
    rw [Finset.mem_image] at h2; obtain ⟨r, hr, rfl⟩ := h2
    rw [Finset.mem_image] at hr; obtain ⟨q, hq, rfl⟩ := hr
    have hp := (Finset.mem_filter.mp h0).2; have hq' := (Finset.mem_filter.mp hq).2
    simp only [rot] at hp; omega
  have hd12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨q1, hq1, rfl⟩ := h1; obtain ⟨q2, hq2, hqeq⟩ := h2
    have hqeq' := hrot_inj hqeq
    exact Finset.disjoint_left.mp hd01 hq1 (hqeq' ▸ hq2)
  have hunion : T = (T0 ∪ T1) ∪ T2 := by
    ext ⟨⟨a, b⟩, c⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, T0, T1, T2]
    constructor
    · intro hp
      have hsum : a + b + c = m := (Finset.mem_filter.mp hp).2
      have hne : ¬ (a = b ∧ b = c) := fun ⟨h1, h2⟩ => hm ⟨a, by omega⟩
      by_cases h0 : a ≤ b ∧ a < c
      · exact Or.inl (Or.inl ⟨hp, h0⟩)
      · by_cases h1 : c ≤ a ∧ c < b
        · refine Or.inl (Or.inr ⟨((c, a), b), ⟨?_, h1⟩, rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp ⊢
          exact ⟨⟨⟨hp.1.2, hp.1.1.1⟩, hp.1.1.2⟩, by omega⟩
        · refine Or.inr ⟨((c, a), b),
            ⟨((b, c), a), ⟨?_, by dsimp only; omega⟩, rfl⟩, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.2⟩, hp.1.1.1⟩, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨⟨⟨x, y⟩, z⟩, ⟨hp, _⟩, h⟩) |
        ⟨_, ⟨⟨⟨x, y⟩, z⟩, ⟨hp, _⟩, rfl⟩, h⟩)
      · exact hp
      · simp only [rot, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.2⟩, hp.1.1.1⟩, by omega⟩
      · simp only [rot, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at hp ⊢
        exact ⟨⟨⟨hp.1.2, hp.1.1.1⟩, hp.1.1.2⟩, by omega⟩
  rw [hcoeff, hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.sum_union hd01]
  have hs1 : ∑ p ∈ T1, val p = ∑ p ∈ T0, val p := by
    rw [Finset.sum_image (fun _ _ _ _ h => hrot_inj h)]
    exact Finset.sum_congr rfl fun p _ => hrot_val p
  have hs2 : ∑ p ∈ T2, val p = ∑ p ∈ T0, val p := by
    rw [Finset.sum_image (fun _ _ _ _ h => hrot_inj h)]
    rw [Finset.sum_congr rfl fun p _ => hrot_val p]
    exact hs1
  rw [hs1, hs2]
  exact ⟨∑ p ∈ T0, val p, by ring⟩

/-- For `m = 3 * n + 1`, `generalizedTau 24 m ≡ σ 1 m [ZMOD 3]`. -/
private theorem tau_three_mul_add_one_modEq_sigma (n : ℕ) :
    generalizedTau 24 (3 * n + 1) ≡ (σ 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
  let m := 3 * n + 1
  have hm : 0 < m := by omega
  have h24 := twentyfour_mul_tau_eq m hm
  have hcube : (3 : ℤ) ∣ coeff m (divisorSeries 3 ^ 3) :=
    coeff_cube_modEq_zero_of_not_dvd (divisorSeries 3) (by omega)
  have hdiv : ∀ d ∈ m.divisors,
      (9 : ℤ) ∣ (-(d : ℤ) - 10 * (d : ℤ) ^ 3 - 7 * (d : ℤ) ^ 5 +
        42 * (m : ℤ) * (d : ℤ) ^ 5 - 24 * (d : ℤ)) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd3 : ¬ 3 ∣ d := fun h => by
      have : 3 ∣ m := dvd_trans h hdm
      omega
    have hmod : (d : ℤ) % 3 = 1 ∨ (d : ℤ) % 3 = 2 := by omega
    have hfac : -(d : ℤ) - 10 * (d : ℤ) ^ 3 - 7 * (d : ℤ) ^ 5 +
        42 * (m : ℤ) * (d : ℤ) ^ 5 - 24 * (d : ℤ) =
        -(d : ℤ) * ((d : ℤ) ^ 2 - 1) * ((d : ℤ) ^ 2 + 2) +
          9 * (-3 * (d : ℤ) - (d : ℤ) ^ 3 + (14 * (n : ℤ) + 4) * (d : ℤ) ^ 5) := by
      simp only [m]; push_cast; ring
    rw [hfac]
    refine dvd_add ?_ (dvd_mul_right 9 _)
    have h1 : (3 : ℤ) ∣ (d : ℤ) ^ 2 - 1 := by
      rcases hmod with h | h
      · refine ⟨((d : ℤ) / 3) * (3 * ((d : ℤ) / 3) + 2), ?_⟩
        have hd' : (d : ℤ) = 3 * ((d : ℤ) / 3) + 1 := by omega
        generalize ((d : ℤ) / 3) = q at hd' ⊢
        rw [hd']; ring
      · refine ⟨(((d : ℤ) / 3) + 1) * (3 * ((d : ℤ) / 3) + 1), ?_⟩
        have hd' : (d : ℤ) = 3 * ((d : ℤ) / 3) + 2 := by omega
        generalize ((d : ℤ) / 3) = q at hd' ⊢
        rw [hd']; ring
    have h2 : (3 : ℤ) ∣ (d : ℤ) ^ 2 + 2 := by
      obtain ⟨a, ha⟩ := h1
      exact ⟨a + 1, by linarith⟩
    have h9 : (9 : ℤ) ∣ ((d : ℤ) ^ 2 - 1) * ((d : ℤ) ^ 2 + 2) := by
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h9 _
  have hsum9 : (9 : ℤ) ∣ (-(σ 1 m : ℤ) - 10 * (σ 3 m : ℤ) - 7 * (σ 5 m : ℤ) +
      42 * (m : ℤ) * (σ 5 m : ℤ) - 24 * (σ 1 m : ℤ)) := by
    have heq : -(σ 1 m : ℤ) - 10 * (σ 3 m : ℤ) - 7 * (σ 5 m : ℤ) +
        42 * (m : ℤ) * (σ 5 m : ℤ) - 24 * (σ 1 m : ℤ) =
        ∑ d ∈ m.divisors, (-(d : ℤ) - 10 * (d : ℤ) ^ 3 - 7 * (d : ℤ) ^ 5 +
          42 * (m : ℤ) * (d : ℤ) ^ 5 - 24 * (d : ℤ)) := by
      simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, pow_one,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    rw [heq]
    exact Finset.dvd_sum hdiv
  have h9 : (9 : ℤ) ∣ 24 * (generalizedTau 24 m - (σ 1 m : ℤ)) := by
    have hsub : 24 * (generalizedTau 24 m - (σ 1 m : ℤ)) =
        (-(σ 1 m : ℤ) - 10 * (σ 3 m : ℤ) - 7 * (σ 5 m : ℤ) +
          42 * (m : ℤ) * (σ 5 m : ℤ) - 24 * (σ 1 m : ℤ)) +
        9 * (56 * coeff m (divisorSeries 1 * divisorSeries 5) -
          392 * coeff m (divisorSeries 5 ^ 2)) +
        3 * (64000 * coeff m (divisorSeries 3 ^ 3)) := by
      linarith
    rw [hsub]
    refine dvd_add (dvd_add hsum9 (dvd_mul_right 9 _)) ?_
    obtain ⟨c, hc⟩ := hcube
    exact ⟨64000 * c, by rw [hc]; ring⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := h9
  have h3 : (3 : ℤ) ∣ 8 * (generalizedTau 24 m - (σ 1 m : ℤ)) := ⟨k, by linarith⟩
  have h3' : (3 : ℤ) ∣ generalizedTau 24 m - (σ 1 m : ℤ) :=
    (Int.prime_three.dvd_or_dvd h3).resolve_left (by decide)
  exact dvd_neg.mp (by simpa [neg_sub] using h3')

/-! ### Part 3: `generalizedTau 24 (24 * m + 7) ≡ 0 [ZMOD 8]` -/

/-- `(A + 2 * B) ^ 4 ≡ A ^ 4 [mod 8]` in any commutative ring, as a difference identity. -/
private theorem add_two_mul_pow_four (R : Type*) [CommRing R] (A B : R) :
    (A + 2 * B) ^ 4 - A ^ 4 = 8 * (A ^ 3 * B + 3 * A ^ 2 * B ^ 2 + 4 * A * B ^ 3 + 2 * B ^ 4) := by
  ring

open Classical in
/-- The triangular indicator series `P = ∑_{k ≥ 0} X^{k(k+1)/2}` in `ℤ⟦X⟧`. -/
private noncomputable def triSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = k * (k + 1) / 2 then 1 else 0

open Classical in
/-- The doubled triangular series `P(X^2) = ∑_{k ≥ 0} X^{k(k+1)}` in `ℤ⟦X⟧`. -/
private noncomputable def triSeriesSq : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if ∃ k : ℕ, n = k * (k + 1) then 1 else 0

/-- `U = ∑_{b < c} X^{T_b + T_c}` in `ℤ⟦X⟧`, where `T_k = k(k+1)/2`. -/
private def pairTriSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun x : ℕ × ℕ =>
      x.1 < x.2 ∧ x.1 * (x.1 + 1) / 2 + x.2 * (x.2 + 1) / 2 = n).card : ℤ)

private theorem tri_le_iff {k n : ℕ} (h : k * (k + 1) / 2 ≤ n) : k < n + 1 := by
  by_contra hge
  have hk : n + 1 ≤ k := by omega
  have hmul : (n + 1) * (n + 2) ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
  have h1 : 2 * n + 2 ≤ (n + 1) * (n + 2) := by nlinarith
  omega

private theorem tri_inj {a b : ℕ} (h : a * (a + 1) / 2 = b * (b + 1) / 2) : a = b := by
  have heven (x : ℕ) : 2 ∣ x * (x + 1) := Nat.even_mul_succ_self x |>.two_dvd
  have h2 : a * (a + 1) = b * (b + 1) := by
    have ha := Nat.mul_div_cancel' (heven a)
    have hb := Nat.mul_div_cancel' (heven b)
    omega
  nlinarith

open Classical in
private theorem triSeries_sq_eq :
    triSeries ^ 2 = triSeriesSq + 2 * pairTriSeries := by
  ext n
  rw [pow_two, coeff_mul, map_add, coeff_ofNat_mul]
  simp only [triSeries, triSeriesSq, pairTriSeries, coeff_mk]
  let S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun x : ℕ × ℕ =>
    x.1 * (x.1 + 1) / 2 + x.2 * (x.2 + 1) / 2 = n
  have hbij : ∑ x ∈ Finset.antidiagonal n,
      (if ∃ k : ℕ, x.1 = k * (k + 1) / 2 then (1 : ℤ) else 0) *
      (if ∃ k : ℕ, x.2 = k * (k + 1) / 2 then (1 : ℤ) else 0) = (S.card : ℤ) := by
    have hprod : ∑ x ∈ Finset.antidiagonal n,
        (if ∃ k : ℕ, x.1 = k * (k + 1) / 2 then (1 : ℤ) else 0) *
        (if ∃ k : ℕ, x.2 = k * (k + 1) / 2 then (1 : ℤ) else 0) =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x : ℕ × ℕ =>
          (∃ k : ℕ, x.1 = k * (k + 1) / 2) ∧ (∃ k : ℕ, x.2 = k * (k + 1) / 2)),
          (1 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : ∃ k : ℕ, x.1 = k * (k + 1) / 2 <;>
        by_cases h2 : ∃ k : ℕ, x.2 = k * (k + 1) / 2 <;>
        simp [h1, h2]
    rw [hprod, show (S.card : ℤ) = ∑ _ ∈ S, (1 : ℤ) by simp]
    symm
    refine Finset.sum_bij (fun x _ => (x.1 * (x.1 + 1) / 2, x.2 * (x.2 + 1) / 2))
      (fun x hx => ?_) (fun x _ y _ hxy => ?_) (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal, S] at hx ⊢
      exact ⟨hx.2, ⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
    · simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (tri_inj hxy.1) (tri_inj hxy.2)
    · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rcases hp with ⟨hp1, ⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S]
      exact ⟨⟨tri_le_iff (by omega), tri_le_iff (by omega)⟩, by omega⟩
  rw [hbij]
  let Sdiag := S.filter fun x : ℕ × ℕ => x.1 = x.2
  let Slt := S.filter fun x : ℕ × ℕ => x.1 < x.2
  let Sgt := S.filter fun x : ℕ × ℕ => x.2 < x.1
  have hpart : S.card = Sdiag.card + Slt.card + Sgt.card := by
    have hd1 : Disjoint Sdiag Slt := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
    have hd2 : Disjoint (Sdiag ∪ Slt) Sgt := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h2 := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx1 with h | h
      · have h1 := (Finset.mem_filter.mp h).2; omega
      · have h1 := (Finset.mem_filter.mp h).2; omega
    have hu : S = (Sdiag ∪ Slt) ∪ Sgt := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Sdiag, Slt, Sgt]
      constructor
      · intro hx
        rcases lt_trichotomy x.1 x.2 with h | h | h
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hsym : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun x _ => x.swap) (fun x hx => ?_)
      (fun _ _ _ _ h => Prod.swap_injective h) (fun y hy => ?_)
    · rcases x with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.swap_prod_mk,
        S, Slt, Sgt] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, by omega⟩, hx.2⟩
    · rcases y with ⟨a, b⟩
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, Slt, Sgt] at hy ⊢
      exact ⟨⟨⟨hy.1.1.2, hy.1.1.1⟩, by omega⟩, hy.2⟩
  have hdiag : (Sdiag.card : ℤ) = if ∃ k : ℕ, n = k * (k + 1) then 1 else 0 := by
    by_cases h : ∃ k : ℕ, n = k * (k + 1)
    · rw [ite_eq_left h]
      obtain ⟨k, hk⟩ := h
      have hcard : Sdiag = {(k, k)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Prod.mk.injEq, S, Sdiag]
        constructor
        · rintro ⟨⟨_, hab⟩, rfl⟩
          have hev : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
          have h2 := Nat.mul_div_cancel' hev
          have heq : a * (a + 1) = k * (k + 1) := by omega
          have hak : a = k := by nlinarith
          exact ⟨hak, hak⟩
        · rintro ⟨ha, hb⟩
          rw [ha, hb]
          have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
          have h2 := Nat.mul_div_cancel' hev
          exact ⟨⟨⟨tri_le_iff (by omega), tri_le_iff (by omega)⟩, by omega⟩, rfl⟩
      rw [hcard, Finset.card_singleton, Nat.cast_one]
    · rw [ite_eq_right h]
      have hemp : Sdiag = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨a, b⟩ hx
        simp only [Finset.mem_filter, S, Sdiag] at hx
        rcases hx with ⟨⟨_, hab⟩, rfl⟩
        have hev : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
        have h2 := Nat.mul_div_cancel' hev
        exact h ⟨a, by omega⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hSlt : Slt = (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun x : ℕ × ℕ =>
      x.1 < x.2 ∧ x.1 * (x.1 + 1) / 2 + x.2 * (x.2 + 1) / 2 = n := by
    ext x
    simp only [Finset.mem_filter, S, Slt]
    tauto
  rw [hpart, hsym, Nat.cast_add, Nat.cast_add, hdiag, ← hSlt]
  ring

open Classical in
private theorem jacobiCubeSeries_sub_triSeries_even :
    ∃ Q : ℤ⟦X⟧, jacobiCubeSeries = triSeries + 2 * Q := by
  refine ⟨PowerSeries.mk fun n => (coeff n jacobiCubeSeries - coeff n triSeries) / 2, ?_⟩
  ext n
  rw [map_add, coeff_ofNat_mul, coeff_mk]
  have h2 : (2 : ℤ) ∣ coeff n jacobiCubeSeries - coeff n triSeries := by
    by_cases h : ∃ m : ℕ, n = m * (m + 1) / 2
    · obtain ⟨m, rfl⟩ := h
      have htri : m * (m + 1) / 2 = (m + 1).choose 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m]
      have hex : ∃ k : ℕ, m * (m + 1) / 2 = k * (k + 1) / 2 := ⟨m, rfl⟩
      rw [triSeries, coeff_mk, ite_eq_left hex, htri, coeff_jacobiCubeSeries_triangle]
      rcases Int.even_or_odd ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) with he | ho
      · exfalso
        have hodd : Odd ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) :=
          Odd.mul (Odd.pow (by decide : Odd (-1 : ℤ))) ⟨m, by ring⟩
        exact (Int.not_even_iff_odd.mpr hodd) he
      · obtain ⟨t, ht⟩ := ho
        exact ⟨t, by linarith⟩
    · rw [triSeries, coeff_mk, ite_eq_right h, coeff_jacobiCubeSeries_eq_zero]
      · simp
      · intro m hm
        exact h ⟨m, by
          rw [← hm, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (m + 1) m]⟩
  have hcancel := Int.mul_ediv_cancel' h2
  linarith

open Classical in
private theorem coeff_two_mul_triSeriesSq_pow_four (N : ℕ) :
    coeff (2 * N) (triSeriesSq ^ 4) = coeff N (triSeries ^ 4) := by
  have hmul : ∀ (A B : ℤ⟦X⟧),
      (∀ k, coeff (2 * k + 1) A = 0) → (∀ k, coeff (2 * k + 1) B = 0) →
      ∀ k, coeff (2 * k) (A * B) =
        ∑ x ∈ Finset.antidiagonal k, coeff (2 * x.1) A * coeff (2 * x.2) B := by
    intro A B hA hB k
    rw [coeff_mul]
    have hzero :
        ∀ x ∈ Finset.antidiagonal (2 * k), ¬ Even x.1 → coeff x.1 A * coeff x.2 B = 0 := by
      intro x _ hnot
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hnot
      rw [hj, hA j, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => Even x.1) (fun x hx hne => by
      by_contra hnot; exact hne (hzero x hx hnot))]
    refine Finset.sum_bij (fun x _ => (x.1 / 2, x.2 / 2)) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_) (fun p hp => ?_) (fun x hx => ?_)
    · rcases x with ⟨a, b⟩
      have hx' := Finset.mem_filter.mp hx
      have hsum : a + b = 2 * k := Finset.mem_antidiagonal.mp hx'.1
      obtain ⟨j, hj⟩ := hx'.2
      rw [Finset.mem_antidiagonal]
      omega
    · rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hs1 : a1 + b1 = 2 * k := Finset.mem_antidiagonal.mp hx'.1
      have hs2 : a2 + b2 = 2 * k := Finset.mem_antidiagonal.mp hy'.1
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨j1, hj1⟩ := hx'.2
      obtain ⟨j2, hj2⟩ := hy'.2
      exact Prod.ext (by omega) (by omega)
    · rcases p with ⟨a, b⟩
      rw [Finset.mem_antidiagonal] at hp
      refine ⟨(2 * a, 2 * b), ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), ⟨a, by omega⟩⟩
    · rcases x with ⟨a, b⟩
      have hx' := Finset.mem_filter.mp hx
      have hsum : a + b = 2 * k := Finset.mem_antidiagonal.mp hx'.1
      obtain ⟨j, hj⟩ := hx'.2
      have h1 : 2 * (a / 2) = a := by omega
      have h2 : 2 * (b / 2) = b := by omega
      rw [h1, h2]
  have hodd1 (k : ℕ) : coeff (2 * k + 1) triSeriesSq = 0 := by
    rw [triSeriesSq, coeff_mk, ite_eq_right]
    rintro ⟨j, hj⟩
    have hev : Even (j * (j + 1)) := Nat.even_mul_succ_self j
    rw [← hj] at hev
    exact (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩) hev
  have hodd2 (k : ℕ) : coeff (2 * k + 1) (triSeriesSq ^ 2) = 0 := by
    rw [pow_two, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hb : Odd x.2 := ⟨k - a, by omega⟩
      obtain ⟨b, hb'⟩ := hb
      rw [hb', hodd1 b, mul_zero]
    · rw [ha, hodd1 a, zero_mul]
  have heven1 (k : ℕ) : coeff (2 * k) triSeriesSq = coeff k triSeries := by
    simp only [triSeriesSq, triSeries, coeff_mk]
    have hiff : (∃ j : ℕ, 2 * k = j * (j + 1)) ↔ (∃ j : ℕ, k = j * (j + 1) / 2) :=
      ⟨fun ⟨j, hj⟩ => ⟨j, by
        have hev := (Nat.even_mul_succ_self j).two_dvd
        have := Nat.mul_div_cancel' hev; omega⟩,
      fun ⟨j, hj⟩ => ⟨j, by
        have hev := (Nat.even_mul_succ_self j).two_dvd
        have := Nat.mul_div_cancel' hev; omega⟩⟩
    exact if_congr hiff rfl rfl
  have heven2 (k : ℕ) : coeff (2 * k) (triSeriesSq ^ 2) = coeff k (triSeries ^ 2) := by
    rw [pow_two, pow_two, hmul triSeriesSq triSeriesSq hodd1 hodd1 k, coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [heven1 x.1, heven1 x.2]
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_add,
    hmul (triSeriesSq ^ 2) (triSeriesSq ^ 2) hodd2 hodd2 N, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [heven2 x.1, heven2 x.2]

open Classical in
/-- For `N ≡ 3 (mod 4)`, `coeff N (triSeriesSq * pairTriSeries)` is even, proved via the
bijection with `{(x, y, e) | Odd x, Odd y, 0 < e, x^2 + y^2 + 4 e^2 = 4 N + 2}` and the
fixed-point-free involution `(x, y, e) ↦ (y, x, e)`. -/
private theorem even_coeff_triSeriesSq_mul_pairTriSeries {N : ℕ} (hN : N % 4 = 3) :
    (2 : ℤ) ∣ coeff N (triSeriesSq * pairTriSeries) := by
  let B := 4 * N + 3
  let T := ((Finset.range B ×ˢ Finset.range B) ×ˢ Finset.range B).filter
    fun t : (ℕ × ℕ) × ℕ => Odd t.1.1 ∧ Odd t.1.2 ∧ 0 < t.2 ∧
      t.1.1 ^ 2 + t.1.2 ^ 2 + 4 * t.2 ^ 2 = 4 * N + 2
  let S := ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1)).filter
    fun s : (ℕ × ℕ) × ℕ => s.1.2 < s.2 ∧
      s.1.1 * (s.1.1 + 1) + s.1.2 * (s.1.2 + 1) / 2 + s.2 * (s.2 + 1) / 2 = N
  have hcoeff : coeff N (triSeriesSq * pairTriSeries) = (S.card : ℤ) := by
    rw [coeff_mul]
    simp only [triSeriesSq, pairTriSeries, coeff_mk]
    let A := (Finset.antidiagonal N).filter fun x : ℕ × ℕ => ∃ a : ℕ, x.1 = a * (a + 1)
    have hsum1 : ∑ x ∈ Finset.antidiagonal N,
        (if ∃ k : ℕ, x.1 = k * (k + 1) then (1 : ℤ) else 0) *
          (((Finset.range (x.2 + 1) ×ˢ Finset.range (x.2 + 1)).filter fun y : ℕ × ℕ =>
            y.1 < y.2 ∧ y.1 * (y.1 + 1) / 2 + y.2 * (y.2 + 1) / 2 = x.2).card : ℤ) =
        ∑ x ∈ A,
          (((Finset.range (x.2 + 1) ×ˢ Finset.range (x.2 + 1)).filter fun y : ℕ × ℕ =>
          y.1 < y.2 ∧ y.1 * (y.1 + 1) / 2 + y.2 * (y.2 + 1) / 2 = x.2).card : ℤ) := by
      rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => ∃ a : ℕ, x.1 = a * (a + 1))
        (fun x _ hne => by
          by_contra hnot
          exact hne (by rw [ite_eq_right hnot, zero_mul]))]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ite_eq_left (Finset.mem_filter.mp hx).2, one_mul]
    rw [hsum1, ← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p hp =>
      ((Nat.find (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2, p.2.1), p.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨x1, x2⟩, ⟨b, c⟩⟩ hp
      have hx := (Finset.mem_sigma.mp hp).1
      have hbc := (Finset.mem_sigma.mp hp).2
      have hx' := Finset.mem_filter.mp hx
      have hspec := Nat.find_spec hx'.2
      have hbc' := Finset.mem_filter.mp hbc
      have h12 : x1 + x2 = N := Finset.mem_antidiagonal.mp hx'.1
      dsimp only at hspec hbc'
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S]
      refine ⟨⟨⟨tri_le_iff (by omega), tri_le_iff (by omega)⟩, tri_le_iff (by omega)⟩,
        hbc'.2.1, by omega⟩
    · rintro ⟨⟨x1, x2⟩, ⟨b1, c1⟩⟩ hp1 ⟨⟨y1, y2⟩, ⟨b2, c2⟩⟩ hp2 heq
      simp only [Prod.mk.injEq] at heq
      have hx := (Finset.mem_sigma.mp hp1).1
      have hy := (Finset.mem_sigma.mp hp2).1
      have hsp1 := Nat.find_spec (Finset.mem_filter.mp hx).2
      have hsp2 := Nat.find_spec (Finset.mem_filter.mp hy).2
      have h12 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h22 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      dsimp only at hsp1 hsp2 h12 h22
      have hxy1 : x1 = y1 := by rw [hsp1, hsp2, heq.1.1]
      have hxy2 : x2 = y2 := by omega
      apply Sigma.ext
      · exact Prod.ext hxy1 hxy2
      · subst hxy1; subst hxy2; exact heq_of_eq (Prod.ext heq.1.2 heq.2)
    · rintro ⟨⟨a, b⟩, c⟩ hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hs
      rcases hs with ⟨_, hbc, hsum⟩
      let x1 := a * (a + 1)
      let x2 := b * (b + 1) / 2 + c * (c + 1) / 2
      have hxA : (x1, x2) ∈ A := by
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, A, x1, x2]
        exact ⟨by omega, ⟨a, rfl⟩⟩
      refine ⟨⟨(x1, x2), (b, c)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          x2]
        exact ⟨hxA, ⟨⟨tri_le_iff (by omega), tri_le_iff (by omega)⟩, hbc, trivial⟩⟩
      · have hfind : Nat.find (Finset.mem_filter.mp hxA).2 = a := by
          have hsp := Nat.find_spec (Finset.mem_filter.mp hxA).2
          change x1 = _ at hsp
          dsimp only [x1] at hsp
          nlinarith
        simp [hfind]
  -- Bijection between `S` and `T`.
  have hST : S.card = T.card := by
    refine Finset.card_bij
      (fun s _ =>
        let u := s.2 - s.1.2
        let v := s.1.2 + s.2 + 1
        if Even u then ((2 * s.1.1 + 1, v), u / 2) else ((2 * s.1.1 + 1, u), v / 2))
      ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c⟩ hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hs
      rcases hs with ⟨_, hbc, hsum⟩
      have hevb := Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
      have hevc := Nat.mul_div_cancel' (Nat.even_mul_succ_self c).two_dvd
      have h4 : (2 * a + 1) ^ 2 + (c - b) ^ 2 + (b + c + 1) ^ 2 = 4 * N + 2 := by
        have hcb : (c - b : ℤ) ^ 2 + (b + c + 1 : ℤ) ^ 2 =
            2 * ((b : ℤ) * (b + 1) + (c : ℤ) * (c + 1)) + 1 := by ring
        have ha : (2 * (a : ℤ) + 1) ^ 2 = 4 * ((a : ℤ) * (a + 1)) + 1 := by ring
        zify [hbc.le]
        have hsumZ : (a : ℤ) * (a + 1) + (b * (b + 1) / 2 : ℕ) +
            (c * (c + 1) / 2 : ℕ) = N := by
          exact_mod_cast hsum
        have hevbZ : 2 * ((b * (b + 1) / 2 : ℕ) : ℤ) = (b : ℤ) * (b + 1) := by
          exact_mod_cast hevb
        have hevcZ : 2 * ((c * (c + 1) / 2 : ℕ) : ℤ) = (c : ℤ) * (c + 1) := by
          exact_mod_cast hevc
        linarith
      have hopp : Even (c - b) ↔ Odd (b + c + 1) := by
        have hsum_uv : (c - b) + (b + c + 1) = 2 * c + 1 := by omega
        constructor
        · rintro ⟨k, hk⟩; exact ⟨c - k, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨c - k, by omega⟩
      by_cases he : Even (c - b)
      · rw [ite_eq_left he]
        have hoddv : Odd (b + c + 1) := hopp.mp he
        obtain ⟨e, he'⟩ := he
        have hediv : (c - b) / 2 = e := by omega
        have hepos : 0 < e := by omega
        have hsq : (2 * a + 1) ^ 2 + (b + c + 1) ^ 2 + 4 * e ^ 2 = 4 * N + 2 := by
          rw [he'] at h4; linarith
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T, B, hediv]
        refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩,
          ⟨a, rfl⟩, hoddv, hepos, hsq⟩
      · rw [ite_eq_right he]
        have hoddu : Odd (c - b) := Nat.not_even_iff_odd.mp he
        have hevv : Even (b + c + 1) := by
          by_contra hnv
          exact he (hopp.mpr (Nat.not_even_iff_odd.mp hnv))
        obtain ⟨e, he'⟩ := hevv
        have hediv : (b + c + 1) / 2 = e := by omega
        have hepos : 0 < e := by omega
        have hsq : (2 * a + 1) ^ 2 + (c - b) ^ 2 + 4 * e ^ 2 = 4 * N + 2 := by
          rw [he'] at h4; linarith
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T, B, hediv]
        refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩,
          ⟨a, rfl⟩, hoddu, hepos, hsq⟩
    · rintro ⟨⟨a1, b1⟩, c1⟩ h1 ⟨⟨a2, b2⟩, c2⟩ h2 heq
      simp only [Finset.mem_filter, S] at h1 h2
      have hbc1 : b1 < c1 := h1.2.1
      have hbc2 : b2 < c2 := h2.2.1
      by_cases he1 : Even (c1 - b1) <;> by_cases he2 : Even (c2 - b2)
      · rw [ite_eq_left he1, ite_eq_left he2] at heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e1, he1'⟩ := he1; obtain ⟨e2, he2'⟩ := he2
        ext <;> dsimp <;> omega
      · rw [ite_eq_left he1, ite_eq_right he2] at heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e1, he1'⟩ := he1
        have hev2 : Even (b2 + c2 + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he2; exact ⟨c2 - k, by omega⟩
        obtain ⟨e2, he2'⟩ := hev2
        omega
      · rw [ite_eq_right he1, ite_eq_left he2] at heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e2, he2'⟩ := he2
        have hev1 : Even (b1 + c1 + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he1; exact ⟨c1 - k, by omega⟩
        obtain ⟨e1, he1'⟩ := hev1
        omega
      · rw [ite_eq_right he1, ite_eq_right he2] at heq
        simp only [Prod.mk.injEq] at heq
        have hev1 : Even (b1 + c1 + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he1; exact ⟨c1 - k, by omega⟩
        have hev2 : Even (b2 + c2 + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he2; exact ⟨c2 - k, by omega⟩
        obtain ⟨e1, he1'⟩ := hev1; obtain ⟨e2, he2'⟩ := hev2
        ext <;> dsimp <;> omega
    · rintro ⟨⟨x, y⟩, e⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T] at ht
      rcases ht with ⟨_, ⟨a, rfl⟩, ⟨j, rfl⟩, hepos, hsq⟩
      let u := min (2 * j + 1) (2 * e)
      let v := max (2 * j + 1) (2 * e)
      have huv : u < v := by
        dsimp only [u, v]
        rcases lt_trichotomy (2 * j + 1) (2 * e) with h | h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · omega
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hpar : Even (v - u - 1) ∧ Even (v + u - 1) := by
        dsimp only [u, v]
        rcases le_or_gt (2 * j + 1) (2 * e) with h | h
        · rw [min_eq_left h, max_eq_right h]
          exact ⟨⟨e - j - 1, by omega⟩, ⟨e + j, by omega⟩⟩
        · rw [min_eq_right h.le, max_eq_left h.le]
          exact ⟨⟨j - e, by omega⟩, ⟨j + e, by omega⟩⟩
      let b := (v - u - 1) / 2
      let c := (v + u - 1) / 2
      have hcb : c - b = u := by
        obtain ⟨k1, hk1⟩ := hpar.1; obtain ⟨k2, hk2⟩ := hpar.2
        dsimp only [b, c]; omega
      have hbc_add : b + c + 1 = v := by
        obtain ⟨k1, hk1⟩ := hpar.1; obtain ⟨k2, hk2⟩ := hpar.2
        dsimp only [b, c]; omega
      have hbc : b < c := by omega
      have hsum : a * (a + 1) + b * (b + 1) / 2 + c * (c + 1) / 2 = N := by
        have huv_sq : u ^ 2 + v ^ 2 = (2 * j + 1) ^ 2 + 4 * e ^ 2 := by
          dsimp only [u, v]
          rcases le_or_gt (2 * j + 1) (2 * e) with h | h
          · rw [min_eq_left h, max_eq_right h]; ring
          · rw [min_eq_right h.le, max_eq_left h.le]; ring
        have hbc_id : (c - b : ℤ) ^ 2 + (b + c + 1 : ℤ) ^ 2 =
            2 * ((b : ℤ) * (b + 1) + (c : ℤ) * (c + 1)) + 1 := by ring
        have hevb := Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
        have hevc := Nat.mul_div_cancel' (Nat.even_mul_succ_self c).two_dvd
        have hbc_nat : u ^ 2 + v ^ 2 = 2 * (b * (b + 1) + c * (c + 1)) + 1 := by
          rw [← hcb, ← hbc_add]; zify [hbc.le]; linarith
        have ha_sq : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
        omega
      refine ⟨((a, b), c), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S]
        refine ⟨⟨⟨tri_le_iff (by omega), tri_le_iff (by omega)⟩,
          tri_le_iff (by omega)⟩, hbc, hsum⟩
      · rw [hcb, hbc_add]
        dsimp only [u, v]
        rcases lt_or_gt_of_ne (show 2 * j + 1 ≠ 2 * e by omega) with h | h
        · rw [min_eq_left h.le, max_eq_right h.le,
            ite_eq_right (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)]
          simp [show 2 * e / 2 = e by omega]
        · rw [min_eq_right h.le, max_eq_left h.le, ite_eq_left ⟨e, by omega⟩]
          simp [show 2 * e / 2 = e by omega]
  -- Fixed-point-free involution `(x, y, e) ↦ (y, x, e)` on `T`.
  have hevenT : Even T.card := by
    let Tlt := T.filter fun t : (ℕ × ℕ) × ℕ => t.1.1 < t.1.2
    let Tgt := T.filter fun t : (ℕ × ℕ) × ℕ => t.1.2 < t.1.1
    have hnofix : ∀ t ∈ T, t.1.1 ≠ t.1.2 := by
      rintro ⟨⟨x, y⟩, e⟩ ht hxy
      simp only [Finset.mem_filter, T] at ht
      rcases ht with ⟨_, ⟨a, rfl⟩, _, _, hsq⟩
      dsimp only at hxy
      rw [← hxy] at hsq
      have hmod : (2 * a + 1) ^ 2 + 2 * e ^ 2 = 2 * N + 1 := by linarith
      have hx8 : ((2 * a + 1) ^ 2) % 8 = 1 := by
        have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
        obtain ⟨k, hk⟩ := Nat.even_mul_succ_self a
        omega
      have he4 : (e ^ 2) % 4 = 0 ∨ (e ^ 2) % 4 = 1 := by
        rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left
          rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]
          omega
        · right
          rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
          omega
      omega
    have hdisj : Disjoint Tlt Tgt := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hunion : T = Tlt ∪ Tgt := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Tlt, Tgt]
      constructor
      · intro ht
        have hne := hnofix t ht
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hsym : Tgt.card = Tlt.card := by
      refine Finset.card_bij (fun t _ => (t.1.swap, t.2)) (fun t ht => ?_)
        (fun t1 _ t2 _ h => ?_) (fun t ht => ?_)
      · rcases t with ⟨⟨x, y⟩, e⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.swap_prod_mk,
          T, Tlt, Tgt] at ht ⊢
        refine ⟨⟨⟨⟨ht.1.1.1.2, ht.1.1.1.1⟩, ht.1.1.2⟩, ht.1.2.2.1, ht.1.2.1,
          ht.1.2.2.2.1, by linarith [ht.1.2.2.2.2]⟩, ht.2⟩
      · rcases t1 with ⟨⟨x1, y1⟩, e1⟩; rcases t2 with ⟨⟨x2, y2⟩, e2⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2
      · rcases t with ⟨⟨x, y⟩, e⟩
        refine ⟨((y, x), e), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, T, Tlt, Tgt] at ht ⊢
        refine ⟨⟨⟨⟨ht.1.1.1.2, ht.1.1.1.1⟩, ht.1.1.2⟩, ht.1.2.2.1, ht.1.2.1,
          ht.1.2.2.2.1, by linarith [ht.1.2.2.2.2]⟩, ht.2⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsym]
    exact ⟨Tlt.card, rfl⟩
  rw [hcoeff, hST]
  obtain ⟨k, hk⟩ := hevenT
  exact ⟨k, by rw [hk]; push_cast; ring⟩

/-- For `N ≡ 3 (mod 4)`, `8 ∣ coeff N (triSeries ^ 4)`. -/
private theorem dvd_eight_coeff_triSeries_pow_four {N : ℕ} (hN : N % 4 = 3) :
    (8 : ℤ) ∣ coeff N (triSeries ^ 4) := by
  have hexp : triSeries ^ 4 =
      triSeriesSq ^ 2 + 4 * (triSeriesSq * pairTriSeries) + 4 * pairTriSeries ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, triSeries_sq_eq]
    ring
  rw [hexp, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul]
  have hodd : Odd N := ⟨N / 2, by omega⟩
  have h1 : coeff N (triSeriesSq ^ 2) = 0 := by
    rw [pow_two, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have htri_even (k : ℕ) (hk : Odd k) : coeff k triSeriesSq = 0 := by
      rw [triSeriesSq, coeff_mk, ite_eq_right]
      rintro ⟨j, hj⟩
      exact (Nat.not_even_iff_odd.mpr hk) (hj ▸ Nat.even_mul_succ_self j)
    rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ho
    · have hb : Odd x.2 := ⟨N / 2 - a, by omega⟩
      rw [htri_even x.2 hb, mul_zero]
    · rw [htri_even x.1 ho, zero_mul]
  have h2 : (2 : ℤ) ∣ coeff N (triSeriesSq * pairTriSeries) :=
    even_coeff_triSeriesSq_mul_pairTriSeries hN
  have h3 : (2 : ℤ) ∣ coeff N (pairTriSeries ^ 2) := by
    rw [pow_two, coeff_mul]
    let S := Finset.antidiagonal N
    let Slt := S.filter fun x : ℕ × ℕ => x.1 < x.2
    have hdisj : Disjoint Slt (Slt.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_image] at h2; obtain ⟨⟨a, b⟩, hy, rfl⟩ := h2
      have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp hy).2
      simp only [Prod.swap_prod_mk] at ha
      omega
    have hu : S = Slt ∪ Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_antidiagonal,
        S, Slt, Prod.mk.injEq, Prod.exists, Prod.swap_prod_mk]
      constructor
      · intro hab
        rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inl ⟨hab, h⟩
        · omega
        · exact Or.inr ⟨b, a, ⟨by omega, h⟩, rfl, rfl⟩
      · rintro (⟨hab, _⟩ | ⟨x, y, ⟨hxy, _⟩, rfl, rfl⟩) <;> omega
    rw [show ∑ x ∈ S, coeff x.1 pairTriSeries * coeff x.2 pairTriSeries =
        2 * ∑ x ∈ Slt, coeff x.1 pairTriSeries * coeff x.2 pairTriSeries by
      rw [hu, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h),
        two_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]]
    exact dvd_mul_right 2 _
  rw [h1, zero_add]
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  exact ⟨a + b, by rw [ha, hb]; ring⟩

/-- `generalizedTau 24 (24 * m + 7) ≡ 0 [ZMOD 8]`. -/
private theorem ramanujanTau_24_mul_add_seven_modEq_eight (m : ℕ) :
    generalizedTau 24 (24 * m + 7) ≡ 0 [ZMOD 8] := by
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast,
    show 24 * m + 7 = (24 * m + 6) + 1 by omega, coeff_succ_X_mul,
    show (24 : ℕ) = 3 * 8 by decide, pow_mul, pentagonalSeries_pow_three]
  obtain ⟨Q, hQ⟩ := jacobiCubeSeries_sub_triSeries_even
  have hpow4 : (8 : ℤ) ∣ coeff (24 * m + 6) (jacobiCubeSeries ^ 8 - triSeriesSq ^ 4) := by
    have hstep1 : jacobiCubeSeries ^ 4 - triSeries ^ 4 =
        8 * (triSeries ^ 3 * Q + 3 * triSeries ^ 2 * Q ^ 2 +
          4 * triSeries * Q ^ 3 + 2 * Q ^ 4) := by
      rw [hQ]; exact add_two_mul_pow_four ℤ⟦X⟧ triSeries Q
    have hstep2 : (triSeries ^ 2) ^ 4 - triSeriesSq ^ 4 =
        8 * (triSeriesSq ^ 3 * pairTriSeries + 3 * triSeriesSq ^ 2 * pairTriSeries ^ 2 +
          4 * triSeriesSq * pairTriSeries ^ 3 + 2 * pairTriSeries ^ 4) := by
      rw [triSeries_sq_eq]; exact add_two_mul_pow_four ℤ⟦X⟧ triSeriesSq pairTriSeries
    have hdiff : jacobiCubeSeries ^ 8 - triSeriesSq ^ 4 =
        (jacobiCubeSeries ^ 4 - triSeries ^ 4) * (jacobiCubeSeries ^ 4 + triSeries ^ 4) +
          ((triSeries ^ 2) ^ 4 - triSeriesSq ^ 4) := by ring
    rw [hdiff, hstep1, hstep2, map_add, mul_assoc, coeff_ofNat_mul, coeff_ofNat_mul]
    exact dvd_add (dvd_mul_right 8 _) (dvd_mul_right 8 _)
  have hmain : (8 : ℤ) ∣ coeff (24 * m + 6) (triSeriesSq ^ 4) := by
    rw [show 24 * m + 6 = 2 * (12 * m + 3) by omega, coeff_two_mul_triSeriesSq_pow_four]
    exact dvd_eight_coeff_triSeries_pow_four (by omega)
  rw [Int.modEq_zero_iff_dvd]
  have hadd : coeff (24 * m + 6) (jacobiCubeSeries ^ 8) =
      coeff (24 * m + 6) (jacobiCubeSeries ^ 8 - triSeriesSq ^ 4) +
        coeff (24 * m + 6) (triSeriesSq ^ 4) := by
    rw [map_sub]; ring
  rw [hadd]
  exact dvd_add hpow4 hmain

end GeneralizedTauRegularPartitionComplete

open GeneralizedTauRegularPartitionComplete in
/-- **Parity of $\tau_{14}$ and $\tau_6$ at odd arguments.** Let $\tau_k(m)$ be the generalized
tau function, the coefficient of $q^m$ in $q \prod_{j \ge 1} (1 - q^j)^k$, and let $R_8(n)$ be
the number of partitions of $n$ in which no part is divisible by $8$. For every positive integer
$n$: (a) $\tau_{14}(2n + 1) \equiv R_8(n) \pmod 2$; (b) $\tau_6(2n + 1)$ is odd if and only if
$n$ is a triangular number, that is, $n = m(m + 1)/2$ for some natural number $m$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 4 (`integers-2024-A39-thm-4`). -/
public theorem generalizedTau_fourteen_six_odd_index_mod_two (n : ℕ) (hn : 0 < n) :
    generalizedTau 14 (2 * n + 1) ≡ ((Nat.Partition.restricted (n) (¬ 8 ∣ ·)).card : ℤ) [ZMOD 2] ∧
      (Odd (generalizedTau 6 (2 * n + 1)) ↔ ∃ m : ℕ, n = m * (m + 1) / 2) := by
  refine ⟨?_, ?_⟩
  · have h1 := generalizedTau_two_mul_modEq_two 7 n
    have h2 := card_two_pow_regular_modEq_generalizedTau 3 (by decide) n
    norm_num at h1 h2
    exact h1.trans h2.symm
  · have h1 := generalizedTau_two_mul_modEq_two 3 n
    have h2 := card_two_pow_regular_modEq_generalizedTau 2 (by decide) n
    norm_num at h1 h2
    have hmod : generalizedTau 6 (2 * n + 1) ≡
        ((Nat.Partition.restricted n (¬ 4 ∣ ·)).card : ℤ) [ZMOD 2] := h1.trans h2.symm
    have hodd : Odd (generalizedTau 6 (2 * n + 1)) ↔
        Odd (Nat.Partition.restricted n (¬ 4 ∣ ·)).card := by
      rw [← Int.odd_natCast]
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨k, hk⟩ := hmod
      constructor <;> rintro ⟨t, ht⟩
      · exact ⟨t + k, by linarith⟩
      · exact ⟨t - k, by linarith⟩
    exact hodd.trans (odd_card_four_regular_iff_triangular n hn)

open GeneralizedTauRegularPartitionComplete in
/-- **9-regular partitions modulo 3 and the divisor sum.** Let $R_9(m)$ denote the number of
partitions of $m$ in which no part is divisible by $9$, and let $\sigma(m)$ be the sum of the
positive divisors of $m$. For every positive integer $n$, $R_9(n) \equiv \sigma(3n + 1) \pmod 3$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Corollary 2 (`integers-2024-A39-cor-2`). -/
public theorem card_nine_regular_modEq_sigma (n : ℕ) (hn : 0 < n) :
    ((Nat.Partition.restricted (n) (¬ 9 ∣ ·)).card : ℤ)
        ≡ (ArithmeticFunction.sigma 1 (3 * n + 1) : ℤ) [ZMOD 3] := by
  have h1 := ramanujanTau_succ_modEq_nine_regular (3 * n) (by omega)
  rw [ite_eq_left (dvd_mul_right 3 n), Nat.mul_div_cancel_left n (by decide : 0 < 3)] at h1
  exact h1.symm.trans (tau_three_mul_add_one_modEq_sigma n)

open GeneralizedTauRegularPartitionComplete in
/-- **Ramanujan's tau function modulo divisors of $24$.** Let $\tau(n) = \tau_{24}(n)$ be
Ramanujan's tau function, the generalized tau function with $k = 24$. For every integer
$m \ge 0$: $\tau(24m + r + 1) \equiv 0 \pmod{24}$ for $r \in \{1, 5, 7, 11, 13, 17, 19, 23\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 6$ for $r \in \{4, 20\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 8$ for $r \in \{3, 6, 9, 15\}$;
$\tau(24m + r + 1) \equiv 0 \pmod 3$ for $r \in \{8, 16\}$; and
$\tau(24m + 13) \equiv 0 \pmod 2$.

The paper prints the moduli of the second, fourth and fifth congruences as $12$, $6$ and $4$,
which is false (for instance $\tau(5) = 4830$ is not divisible by $12$); the moduli used for
these three are $24/\gcd(r, 24)$, which the paper's Proposition 2.4 at $k = 24$ gives. The first
and third congruences are as printed.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Proposition 4 (`integers-2024-A39-prop-4`). -/
public theorem ramanujanTau_modEq_divisors_twentyfour (m : ℕ) :
    (∀ r ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
        generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 24]) ∧
      (∀ r ∈ ({4, 20} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 6]) ∧
      (∀ r ∈ ({3, 9, 6, 15} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 8]) ∧
      (∀ r ∈ ({8, 16} : Finset ℕ), generalizedTau 24 (24 * m + r + 1) ≡ 0 [ZMOD 3]) ∧
      generalizedTau 24 (24 * m + 13) ≡ 0 [ZMOD 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hcop : Nat.gcd r 24 = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 1 (by decide) (by decide)
      r hcop
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 4 (by decide) (by decide)
        1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 4 (by decide) (by decide)
        5 (by decide)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3 (by decide) (by decide)
        1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3 (by decide) (by decide)
        3 (by decide)
    · exact ramanujanTau_24_mul_add_seven_modEq_eight m
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 3 (by decide) (by decide)
        5 (by decide)
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 8 (by decide) (by decide)
        1 (by decide)
    · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 8 (by decide) (by decide)
        2 (by decide)
  · simpa using generalizedTau_modEq_zero_of_coprime m 24 (by decide) 12 (by decide) (by decide)
      1 (by decide)

end

end MetaMathlibExt
