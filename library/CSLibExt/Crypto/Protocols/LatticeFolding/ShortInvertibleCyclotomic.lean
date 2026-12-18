/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.AjtaiRelaxedBinding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Short elements are invertible in partially splitting cyclotomic rings

For powers of two `d ≥ κ > 1` and a prime `q ≡ 2κ + 1 (mod 4κ)`, the polynomial `X^d + 1`
factors over `ZMod q` into `κ` irreducible polynomials of degree `d / κ`, every nonzero element
of `(ZMod q)[X]/(X^d + 1)` whose centered coefficients all have absolute value below
`q^(1/κ) / √κ` is a unit, and a finite set whose differences are all that short is a strong
sampling set.

## References

* Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
  Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018).
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid

namespace Cslib.Crypto.Protocols.LatticeFolding

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons]

/-! ### Part 1: Irreducibility of `X ^ (2 ^ a) - C c` over fields with `√(-1)` and non-square `c` -/

private lemma X_sq_sub_C_irreducible {F : Type*} [Field F] {c : F} (hc : ¬ IsSquare c) :
    Irreducible (X ^ 2 - C c) := by
  have hdeg : (X ^ 2 - C c).natDegree = 2 := by compute_degree!
  have hne0 : (X ^ 2 - C c) ≠ 0 := fun h => by simp [h] at hdeg
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => hne0 (by simp [hab, h])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, isUnit_iff_ne_zero.mpr (fun h => ha0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])),
        (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, isUnit_iff_ne_zero.mpr (fun h => hb0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])),
          (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
      · have ha1 : a.natDegree = 1 := by omega
        exfalso
        apply hc
        let r : F := -(a.coeff 0) / a.coeff 1
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have haroot : a.eval r = 0 := by
          rw [Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1)]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hlc]
          ring
        have hroot : (X ^ 2 - C c).eval r = 0 := by
          rw [hab, eval_mul, haroot, zero_mul]
        simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
        exact ⟨r, by rw [← hroot, sq]⟩

private lemma root_not_isSquare_adjoinRoot_sq {F : Type*} [Field F] (_h2 : (2 : F) ≠ 0)
    {i₀ c : F} (hi₀ : i₀ ^ 2 = -1) (hc : ¬ IsSquare c) :
    letI : Fact (Irreducible (X ^ 2 - C c)) := ⟨X_sq_sub_C_irreducible hc⟩
    ¬ IsSquare (AdjoinRoot.root (X ^ 2 - C c)) := by
  have : Fact (Irreducible (X ^ 2 - C c)) := ⟨X_sq_sub_C_irreducible hc⟩
  set f : F[X] := X ^ 2 - C c
  set E := AdjoinRoot f
  set y : E := AdjoinRoot.root f
  intro ⟨z, hz⟩
  have hdeg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf_monic : f.Monic := by dsimp [f]; exact monic_X_pow_sub_C c (by norm_num)
  obtain ⟨p₀, hp₀⟩ := AdjoinRoot.mk_surjective z
  let p := p₀ %ₘ f
  have hp_deg : p.natDegree < 2 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_deg' := Polynomial.degree_modByMonic_lt p₀ hf_monic
      change p.degree < f.degree at hp_deg'
      rw [Polynomial.degree_eq_natDegree hp0,
        Polynomial.degree_eq_natDegree hf_monic.ne_zero, hdeg] at hp_deg'
      exact WithBot.coe_lt_coe.mp hp_deg'
  let u : F := p.coeff 0
  let v : F := p.coeff 1
  have hp_eq : p = C u + C v * X := by
    have h := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)
    rw [h]
    ring
  have hz_eq : AdjoinRoot.mk f p₀ = algebraMap F E u + algebraMap F E v * y := by
    have hmk : AdjoinRoot.mk f p = AdjoinRoot.mk f p₀ := by
      simpa [p, AdjoinRoot.modByMonicHom_mk] using
        AdjoinRoot.mk_leftInverse hf_monic (AdjoinRoot.mk f p₀)
    rw [← hmk, hp_eq, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  have hy2 : y ^ 2 = algebraMap F E c := by
    have hroot : eval₂ (algebraMap F E) y f = 0 := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot
    exact hroot
  have hz2 : (AdjoinRoot.mk f p₀) ^ 2 =
      AdjoinRoot.mk f (C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X) := by
    rw [hz_eq]
    calc (algebraMap F E u + algebraMap F E v * y) ^ 2
        = algebraMap F E (u ^ 2) + algebraMap F E (v ^ 2) * y ^ 2 +
            algebraMap F E (2 * u * v) * y := by
          simp only [map_mul, map_pow, map_ofNat]
          ring
      _ = algebraMap F E (u ^ 2 + v ^ 2 * c) + algebraMap F E (2 * u * v) * y := by
          rw [hy2]
          simp only [map_add, map_mul]
      _ = AdjoinRoot.mk f (C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X) := by
          dsimp [E, y]
          simp only [AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.root,
            ← map_mul, ← map_add]
  have hpoly_eq : C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X = X := by
    have hz_sq : AdjoinRoot.mk f p₀ ^ 2 = y := by
      rw [hp₀, sq, ← hz]
    have hmk_eq :
        AdjoinRoot.mk f (C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X) = AdjoinRoot.mk f X := by
      rw [← hz2, hz_sq]
      rfl
    have hmod := congrArg (AdjoinRoot.modByMonicHom hf_monic) hmk_eq
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk] at hmod
    have h1 : (C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X) %ₘ f =
        C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X := by
      rw [Polynomial.modByMonic_eq_self_iff hf_monic,
        Polynomial.degree_eq_natDegree hf_monic.ne_zero, hdeg]
      have hd : (C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X).natDegree ≤ 1 := by compute_degree!
      by_cases h0 : C (u ^ 2 + v ^ 2 * c) + C (2 * u * v) * X = 0
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)
    have h2' : X %ₘ f = X := by
      rw [Polynomial.modByMonic_eq_self_iff hf_monic,
        Polynomial.degree_eq_natDegree hf_monic.ne_zero, hdeg,
        Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    rw [h1, h2'] at hmod
    exact hmod
  have hcoeff0 : u ^ 2 + v ^ 2 * c = 0 := by
    have h := congrArg (fun q : F[X] => q.coeff 0) hpoly_eq
    simpa only [coeff_add, coeff_C_zero, coeff_mul_X_zero, coeff_X_zero, add_zero] using h
  have hcoeff1 : 2 * u * v = 1 := by
    have h := congrArg (fun q : F[X] => q.coeff 1) hpoly_eq
    simpa only [coeff_add, coeff_C_succ, coeff_mul_X, coeff_C_zero, coeff_X_one, zero_add] using h
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, mul_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  apply hc
  refine ⟨i₀ * u / v, ?_⟩
  have hc_eq : c = -(u ^ 2) / v ^ 2 := by
    have h := eq_neg_of_add_eq_zero_left hcoeff0
    field_simp [hv0]
    linear_combination h
  rw [hc_eq]
  symm
  calc (i₀ * u / v) * (i₀ * u / v) = i₀ ^ 2 * u ^ 2 / v ^ 2 := by ring
    _ = -1 * u ^ 2 / v ^ 2 := by rw [hi₀]
    _ = -(u ^ 2) / v ^ 2 := by ring

private lemma X_pow_two_pow_sub_C_irreducible (a : ℕ) :
    ∀ {F : Type*} [Field F], (2 : F) ≠ 0 →
      (∃ i₀ : F, i₀ ^ 2 = -1) → ∀ {c : F}, ¬ IsSquare c →
      Irreducible (X ^ (2 ^ a) - C c) := by
  induction a with
  | zero =>
    intro F _ _ _ c _
    have hdeg : (X ^ (2 ^ 0) - C c).degree = 1 := by compute_degree!
    exact irreducible_of_degree_eq_one hdeg
  | succ a ih =>
    intro F _ h2 ⟨i₀, hi₀⟩ c hc
    have : Fact (Irreducible (X ^ 2 - C c)) := ⟨X_sq_sub_C_irreducible hc⟩
    set f : F[X] := X ^ 2 - C c
    set E := AdjoinRoot f
    set y : E := AdjoinRoot.root f
    have h2E : (2 : E) ≠ 0 := by
      simpa [← map_ofNat (algebraMap F E) 2] using (algebraMap F E).injective.ne h2
    have hi₀E : (algebraMap F E i₀) ^ 2 = -1 := by
      rw [← map_pow, hi₀, map_neg, map_one]
    have hy_nsq : ¬ IsSquare y := root_not_isSquare_adjoinRoot_sq h2 hi₀ hc
    have hP_irr : Irreducible (X ^ (2 ^ a) - C y : E[X]) :=
      ih h2E ⟨algebraMap F E i₀, hi₀E⟩ hy_nsq
    have : Fact (Irreducible (X ^ (2 ^ a) - C y : E[X])) := ⟨hP_irr⟩
    set P : E[X] := X ^ (2 ^ a) - C y
    set K := AdjoinRoot P
    set α : K := AdjoinRoot.root P
    have hα_pow : α ^ (2 ^ a) = algebraMap E K y := by
      have hroot : eval₂ (algebraMap E K) α P = 0 := AdjoinRoot.eval₂_root P
      simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot
      exact hroot
    have hy_pow : y ^ 2 = algebraMap F E c := by
      have hroot : eval₂ (algebraMap F E) y f = 0 := AdjoinRoot.eval₂_root f
      simp only [f, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hroot
      exact hroot
    have hα_full : α ^ (2 ^ (a + 1)) = algebraMap F K c := by
      rw [pow_succ, pow_mul, hα_pow, ← map_pow, hy_pow]
      rfl
    have h_top : Algebra.adjoin F ({α} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hy_mem : algebraMap E K y ∈ Algebra.adjoin F ({α} : Set K) := by
        rw [← hα_pow]
        exact pow_mem (Algebra.subset_adjoin rfl) _
      have hE_mem : ∀ e : E, algebraMap E K e ∈ Algebra.adjoin F ({α} : Set K) := by
        intro e
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective e
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [map_add]
          exact add_mem hp hq
        | monomial n r =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
            map_mul, map_pow]
          have hr_mem : algebraMap E K (algebraMap F E r) ∈ Algebra.adjoin F ({α} : Set K) :=
            algebraMap_mem _ r
          exact mul_mem hr_mem (pow_mem hy_mem _)
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      clear ‹_›
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add]
        exact add_mem hp₁ hp₂
      | monomial n e =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        exact mul_mem (hE_mem e) (pow_mem (Algebra.subset_adjoin rfl) _)
    have hf_monic : f.Monic := by dsimp [f]; exact monic_X_pow_sub_C c (by norm_num)
    have hP_monic : P.Monic := monic_X_pow_sub_C y (pow_ne_zero a (by norm_num))
    let pbE := AdjoinRoot.powerBasis hf_monic.ne_zero
    let pbK := AdjoinRoot.powerBasis hP_monic.ne_zero
    have : Module.Finite F E := pbE.finite
    have : Module.Finite E K := pbK.finite
    have : Module.Finite F K := Module.Finite.trans E K
    have hfin_E : Module.finrank F E = 2 := by
      rw [pbE.finrank, AdjoinRoot.powerBasis_dim]
      dsimp [f]
      compute_degree!
    have hfin_K : Module.finrank E K = 2 ^ a := by
      rw [pbK.finrank, AdjoinRoot.powerBasis_dim]
      dsimp [P]
      compute_degree!
    have hfin_FK : Module.finrank F K = 2 ^ (a + 1) := by
      rw [← Module.finrank_mul_finrank F E K, hfin_E, hfin_K, pow_succ']
    have h_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    have hdvd : minpoly F α ∣ X ^ (2 ^ (a + 1)) - C c := by
      refine minpoly.dvd F α ?_
      simp [hα_full]
    have h_span :
        Submodule.span F (Set.range fun i : Fin (minpoly F α).natDegree => α ^ i.val) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_mem : z ∈ Algebra.adjoin F ({α} : Set K) := h_top ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
      obtain ⟨q, rfl⟩ := hz_mem
      have hq_mod : aeval α q = aeval α (q %ₘ minpoly F α) := by
        have h := Polynomial.modByMonic_add_div q (minpoly F α)
        have ha := congrArg (aeval α) h
        simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at ha
        exact ha.symm
      change aeval α q ∈
        Submodule.span F (Set.range fun i : Fin (minpoly F α).natDegree => α ^ i.val)
      rw [hq_mod]
      have hdeg_mod : (q %ₘ minpoly F α).natDegree < (minpoly F α).natDegree := by
        by_cases h0 : q %ₘ minpoly F α = 0
        · simp [h0, minpoly.natDegree_pos h_int]
        · have hlt := Polynomial.degree_modByMonic_lt q (minpoly.monic h_int)
          rw [Polynomial.degree_eq_natDegree h0,
            Polynomial.degree_eq_natDegree (minpoly.monic h_int).ne_zero] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      rw [aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap F K) hdeg_mod]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
    have hfin_le : Module.finrank F K ≤ (minpoly F α).natDegree := by
      calc Module.finrank F K = Module.finrank F (⊤ : Submodule F K) := (finrank_top F K).symm
        _ = Module.finrank F (Submodule.span F (Set.range fun i : Fin (minpoly F α).natDegree =>
              α ^ i.val)) := by rw [h_span]
        _ ≤ (Set.toFinset (Set.range fun i : Fin (minpoly F α).natDegree => α ^ i.val)).card :=
            finrank_span_le_card _
        _ ≤ Fintype.card (Fin (minpoly F α).natDegree) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le
        _ = (minpoly F α).natDegree := Fintype.card_fin _
    have hdeg_min : (minpoly F α).natDegree = 2 ^ (a + 1) := by
      have hle : (minpoly F α).natDegree ≤ 2 ^ (a + 1) := by
        have h := Polynomial.natDegree_le_of_dvd hdvd
          (monic_X_pow_sub_C c (pow_ne_zero (a + 1) (by norm_num))).ne_zero
        simpa using h
      omega
    have h_eq : minpoly F α = X ^ (2 ^ (a + 1)) - C c := by
      have hdeg_le : (X ^ (2 ^ (a + 1)) - C c).natDegree ≤ (minpoly F α).natDegree := by
        rw [hdeg_min]
        compute_degree!
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic h_int)
        (monic_X_pow_sub_C c (pow_ne_zero (a + 1) (by norm_num : (2 : ℕ) ≠ 0)))
        hdvd hdeg_le).symm
    rw [← h_eq]
    exact minpoly.irreducible h_int

/-! ### Part 2: Factorization of `X ^ (2 ^ j) + 1` over `ZMod q` -/

private lemma mod_cong_props {k q : ℕ} (hk : 1 < 2 ^ k) [Fact q.Prime]
    (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    q % (4 * 2 ^ k) = 2 * 2 ^ k + 1 ∧
      (2 : ZMod q) ≠ 0 ∧
      2 * 2 ^ k ∣ q - 1 ∧
      ¬ (4 * 2 ^ k ∣ q - 1) := by
  have hmod : q % (4 * 2 ^ k) = 2 * 2 ^ k + 1 := by
    rw [Nat.ModEq] at hq
    rw [hq, Nat.mod_eq_of_lt (by omega)]
  have hq_gt : 2 * 2 ^ k + 1 ≤ q := by
    rw [← hmod]
    exact Nat.mod_le q (4 * 2 ^ k)
  have hq_ne2 : q ≠ 2 := by omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hdvd_2k : 2 * 2 ^ k ∣ q - 1 := by
    have hdiv := Nat.div_add_mod q (4 * 2 ^ k)
    rw [hmod] at hdiv
    refine ⟨2 * (q / (4 * 2 ^ k)) + 1, ?_⟩
    calc q - 1 = 4 * 2 ^ k * (q / (4 * 2 ^ k)) + 2 * 2 ^ k := by omega
      _ = 2 * 2 ^ k * (2 * (q / (4 * 2 ^ k)) + 1) := by ring
  have hndvd_4k : ¬ (4 * 2 ^ k ∣ q - 1) := by
    rintro ⟨t, ht⟩
    have h1 : (q - 1) % (4 * 2 ^ k) = 0 := by rw [ht, Nat.mul_mod_right]
    have h2' : (q - 1) % (4 * 2 ^ k) = 2 * 2 ^ k := by
      have hdiv := Nat.div_add_mod q (4 * 2 ^ k)
      rw [hmod] at hdiv
      have hq1 : q - 1 = 4 * 2 ^ k * (q / (4 * 2 ^ k)) + 2 * 2 ^ k := by omega
      rw [hq1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hmod, h2, hdvd_2k, hndvd_4k⟩

private lemma exists_roots_zmod {j k q : ℕ} (_hkj : 2 ^ k ≤ 2 ^ j) (hk : 1 < 2 ^ k)
    [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ∃ roots : Fin (2 ^ k) → ZMod q,
      Function.Injective roots ∧
      (∃ i₀ : ZMod q, i₀ ^ 2 = -1) ∧
      (∀ t : Fin (2 ^ k), (roots t) ^ (2 ^ k) = -1) ∧
      (∀ t : Fin (2 ^ k), ¬ IsSquare (roots t)) ∧
      (∀ t : Fin (2 ^ k), Irreducible (X ^ (2 ^ (j - k)) - C (roots t))) := by
  obtain ⟨_, h2, hdvd_2k, hndvd_4k⟩ := mod_cong_props hk hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord_g : orderOf g = q - 1 := by
    rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hg]
  set κ := 2 ^ k
  set d_sub := (q - 1) / (2 * κ)
  set ζ₀ : (ZMod q)ˣ := g ^ d_sub
  have hd_mul : d_sub * (2 * κ) = q - 1 := Nat.div_mul_cancel hdvd_2k
  have hord_ζ₀ : orderOf ζ₀ = 2 * κ := by
    rw [orderOf_pow, hord_g]
    have hgcd : Nat.gcd (q - 1) d_sub = d_sub := Nat.gcd_eq_right (Dvd.intro (2 * κ) hd_mul)
    have hq1_ge : 2 * κ ≤ q - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt) hdvd_2k
    have hd_pos : 0 < d_sub := Nat.div_pos hq1_ge (by positivity)
    rw [hgcd, ← hd_mul, Nat.mul_div_cancel_left _ hd_pos]
  set r₀ : ZMod q := (ζ₀ : ZMod q)
  have hr₀_2k : r₀ ^ (2 * κ) = 1 := by
    have h := pow_orderOf_eq_one ζ₀
    rw [hord_ζ₀] at h
    exact congrArg Units.val h
  have hr₀_k : r₀ ^ κ = -1 := by
    have hsq : (r₀ ^ κ) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm κ 2, hr₀_2k]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exfalso
      have hζ_k : ζ₀ ^ κ = 1 := Units.ext (by simpa [r₀] using h1)
      have hdvd := orderOf_dvd_of_pow_eq_one hζ_k
      rw [hord_ζ₀] at hdvd
      have hκ_pos : 0 < κ := by positivity
      have := Nat.le_of_dvd hκ_pos hdvd
      omega
    · exact h1
  have hk_ge1 : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    dsimp [κ] at hk
    rw [hk0, pow_zero] at hk
    exact absurd hk (by decide)
  have h2_dvd_k : 2 ∣ κ := by
    dsimp [κ]
    rw [← Nat.sub_add_cancel hk_ge1, pow_succ']
    exact dvd_mul_right 2 _
  have hi₀ : ∃ i₀ : ZMod q, i₀ ^ 2 = -1 := by
    refine ⟨r₀ ^ (κ / 2), ?_⟩
    rw [← pow_mul, Nat.div_mul_cancel h2_dvd_k, hr₀_k]
  let roots : Fin κ → ZMod q := fun t => r₀ ^ (2 * t.val + 1)
  have h_pow_k : ∀ t : Fin κ, (roots t) ^ κ = -1 := by
    intro t
    dsimp [roots]
    rw [← pow_mul, mul_comm (2 * t.val + 1) κ, pow_mul, hr₀_k]
    exact Odd.neg_one_pow ⟨t.val, rfl⟩
  have h_inj : Function.Injective roots := by
    have h_le_imp : ∀ t₁ t₂ : Fin κ, t₁.val ≤ t₂.val → roots t₁ = roots t₂ → t₁ = t₂ := by
      intro t₁ t₂ hle heq
      dsimp [roots] at heq
      have hdiff : ζ₀ ^ (2 * (t₂.val - t₁.val)) = 1 := by
        apply Units.ext
        have h1 : r₀ ^ (2 * t₁.val + 1) * r₀ ^ (2 * (t₂.val - t₁.val)) = r₀ ^ (2 * t₂.val + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← heq] at h1
        have hunit : IsUnit (r₀ ^ (2 * t₁.val + 1)) := ((ζ₀ ^ (2 * t₁.val + 1)).isUnit)
        simpa [r₀] using hunit.mul_left_cancel (h1.trans (mul_one _).symm)
      have hdvd := orderOf_dvd_of_pow_eq_one hdiff
      rw [hord_ζ₀] at hdvd
      have hdvd' : κ ∣ t₂.val - t₁.val := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
      have hlt : t₂.val - t₁.val < κ := by omega
      have hzero : t₂.val - t₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
      exact Fin.ext (by omega)
    intro t₁ t₂ heq
    rcases le_total t₁.val t₂.val with h | h
    · exact h_le_imp t₁ t₂ h heq
    · exact (h_le_imp t₂ t₁ h heq.symm).symm
  have h_nsq : ∀ t : Fin κ, ¬ IsSquare (roots t) := by
    intro t ⟨s, hs⟩
    have hs_sq : roots t = s ^ 2 := by rw [hs, sq]
    have hne0 : s ≠ 0 := by
      intro h0
      have hs0 : roots t = 0 := by rw [hs_sq, h0, zero_pow (by norm_num)]
      have hzero : (0 : ZMod q) = -1 := by
        simpa [hs0, zero_pow (by positivity : κ ≠ 0)] using h_pow_k t
      exact zero_ne_one (by linear_combination -hzero : (0 : ZMod q) = 1)
    let su : (ZMod q)ˣ := Units.mk0 s hne0
    have hsu_2k : su ^ (2 * κ) = -1 := by
      apply Units.ext
      calc (su ^ (2 * κ) : ZMod q) = s ^ (2 * κ) := Units.val_pow_eq_pow_val su (2 * κ)
        _ = (s ^ 2) ^ κ := by rw [← pow_mul, mul_comm 2 κ, pow_mul]
        _ = (roots t) ^ κ := by rw [← hs_sq]
        _ = -1 := h_pow_k t
    have hsu_4k : su ^ (4 * κ) = 1 := by
      rw [show 4 * κ = (2 * κ) * 2 by ring, pow_mul, hsu_2k, neg_one_sq]
    have hord_dvd : orderOf su ∣ 4 * κ := orderOf_dvd_of_pow_eq_one hsu_4k
    have hord_ndvd : ¬ (orderOf su ∣ 2 * κ) := by
      intro hd
      have h1 : (su ^ (2 * κ) : ZMod q) = 1 :=
        congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd)
      have hsu_val : (su ^ (2 * κ) : ZMod q) = -1 := congrArg Units.val hsu_2k
      have h2_zero : (2 : ZMod q) = 0 := by
        have := hsu_val.symm.trans h1
        linear_combination -this
      exact h2 h2_zero
    have h4k_pow : 4 * κ = 2 ^ (k + 2) := by
      dsimp [κ]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
    have h2k_pow : 2 * κ = 2 ^ (k + 1) := by
      dsimp [κ]
      rw [← pow_succ']
    rw [h4k_pow] at hord_dvd
    rw [h2k_pow] at hord_ndvd
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have hm_gt : k + 1 < m := by
      by_contra hle
      apply hord_ndvd
      rw [hm_eq]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hm_eq_top : m = k + 2 := by omega
    have hord_eq : orderOf su = 4 * κ := by rw [hm_eq, hm_eq_top, ← h4k_pow]
    apply hndvd_4k
    rw [← hord_eq, ← hcard, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have h_irr : ∀ t : Fin κ, Irreducible (X ^ (2 ^ (j - k)) - C (roots t)) := by
    intro t
    exact X_pow_two_pow_sub_C_irreducible (j - k) h2 hi₀ (h_nsq t)
  exact ⟨roots, h_inj, hi₀, h_pow_k, h_nsq, h_irr⟩

private lemma X_pow_kappa_add_one_eq_prod {κ : ℕ} (hκ : 0 < κ) {F : Type*} [Field F]
    {roots : Fin κ → F} (hinj : Function.Injective roots)
    (hpow : ∀ t : Fin κ, (roots t) ^ κ = -1) :
    (X ^ κ + 1 : F[X]) = ∏ t : Fin κ, (X - C (roots t)) := by
  have h_dvd : ∏ t : Fin κ, (X - C (roots t)) ∣ (X ^ κ + 1 : F[X]) := by
    refine Finset.prod_dvd_of_coprime (fun t₁ _ t₂ _ hne => ?_) (fun t _ => ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hinj.ne hne)).isUnit
    · rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, eval_X, eval_one, hpow t]
      ring
  simpa only [map_one] using eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun t _ => monic_X_sub_C (roots t))
    (by simpa only [map_one] using monic_X_pow_add_C (1 : F) hκ.ne') h_dvd (by
      rw [show (X ^ κ + 1 : F[X]).natDegree = κ by
        simpa only [map_one] using natDegree_X_pow_add_C (R := F) (n := κ) (r := 1),
        natDegree_prod _ _ fun t _ => X_sub_C_ne_zero (roots t)]
      simp)

private lemma X_pow_d_add_one_eq_prod {j k q : ℕ} (hkj : 2 ^ k ≤ 2 ^ j) (hk : 1 < 2 ^ k)
    [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ∃ roots : Fin (2 ^ k) → ZMod q,
      (∀ t : Fin (2 ^ k), (roots t) ^ (2 ^ k) = -1) ∧
      (∀ t : Fin (2 ^ k), Irreducible (X ^ (2 ^ (j - k)) - C (roots t))) ∧
      (X ^ (2 ^ j) + 1 : (ZMod q)[X]) = ∏ t : Fin (2 ^ k), (X ^ (2 ^ (j - k)) - C (roots t)) := by
  obtain ⟨roots, hinj, _, hpow, _, hirr⟩ := exists_roots_zmod hkj hk hq
  have hkj_le : k ≤ j := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hkj
  have hd_eq : 2 ^ j = 2 ^ (j - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkj_le]
  have hcomp : (X ^ (2 ^ j) + 1 : (ZMod q)[X]) =
      (X ^ (2 ^ k) + 1 : (ZMod q)[X]).comp (X ^ (2 ^ (j - k))) := by
    simp only [add_comp, pow_comp, X_comp, one_comp, ← pow_mul, hd_eq]
  have hprod : (X ^ (2 ^ k) + 1 : (ZMod q)[X]) = ∏ t : Fin (2 ^ k), (X - C (roots t)) :=
    X_pow_kappa_add_one_eq_prod (by positivity) hinj hpow
  refine ⟨roots, hpow, hirr, ?_⟩
  rw [hcomp, hprod, prod_comp]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [sub_comp, X_comp, C_comp]

private lemma partialSplitting_clause1 {j k q : ℕ} (hkj : 2 ^ k ≤ 2 ^ j) (hk : 1 < 2 ^ k)
    [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    (normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X])).card = 2 ^ k ∧
      ∀ g ∈ normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X]), g.natDegree = 2 ^ j / 2 ^ k := by
  obtain ⟨roots, _, hirr, hprod⟩ := X_pow_d_add_one_eq_prod hkj hk hq
  have hmonic : ∀ t : Fin (2 ^ k), (X ^ (2 ^ (j - k)) - C (roots t)).Monic :=
    fun t => monic_X_pow_sub_C (roots t) (pow_ne_zero _ (by norm_num))
  have hnorm_eq : normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X]) =
      Finset.univ.val.map fun t : Fin (2 ^ k) => X ^ (2 ^ (j - k)) - C (roots t) := by
    rw [hprod]
    have hprod_nf : ∀ S : Finset (Fin (2 ^ k)),
        normalizedFactors (∏ t ∈ S, (X ^ (2 ^ (j - k)) - C (roots t))) =
          S.val.map fun t => X ^ (2 ^ (j - k)) - C (roots t) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, normalizedFactors_mul (hirr a).ne_zero
          (Finset.prod_ne_zero_iff.mpr fun t _ => (hirr t).ne_zero),
          normalizedFactors_irreducible (hirr a), ih, Multiset.singleton_add]
        simp [normalize_apply, (hmonic a).leadingCoeff, ha]
    exact hprod_nf Finset.univ
  have hkj_le : k ≤ j := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hkj
  have hdiv_eq : 2 ^ j / 2 ^ k = 2 ^ (j - k) := by
    have : 2 ^ j = 2 ^ (j - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkj_le]
    rw [this, Nat.mul_div_cancel _ (by positivity)]
  rw [hnorm_eq]
  refine ⟨by simp, fun g hg => ?_⟩
  rcases Multiset.mem_map.mp hg with ⟨t, _, rfl⟩
  rw [hdiv_eq]
  compute_degree!

/-! ### Part 3: Negacyclic resultant matrix, Parseval, and AM-GM bound -/

private noncomputable def negacyclicMatrix {κ : ℕ} (Q : ℤ[X]) : Matrix (Fin κ) (Fin κ) ℤ :=
  fun i j => if i.val ≤ j.val then Q.coeff (j.val - i.val) else -Q.coeff (κ + j.val - i.val)

private lemma negacyclicMatrix_mulVec_geom {κ : ℕ} (hκ : 0 < κ) {R : Type*} [CommRing R]
    (Q : ℤ[X]) (hdeg : Q.natDegree < κ ∨ Q = 0) (r : R) (hr : r ^ κ = -1) :
    Matrix.mulVec ((negacyclicMatrix Q).map (Int.castRingHom R)) (fun j : Fin κ => r ^ j.val) =
      (Q.map (Int.castRingHom R)).eval r • (fun i : Fin κ => r ^ i.val) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hQ_eval : (Q.map (Int.castRingHom R)).eval r =
      ∑ t : Fin κ, ((Q.coeff t.val : ℤ) : R) * r ^ t.val := by
    rw [Polynomial.eval_eq_sum_range' (n := κ) (by
      rcases hdeg with h | rfl
      · exact (Polynomial.natDegree_map_le).trans_lt h
      · simpa using hκ)]
    rw [← Fin.sum_univ_eq_sum_range (fun t => (Q.map (Int.castRingHom R)).coeff t * r ^ t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Polynomial.coeff_map]
  rw [hQ_eval]
  have hsplit : ∀ j : Fin κ,
      ((negacyclicMatrix Q).map (Int.castRingHom R) i j) * r ^ j.val =
        r ^ i.val * (((Q.coeff ((j.val + κ - i.val) % κ) : ℤ) : R) *
          r ^ ((j.val + κ - i.val) % κ)) := by
    intro j
    rw [Matrix.map_apply]
    dsimp [negacyclicMatrix]
    split_ifs with hij
    · have hmod : (j.val + κ - i.val) % κ = j.val - i.val := by
        rw [show j.val + κ - i.val = (j.val - i.val) + κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod, mul_left_comm (r ^ i.val), ← pow_add, Nat.add_sub_of_le hij]
    · have hmod : (j.val + κ - i.val) % κ = κ + j.val - i.val := by
        rw [show j.val + κ - i.val = κ + j.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Int.cast_neg, neg_mul, mul_left_comm (r ^ i.val), ← pow_add,
        show i.val + (κ + j.val - i.val) = κ + j.val by omega, pow_add, hr, neg_one_mul,
        mul_neg]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, ← Finset.mul_sum, mul_comm (r ^ i.val)]
  congr 1
  refine Finset.sum_bij (fun j _ => ⟨(j.val + κ - i.val) % κ, Nat.mod_lt _ (by omega)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro j₁ _ j₂ _ heq
    have h1 : (j₁.val + κ - i.val) % κ = (j₂.val + κ - i.val) % κ :=
      congrArg Fin.val heq
    by_cases hj1 : i.val ≤ j₁.val <;> by_cases hj2 : i.val ≤ j₂.val
    · have ha : (j₁.val + κ - i.val) % κ = j₁.val - i.val := by
        rw [show j₁.val + κ - i.val = (j₁.val - i.val) + κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hb : (j₂.val + κ - i.val) % κ = j₂.val - i.val := by
        rw [show j₂.val + κ - i.val = (j₂.val - i.val) + κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      exact Fin.ext (by omega)
    · exfalso
      have ha : (j₁.val + κ - i.val) % κ = j₁.val - i.val := by
        rw [show j₁.val + κ - i.val = (j₁.val - i.val) + κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hb : (j₂.val + κ - i.val) % κ = κ + j₂.val - i.val := by
        rw [show j₂.val + κ - i.val = κ + j₂.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    · exfalso
      have ha : (j₁.val + κ - i.val) % κ = κ + j₁.val - i.val := by
        rw [show j₁.val + κ - i.val = κ + j₁.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      have hb : (j₂.val + κ - i.val) % κ = j₂.val - i.val := by
        rw [show j₂.val + κ - i.val = (j₂.val - i.val) + κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have ha : (j₁.val + κ - i.val) % κ = κ + j₁.val - i.val := by
        rw [show j₁.val + κ - i.val = κ + j₁.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      have hb : (j₂.val + κ - i.val) % κ = κ + j₂.val - i.val := by
        rw [show j₂.val + κ - i.val = κ + j₂.val - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      exact Fin.ext (by omega)
  · intro t _
    refine ⟨⟨(t.val + i.val) % κ, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    by_cases hti : t.val + i.val < κ
    · rw [Nat.mod_eq_of_lt hti]
      rw [show t.val + i.val + κ - i.val = t.val + κ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt t.isLt]
    · have hmod : (t.val + i.val) % κ = t.val + i.val - κ := by
        calc (t.val + i.val) % κ = ((t.val + i.val - κ) + κ) % κ := by congr 1; omega
          _ = (t.val + i.val - κ) % κ := Nat.add_mod_right _ _
          _ = t.val + i.val - κ := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      rw [show t.val + i.val - κ + κ - i.val = t.val by omega, Nat.mod_eq_of_lt t.isLt]

private lemma dvd_negacyclicMatrix_det {κ q : ℕ} (hκ : 0 < κ) [Fact q.Prime]
    (Q : ℤ[X]) (hdeg : Q.natDegree < κ ∨ Q = 0) (r : ZMod q) (hr : r ^ κ = -1)
    (heval : (Q.map (Int.castRingHom (ZMod q))).eval r = 0) :
    (q : ℤ) ∣ (negacyclicMatrix (κ := κ) Q).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod q)) (negacyclicMatrix (κ := κ) Q).det = 0
  rw [RingHom.map_det]
  have hmul : Matrix.mulVec ((negacyclicMatrix (κ := κ) Q).map (Int.castRingHom (ZMod q)))
      (fun j : Fin κ => r ^ j.val) = 0 := by
    rw [negacyclicMatrix_mulVec_geom hκ Q hdeg r hr, heval, zero_smul]
  have hne : (fun j : Fin κ => r ^ j.val) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hκ⟩
    simp at h0
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hmul⟩

private noncomputable def oddRoot {κ : ℕ} (s : Fin κ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((2 * (s.val : ℝ) + 1) / (κ : ℝ)))

private lemma oddRoot_pow_kappa {κ : ℕ} (hκ : 0 < κ) (s : Fin κ) :
    (oddRoot s) ^ κ = -1 := by
  dsimp [oddRoot]
  rw [← Complex.exp_nat_mul]
  have hκ_ne : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hexp : (κ : ℂ) * (↑Real.pi * Complex.I * ((2 * (s.val : ℂ) + 1) / (κ : ℂ))) =
      ↑Real.pi * Complex.I + (s.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hκ_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma oddRoot_norm {κ : ℕ} (s : Fin κ) : ‖oddRoot s‖ = 1 := by
  dsimp [oddRoot]
  have : (Real.pi : ℂ) * Complex.I * ((2 * (s.val : ℂ) + 1) / (κ : ℂ)) =
      ((Real.pi * ((2 * (s.val : ℝ) + 1) / (κ : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma sum_oddRoot_pow_sub {κ : ℕ} (hκ : 0 < κ) (i j : Fin κ) :
    ∑ s : Fin κ, (oddRoot s) ^ i.val * star (oddRoot s ^ j.val) =
      if i = j then (κ : ℂ) else 0 := by
  have hstar : ∀ s : Fin κ, star (oddRoot s ^ j.val) = (oddRoot s)⁻¹ ^ j.val := by
    intro s
    rw [star_pow, Complex.star_def]
    have hnorm : Complex.normSq (oddRoot s) = 1 := by
      rw [Complex.normSq_eq_norm_sq, oddRoot_norm, one_pow]
    have hconj : starRingEnd ℂ (oddRoot s) = (oddRoot s)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, hnorm, Complex.ofReal_one])).symm
    rw [hconj]
  simp_rw [hstar]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hprod : ∀ s : Fin κ, (oddRoot s) ^ i.val * (oddRoot s)⁻¹ ^ i.val = 1 := by
      intro s
      rw [← mul_pow, mul_inv_cancel₀ (by dsimp [oddRoot]; exact Complex.exp_ne_zero _), one_pow]
    simp_rw [hprod, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hij, ↓reduceIte]
    have h_lt_zero : ∀ a b : Fin κ, b.val < a.val →
        ∑ s : Fin κ, (oddRoot s) ^ a.val * (oddRoot s)⁻¹ ^ b.val = 0 := by
      intro a b hlt
      set m := a.val - b.val
      have hm_pos : 0 < m := by omega
      have hm_lt : m < κ := by omega
      have hterm : ∀ s : Fin κ,
          (oddRoot s) ^ a.val * (oddRoot s)⁻¹ ^ b.val =
            Complex.exp (Real.pi * Complex.I * (m : ℂ) / κ) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / κ)) ^ s.val := by
        intro s
        have hinv : (oddRoot s)⁻¹ ^ b.val = (oddRoot s) ^ (- (b.val : ℤ)) := by
          rw [zpow_neg, zpow_natCast, inv_pow]
        have hexp_ne : oddRoot s ≠ 0 := by dsimp [oddRoot]; exact Complex.exp_ne_zero _
        rw [← zpow_natCast (oddRoot s) a.val, hinv, ← zpow_add₀ hexp_ne]
        have hsub : (a.val : ℤ) + -(b.val : ℤ) = (m : ℤ) := by omega
        rw [hsub, zpow_natCast]
        dsimp [oddRoot]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hκ_ne : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
        field_simp [hκ_ne]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / κ)
      have hω_pow : ω ^ κ = 1 := by
        dsimp [ω]
        rw [← Complex.exp_nat_mul]
        have hκ_ne : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
        have hexp : (κ : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (κ : ℂ)) =
            (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          field_simp [hκ_ne]
        rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
      have hω_ne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hκ_ne : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hm_eq : (m : ℂ) = (n : ℂ) * (κ : ℂ) := by
          have := congrArg (· / (2 * Real.pi * Complex.I)) hn
          field_simp [hκ_ne, hpi_ne] at this ⊢
          linear_combination this
        have hm_int : (m : ℤ) = n * (κ : ℤ) := by
          exact_mod_cast hm_eq
        have hdvd : (κ : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
        have hdvd_nat : κ ∣ m := Int.ofNat_dvd.mp hdvd
        have := Nat.le_of_dvd hm_pos hdvd_nat
        omega
      have hgeom : ∑ s : Fin κ, ω ^ s.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
      rw [hgeom, mul_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have h0 := h_lt_zero j i hlt
      have hconj := congrArg (starRingEnd ℂ) h0
      simp only [map_sum, map_mul, map_pow, map_zero] at hconj
      have h_eq : ∀ s : Fin κ,
          (starRingEnd ℂ (oddRoot s)) ^ j.val * (starRingEnd ℂ ((oddRoot s)⁻¹)) ^ i.val =
            (oddRoot s) ^ i.val * (oddRoot s)⁻¹ ^ j.val := by
        intro s
        have hc1 : starRingEnd ℂ (oddRoot s) = (oddRoot s)⁻¹ :=
          (inv_eq_of_mul_eq_one_right (by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, oddRoot_norm, one_pow,
              Complex.ofReal_one])).symm
        have hc2 : starRingEnd ℂ ((oddRoot s)⁻¹) = oddRoot s := by
          rw [map_inv₀, hc1, inv_inv]
        rw [hc1, hc2, mul_comm]
      simpa only [h_eq] using hconj
    · exact h_lt_zero i j hlt

private lemma negacyclicMatrix_det_eq_prod {κ : ℕ} (hκ : 0 < κ) (Q : ℤ[X])
    (hdeg : Q.natDegree < κ ∨ Q = 0) :
    ((negacyclicMatrix (κ := κ) Q).det : ℂ) =
      ∏ s : Fin κ, (Q.map (Int.castRingHom ℂ)).eval (oddRoot s) := by
  let V : Matrix (Fin κ) (Fin κ) ℂ := fun i s => (oddRoot s) ^ i.val
  have hMV : ((negacyclicMatrix (κ := κ) Q).map (Int.castRingHom ℂ)) * V =
      V * Matrix.diagonal (fun s : Fin κ => (Q.map (Int.castRingHom ℂ)).eval (oddRoot s)) := by
    ext i s
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hcol := congrFun
      (negacyclicMatrix_mulVec_geom hκ Q hdeg (oddRoot s) (oddRoot_pow_kappa hκ s)) i
    simpa [Matrix.mulVec, dotProduct, mul_comm, V] using hcol
  have hV_unit : V * V.conjTranspose = (κ : ℂ) • (1 : Matrix (Fin κ) (Fin κ) ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply]
    dsimp [V]
    simpa [Complex.star_def, star_pow] using sum_oddRoot_pow_sub hκ i j
  have hV_det_ne : V.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hV_unit
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    simp only [Fintype.card_fin] at hdet
    have hκ_ne : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
    exact absurd hdet.symm (pow_ne_zero κ hκ_ne)
  have hdet_eq := congrArg Matrix.det hMV
  have hdet_map : ((negacyclicMatrix (κ := κ) Q).map (Int.castRingHom ℂ)).det =
      ((negacyclicMatrix (κ := κ) Q).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) _).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet_map] at hdet_eq
  exact mul_left_cancel₀ hV_det_ne (by simpa [mul_comm] using hdet_eq)

private lemma oddRoot_isPrimitiveRoot {k : ℕ} (s : Fin (2 ^ k)) :
    IsPrimitiveRoot (oddRoot s) (2 * 2 ^ k) := by
  have h2k : 0 < 2 * 2 ^ k := by positivity
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl => ?_⟩
  · dsimp [oddRoot]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * 2 ^ k : ℕ) : ℂ) *
        (↑Real.pi * Complex.I * ((2 * (s.val : ℂ) + 1) / ((2 ^ k : ℕ) : ℂ))) =
        ((2 * s.val + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hκ_ne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
      push_cast
      field_simp [hκ_ne]
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  · dsimp [oddRoot] at hl
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
    obtain ⟨n, hn⟩ := hl
    have hκ_ne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
    have hpi_ne : (Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    have h_eq : (l : ℂ) * (2 * (s.val : ℂ) + 1) = 2 * (n : ℂ) * ((2 ^ k : ℕ) : ℂ) := by
      have h1 := congrArg (· * ((2 ^ k : ℕ) : ℂ) / (Real.pi * Complex.I)) hn
      field_simp [hκ_ne, hpi_ne] at h1
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have h_int : (l : ℤ) * (2 * (s.val : ℤ) + 1) = ((2 * 2 ^ k : ℕ) : ℤ) * n := by
      have h1 : (l : ℤ) * (2 * (s.val : ℤ) + 1) = 2 * n * ((2 ^ k : ℕ) : ℤ) := by
        exact_mod_cast h_eq
      rw [h1]
      push_cast
      ring
    have hdvd : ((2 * 2 ^ k : ℕ) : ℤ) ∣ (l : ℤ) * (2 * (s.val : ℤ) + 1) := ⟨n, h_int⟩
    have hcop : IsCoprime ((2 * 2 ^ k : ℕ) : ℤ) (2 * (s.val : ℤ) + 1) := by
      have hd : Nat.Coprime (2 * 2 ^ k) (2 * s.val + 1) := by
        rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [← pow_succ']]
        exact Nat.Coprime.pow_left (k + 1) (by
          rw [Nat.coprime_two_left]
          exact Nat.odd_iff.mpr (by omega))
      exact Nat.isCoprime_iff_coprime.mpr hd
    exact Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_right hdvd)

private lemma negacyclicMatrix_det_ne_zero {k : ℕ} (Q : ℤ[X]) (hQ0 : Q ≠ 0)
    (hdeg : Q.natDegree < 2 ^ k) :
    (negacyclicMatrix (κ := 2 ^ k) Q).det ≠ 0 := by
  intro hdet0
  have hprod0 : (∏ s : Fin (2 ^ k), (Q.map (Int.castRingHom ℂ)).eval (oddRoot s)) = 0 := by
    rw [← negacyclicMatrix_det_eq_prod (by positivity) Q (Or.inl hdeg), hdet0, Int.cast_zero]
  rw [Finset.prod_eq_zero_iff] at hprod0
  obtain ⟨s, _, hs⟩ := hprod0
  have hQ_rat : (Q.map (Int.castRingHom ℚ)) ≠ 0 := by
    simpa using (Polynomial.map_injective _ Int.cast_injective).ne hQ0
  have haeval : Polynomial.aeval (oddRoot s) (Q.map (Int.castRingHom ℚ)) = 0 := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
    exact hs
  have hmin : minpoly ℚ (oddRoot s) = Polynomial.cyclotomic (2 * 2 ^ k) ℚ := by
    have hprim := oddRoot_isPrimitiveRoot s
    have hpos : 0 < 2 * 2 ^ k := by positivity
    refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hpos) ?_
      (Polynomial.cyclotomic.monic (2 * 2 ^ k) ℚ)).symm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hprim.isRoot_cyclotomic hpos
  have hdvd : Polynomial.cyclotomic (2 * 2 ^ k) ℚ ∣ Q.map (Int.castRingHom ℚ) := by
    rw [← hmin]
    exact minpoly.dvd ℚ (oddRoot s) haeval
  have hdeg_cyc : (Polynomial.cyclotomic (2 * 2 ^ k) ℚ).natDegree = 2 ^ k := by
    rw [Polynomial.natDegree_cyclotomic, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [← pow_succ'],
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_rat
  have hle' : (Q.map (Int.castRingHom ℚ)).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
  omega

private lemma parseval_oddRoot {κ : ℕ} (hκ : 0 < κ) (Q : ℤ[X])
    (hdeg : Q.natDegree < κ) :
    ∑ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2 =
      (κ : ℝ) * ∑ i : Fin κ, (Q.coeff i.val : ℝ) ^ 2 := by
  have h_eval : ∀ s : Fin κ, (Q.map (Int.castRingHom ℂ)).eval (oddRoot s) =
      ∑ i : Fin κ, ((Q.coeff i.val : ℤ) : ℂ) * (oddRoot s) ^ i.val := by
    intro s
    rw [Polynomial.eval_eq_sum_range' (n := κ) (Polynomial.natDegree_map_le.trans_lt hdeg),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coeff_map]
  have h_normSq : ∀ s : Fin κ,
      (‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2 : ℂ) =
        ∑ i : Fin κ, ∑ j : Fin κ,
          ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
            ((oddRoot s) ^ i.val * star ((oddRoot s) ^ j.val)) := by
    intro s
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, h_eval s]
    simp only [map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def]
    ring
  have hC : (∑ s : Fin κ, (‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2 : ℂ)) =
      (κ : ℂ) * ∑ i : Fin κ, ((Q.coeff i.val : ℤ) : ℂ) ^ 2 := by
    simp_rw [h_normSq]
    calc ∑ s : Fin κ, ∑ i : Fin κ, ∑ j : Fin κ,
          ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
            ((oddRoot s) ^ i.val * star ((oddRoot s) ^ j.val))
        = ∑ i : Fin κ, ∑ s : Fin κ, ∑ j : Fin κ,
            ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
              ((oddRoot s) ^ i.val * star ((oddRoot s) ^ j.val)) := Finset.sum_comm
      _ = ∑ i : Fin κ, ∑ j : Fin κ, ∑ s : Fin κ,
            ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
              ((oddRoot s) ^ i.val * star ((oddRoot s) ^ j.val)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin κ, ∑ j : Fin κ,
            ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
              ∑ s : Fin κ, ((oddRoot s) ^ i.val * star ((oddRoot s) ^ j.val)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ i : Fin κ, ∑ j : Fin κ,
            ((Q.coeff i.val : ℤ) : ℂ) * ((Q.coeff j.val : ℤ) : ℂ) *
              (if i = j then (κ : ℂ) else 0) := by
          simp_rw [sum_oddRoot_pow_sub hκ]
      _ = (κ : ℂ) * ∑ i : Fin κ, ((Q.coeff i.val : ℤ) : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
  exact_mod_cast hC

private lemma short_poly_not_eval_zero {k q : ℕ} (hk : 1 < 2 ^ k) [Fact q.Prime]
    (Q : ℤ[X]) (hQ0 : Q ≠ 0) (hdeg : Q.natDegree < 2 ^ k)
    (hnorm : ∀ i : Fin (2 ^ k), |(Q.coeff i.val : ℝ)| < (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k))
    (r : ZMod q) (hr : r ^ (2 ^ k) = -1) :
    (Q.map (Int.castRingHom (ZMod q))).eval r ≠ 0 := by
  intro heval
  have hdvd := dvd_negacyclicMatrix_det (by positivity) Q (Or.inl hdeg) r hr heval
  have hne0 := negacyclicMatrix_det_ne_zero Q hQ0 hdeg
  have hq_le : (q : ℝ) ≤ |(negacyclicMatrix (κ := 2 ^ k) Q).det| := by
    exact_mod_cast Int.le_abs_of_dvd (Int.cast_ne_zero.mpr hne0) hdvd
  have hdet_norm : (|(negacyclicMatrix (κ := 2 ^ k) Q).det| : ℝ) =
      ∏ s : Fin (2 ^ k), ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ := by
    have h1 := congrArg norm (negacyclicMatrix_det_eq_prod (by positivity) Q (Or.inl hdeg))
    simpa only [Complex.norm_intCast, Complex.norm_prod] using h1
  set κ : ℕ := 2 ^ k
  have hκ_pos : (0 : ℝ) < κ := by positivity
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have h_amgm :
      (∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2) ^ ((1 : ℝ) / κ) ≤
        ((1 : ℝ) / κ) * ∑ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2 := by
    have hsum_w : ∑ _s : Fin κ, ((1 : ℝ) / κ) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hκ_pos.ne']
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / κ)
      (fun s => ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2)
      (fun _ _ => by positivity) hsum_w (fun _ _ => by positivity)
    have hprod_rpow : ∀ (S : Finset (Fin κ)) (f : Fin κ → ℝ),
        (∀ x ∈ S, 0 ≤ f x) →
        (∏ x ∈ S, f x) ^ ((1 : ℝ) / κ) = ∏ x ∈ S, (f x) ^ ((1 : ℝ) / κ) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a S))
            (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
          ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
    rw [hprod_rpow Finset.univ _ (fun _ _ => by positivity)]
    simpa only [Finset.mul_sum] using h
  have h_pars := parseval_oddRoot (by positivity : 0 < κ) Q hdeg
  have h_coeff_sq : ∑ i : Fin κ, (Q.coeff i.val : ℝ) ^ 2 <
      (q : ℝ) ^ ((2 : ℝ) / κ) := by
    have hlt : ∀ i : Fin κ, (Q.coeff i.val : ℝ) ^ 2 <
        ((q : ℝ) ^ ((1 : ℝ) / κ) / √κ) ^ 2 := by
      intro i
      have h1 : |(Q.coeff i.val : ℝ)| < (q : ℝ) ^ ((1 : ℝ) / κ) / √κ := by
        simpa [κ] using hnorm i
      rw [← sq_abs (Q.coeff i.val : ℝ)]
      exact sq_lt_sq' (by linarith [abs_nonneg (Q.coeff i.val : ℝ)]) h1
    have hsum_lt : ∑ i : Fin κ, (Q.coeff i.val : ℝ) ^ 2 <
        ∑ _i : Fin κ, ((q : ℝ) ^ ((1 : ℝ) / κ) / √κ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    refine hsum_lt.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hκ_pos.le]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    field_simp [hκ_pos.ne']
    ring_nf
  have h_prod_sq_lt : (∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2) <
      (q : ℝ) ^ (2 : ℝ) := by
    have h1 : (∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2) ^ ((1 : ℝ) / κ) <
        (q : ℝ) ^ ((2 : ℝ) / κ) := by
      calc (∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2) ^ ((1 : ℝ) / κ)
          ≤ ((1 : ℝ) / κ) * ∑ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ ^ 2 :=
            h_amgm
        _ = ∑ i : Fin κ, (Q.coeff i.val : ℝ) ^ 2 := by
            rw [h_pars, ← mul_assoc, one_div_mul_cancel hκ_pos.ne', one_mul]
        _ < (q : ℝ) ^ ((2 : ℝ) / κ) := h_coeff_sq
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hκ_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hq_pos.le, div_mul_cancel₀ _ hκ_pos.ne'] at h2
    exact h2
  have h_prod_lt : ∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖ < q := by
    have hsq : (∏ s : Fin κ, ‖(Q.map (Int.castRingHom ℂ)).eval (oddRoot s)‖) ^ 2 < (q : ℝ) ^ 2 := by
      rw [Finset.prod_pow] at h_prod_sq_lt
      exact_mod_cast h_prod_sq_lt
    exact lt_of_pow_lt_pow_left₀ 2 hq_pos.le hsq
  rw [← hdet_norm] at h_prod_lt
  rw [Int.cast_abs] at hq_le
  linarith

/-! ### Part 4: Main theorem -/

private lemma centeredLift_cast_mk {q : ℕ} {f : ℤ[X]} (hf : f.Monic) {g : (ZMod q)[X]}
    (hg : f.map (Int.castRingHom (ZMod q)) = g) (p : (ZMod q)[X])
    (a : AdjoinRoot (f.map (Int.castRingHom (ZMod q)))) (ha : HEq a (AdjoinRoot.mk g p)) :
    AdjoinRoot.centeredLift hf a =
      AdjoinRoot.mk f ((p %ₘ g).sum fun i c => monomial i c.valMinAbs) := by
  subst hg
  obtain rfl := eq_of_heq ha
  exact AdjoinRoot.centeredLift_mk hf p

private lemma ajtaiLift_mk {q j : ℕ} (P_raw : (ZMod q)[X]) :
    ajtaiLift (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) P_raw) =
      AdjoinRoot.mk (X ^ (2 ^ j) + 1 : ℤ[X])
        ((P_raw %ₘ (X ^ (2 ^ j) + 1 : (ZMod q)[X])).sum fun i c => monomial i c.valMinAbs) := by
  have hmap_f : (X ^ (2 ^ j) + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)) =
      (X ^ (2 ^ j) + 1 : (ZMod q)[X]) := by
    simp
  exact centeredLift_cast_mk (ajtaiMonic j) hmap_f P_raw _ (by simp)

private lemma partialSplitting_clause2 {j k q : ℕ} (hkj : 2 ^ k ≤ 2 ^ j) (hk : 1 < 2 ^ k)
    [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ∀ y : AjtaiRing q j, y ≠ 0 →
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift y) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k) → IsUnit y := by
  intro y hy0 hnorm
  by_contra hnot_unit
  obtain ⟨roots, hpow, hirr, hprod⟩ := X_pow_d_add_one_eq_prod hkj hk hq
  let d := 2 ^ j
  let κ := 2 ^ k
  let m := 2 ^ (j - k)
  have hkj_le : k ≤ j := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hkj
  have hd_eq : d = m * κ := by
    dsimp [d, m, κ]
    rw [← pow_add, Nat.sub_add_cancel hkj_le]
  obtain ⟨P_raw, rfl⟩ := AdjoinRoot.mk_surjective y
  let f_mod : (ZMod q)[X] := X ^ (2 ^ j) + 1
  let P_rem : (ZMod q)[X] := P_raw %ₘ f_mod
  let P_int : ℤ[X] := P_rem.sum fun i c => monomial i c.valMinAbs
  have hy_lift : ajtaiLift (AdjoinRoot.mk f_mod P_raw) =
      AdjoinRoot.mk (X ^ (2 ^ j) + 1 : ℤ[X]) P_int := ajtaiLift_mk P_raw
  have hP_deg : P_int.natDegree < d ∨ P_int = 0 := by
    by_cases h0 : P_int = 0
    · exact Or.inr h0
    · left
      have hdeg_mod : P_rem.natDegree < d := by
        by_cases hr0 : P_rem = 0
        · simp only [hr0, natDegree_zero]; positivity
        · have hf_monic : f_mod.Monic := monic_X_pow_add_C 1 (by positivity)
          have hlt := Polynomial.degree_modByMonic_lt P_raw hf_monic
          have hdeg_f : f_mod.natDegree = d := by dsimp [f_mod, d]; compute_degree!
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_monic.ne_zero,
            hdeg_f] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by positivity, fun i hi => ?_⟩
      refine (Polynomial.natDegree_monomial_le _).trans_lt ?_
      exact (Polynomial.le_natDegree_of_mem_supp _ hi).trans_lt hdeg_mod
  have hP_ne0 : P_int ≠ 0 := by
    intro h0
    apply hy0
    have hP_rem0 : P_rem = 0 := by
      ext i
      by_contra hci
      have hi : i ∈ P_rem.support := Finsupp.mem_support_iff.mpr hci
      have hsum_coeff : P_int.coeff i = (P_rem.coeff i).valMinAbs := by
        simp only [P_int, Polynomial.sum_def, coeff_finset_sum, coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hmem; exact absurd hi hmem
      rw [h0, coeff_zero, eq_comm] at hsum_coeff
      have h0' : P_rem.coeff i = 0 := by
        simpa [ZMod.coe_valMinAbs] using congrArg (Int.cast (R := ZMod q)) hsum_coeff
      exact hci h0'
    rw [show AdjoinRoot.mk f_mod P_raw = AdjoinRoot.mk f_mod P_rem from
      AdjoinRoot.mk_eq_mk.mpr ⟨P_raw /ₘ f_mod, by
        dsimp [P_rem]
        rw [Polynomial.modByMonic_eq_sub_mul_div P_raw f_mod]
        ring⟩]
    simp [hP_rem0]
  have hnot_coprime :
      ¬ IsCoprime (P_int.map (Int.castRingHom (ZMod q))) (X ^ d + 1 : (ZMod q)[X]) := by
    intro hcop
    apply hnot_unit
    have hmap_P : P_int.map (Int.castRingHom (ZMod q)) = P_rem := by
      simp only [P_int, Polynomial.sum_def, Polynomial.map_sum, Polynomial.map_monomial,
        Int.coe_castRingHom, ZMod.coe_valMinAbs]
      exact Polynomial.sum_monomial_eq P_rem
    have hy_mk : AdjoinRoot.mk f_mod P_raw = AdjoinRoot.mk (X ^ d + 1 : (ZMod q)[X])
        (P_int.map (Int.castRingHom (ZMod q))) := by
      rw [hmap_P]
      exact (AdjoinRoot.mk_eq_mk.mpr ⟨-(P_raw /ₘ f_mod), by
        dsimp [P_rem]
        rw [Polynomial.modByMonic_eq_sub_mul_div P_raw f_mod]
        ring⟩).symm
    rw [hy_mk]
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk (X ^ d + 1 : (ZMod q)[X]) a, ?_⟩
    have hmk := congrArg (AdjoinRoot.mk (X ^ d + 1 : (ZMod q)[X])) hab
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one,
      mul_comm] at hmk
    exact hmk
  have hex_t : ∃ t : Fin κ, (X ^ m - C (roots t)) ∣ P_int.map (Int.castRingHom (ZMod q)) := by
    by_contra hall
    push Not at hall
    apply hnot_coprime
    rw [hprod]
    refine IsCoprime.prod_right fun t _ => ?_
    exact ((hirr t).coprime_iff_not_dvd.mpr (hall t)).symm
  obtain ⟨t, ht_dvd⟩ := hex_t
  set r := roots t
  have hr_pow : r ^ (2 ^ k) = -1 := hpow t
  let Q_block : Fin m → ℤ[X] := fun s =>
    ∑ i : Fin κ, C (P_int.coeff (i.val * m + s.val)) * X ^ i.val
  have hex_s : ∃ s : Fin m, Q_block s ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne0
    ext n
    by_cases hn : n < d
    · have hm_pos : 0 < m := by positivity
      have hn_lt : n / m < κ := by
        rw [Nat.div_lt_iff_lt_mul hm_pos, mul_comm κ m, ← hd_eq]
        exact hn
      have hs_lt : n % m < m := Nat.mod_lt n hm_pos
      have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (n / m)) (hall ⟨n % m, hs_lt⟩)
      simp only [Q_block, coeff_finset_sum, coeff_C_mul_X_pow, coeff_zero] at hcoeff
      have hsum_eq : (∑ i : Fin κ, if n / m = i.val then P_int.coeff (i.val * m + n % m) else 0) =
          P_int.coeff n := by
        rw [Finset.sum_eq_single ⟨n / m, hn_lt⟩]
        · simp [Nat.div_add_mod' n m]
        · intro i _ hne
          simp [show n / m ≠ i.val from fun h => hne (Fin.ext h.symm)]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simpa [hsum_eq] using hcoeff
    · rcases hP_deg with hlt | h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · simp [h0]
  obtain ⟨s, hs0⟩ := hex_s
  have hQ_deg : (Q_block s).natDegree < κ := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by positivity, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt
  have hQ_norm : ∀ i : Fin κ,
      |((Q_block s).coeff i.val : ℝ)| < (q : ℝ) ^ ((1 : ℝ) / κ) / √κ := by
    intro i
    have hcoeff_eq : (Q_block s).coeff i.val = P_int.coeff (i.val * m + s.val) := by
      simp only [Q_block, coeff_finset_sum, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        simp [show i.val ≠ i'.val from fun h => hne (Fin.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hcoeff_eq]
    have hidx : i.val * m + s.val < d := by
      have hm_pos : 0 < m := by positivity
      have hi_le : i.val + 1 ≤ κ := i.isLt
      have hs_lt : s.val < m := s.isLt
      calc i.val * m + s.val < i.val * m + m := by omega
        _ = (i.val + 1) * m := by ring
        _ ≤ κ * m := Nat.mul_le_mul_right m hi_le
        _ = d := by rw [hd_eq, mul_comm]
    have hsup : |(P_int.coeff (i.val * m + s.val) : ℝ)| ≤
        AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (AdjoinRoot.mk f_mod P_raw)) := by
      rw [hy_lift, AdjoinRoot.coeffSupNorm_mk]
      have hdeg_aj : (X ^ (2 ^ j) + 1 : ℤ[X]).natDegree = 2 ^ j :=
        Polynomial.natDegree_X_pow_add_C
      have hmod_self : P_int %ₘ (X ^ (2 ^ j) + 1 : ℤ[X]) = P_int := by
        rw [Polynomial.modByMonic_eq_self_iff (ajtaiMonic j)]
        rcases hP_deg with hlt | h0
        · rw [Polynomial.degree_eq_natDegree hP_ne0,
            Polynomial.degree_eq_natDegree (ajtaiMonic j).ne_zero, hdeg_aj]
          exact WithBot.coe_lt_coe.mpr hlt
        · exact absurd h0 hP_ne0
      have hle := norm_le_pi_norm (fun t : Fin (X ^ (2 ^ j) + 1 : ℤ[X]).natDegree =>
        (P_int %ₘ (X ^ (2 ^ j) + 1 : ℤ[X])).coeff t.val) ⟨i.val * m + s.val, by
          rw [hdeg_aj]; exact hidx⟩
      simpa [hmod_self, Int.norm_eq_abs] using hle
    exact hsup.trans_lt (by simpa [κ, f_mod] using hnorm)
  have hQ_eval : ((Q_block s).map (Int.castRingHom (ZMod q))).eval r = 0 := by
    let P_mod := P_int.map (Int.castRingHom (ZMod q))
    let Q_rem : (ZMod q)[X] :=
      ∑ s' : Fin m, C (((Q_block s').map (Int.castRingHom (ZMod q))).eval r) * X ^ s'.val
    have hP_sum : P_mod = ∑ s' : Fin m, ∑ i : Fin κ,
        C ((P_int.coeff (i.val * m + s'.val) : ℤ) : ZMod q) * X ^ (i.val * m + s'.val) := by
      ext n
      simp only [P_mod, Polynomial.coeff_map, coeff_finset_sum]
      by_cases hn : n < d
      · have hm_pos : 0 < m := by positivity
        have hn_lt : n / m < κ := by
          rw [Nat.div_lt_iff_lt_mul hm_pos, mul_comm κ m, ← hd_eq]
          exact hn
        have hs_lt : n % m < m := Nat.mod_lt n hm_pos
        rw [Finset.sum_eq_single ⟨n % m, hs_lt⟩]
        · rw [Finset.sum_eq_single ⟨n / m, hn_lt⟩]
          · simp [Nat.div_add_mod' n m]
          · intro i _ hne
            have hne' : i.val * m + n % m ≠ n := by
              intro heq
              apply hne
              exact Fin.ext (by
                have := congrArg (· / m) heq
                rw [mul_comm i.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hs_lt,
                  add_zero] at this
                exact this)
            simp [hne'.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro s' _ hne
          rw [Finset.sum_eq_zero]
          intro i _
          have hne' : i.val * m + s'.val ≠ n := by
            intro heq
            apply hne
            exact Fin.ext (by
              have := congrArg (· % m) heq
              rw [mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt s'.isLt] at this
              exact this)
          simp [hne'.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hzero : P_int.coeff n = 0 := by
          rcases hP_deg with hlt | h0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · simp [h0]
        rw [hzero, map_zero, eq_comm]
        refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun i _ => ?_
        have hlt : i.val * m + s'.val < d := by
          have hm_pos : 0 < m := by positivity
          have hi_le : i.val + 1 ≤ κ := i.isLt
          have hs_lt : s'.val < m := s'.isLt
          calc i.val * m + s'.val < i.val * m + m := by omega
            _ = (i.val + 1) * m := by ring
            _ ≤ κ * m := Nat.mul_le_mul_right m hi_le
            _ = d := by rw [hd_eq, mul_comm]
        simp [show n ≠ i.val * m + s'.val by omega]
    have hdvd_diff : (X ^ m - C r) ∣ P_mod - Q_rem := by
      have hQ_sum : Q_rem = ∑ s' : Fin m, ∑ i : Fin κ,
          C ((P_int.coeff (i.val * m + s'.val) : ℤ) : ZMod q) *
            (C (r ^ i.val) * X ^ s'.val) := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        simp only [Q_block, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X]
        rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [eval_mul, eval_C, eval_pow, eval_X, Int.coe_castRingHom, C_mul, C_pow,
          mul_assoc]
      rw [hP_sum, hQ_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun s' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      have hpow_eq : (X : (ZMod q)[X]) ^ (i.val * m + s'.val) =
          (X ^ m) ^ i.val * X ^ s'.val := by
        rw [pow_add, mul_comm i.val m, pow_mul]
      rw [hpow_eq, ← mul_sub, ← sub_mul]
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
      rw [C_pow]
      exact sub_dvd_pow_sub_pow (X ^ m) (C r) i.val
    have hdvd_Q : (X ^ m - C r) ∣ Q_rem := by
      have h1 : Q_rem = P_mod - (P_mod - Q_rem) := by ring
      rw [h1]
      exact dvd_sub ht_dvd hdvd_diff
    have hQ_zero : Q_rem = 0 := by
      by_contra hne
      have hdeg_Q : Q_rem.natDegree < (X ^ m - C r).natDegree := by
        have hm_pos : 0 < m := by positivity
        have hdeg_g : (X ^ m - C r).natDegree = m := by
          rw [Polynomial.natDegree_X_pow_sub_C]
        rw [hdeg_g]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by positivity, fun s' _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt s'.isLt
      exact hne (Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd_Q hdeg_Q)
    have hcoeff := congrArg (fun p : (ZMod q)[X] => p.coeff s.val) hQ_zero
    simp only [Q_rem, coeff_finset_sum, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro s' _ hne
      simp [show s.val ≠ s'.val from fun h => hne (Fin.ext h.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact short_poly_not_eval_zero hk (Q_block s) hs0 hQ_deg
    (fun i => by simpa [κ] using hQ_norm i) r hr_pow hQ_eval

/-- **Short elements are invertible in partially splitting cyclotomic rings.** Let $d = 2^j$ and
$\kappa = 2^k$ be powers of two with $d \ge \kappa > 1$, and let $q$ be a prime with
$q \equiv 2\kappa + 1 \pmod{4\kappa}$. Let $R_q = \mathbb{Z}_q[X]/(X^d + 1)$, where
$\mathbb{Z}_q$ is the field of integers modulo $q$. For $y \in R_q$, write $\|y\|_\infty$ for the
largest absolute value of the coefficients of the representative of $y$ of degree less than $d$,
each coefficient taken as the congruent integer of least absolute value, which lies in
$[-(q-1)/2, (q-1)/2]$ as $q$ is odd. Then:

* $X^d + 1$ factors over $\mathbb{Z}_q$ into exactly $\kappa$ irreducible polynomials of degree
  $d/\kappa$: its monic irreducible factors, counted with multiplicity, are $\kappa$ in number
  and each has degree $d/\kappa$;
* every nonzero $y \in R_q$ with $\|y\|_\infty < q^{1/\kappa}/\sqrt{\kappa}$ is a unit of $R_q$;
* every finite set $C \subseteq R_q$ with $\|a - b\|_\infty < q^{1/\kappa}/\sqrt{\kappa}$ for all
  $a, b \in C$ is a strong sampling set: $a - b$ is a unit of $R_q$ for all distinct
  $a, b \in C$.

Here $q^{1/\kappa}$ is the real power, $\sqrt{\kappa}$ the real square root, and $d/\kappa$ is
exact since $\kappa$ divides $d$.

Source: Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018),
version of February 16, 2018: Corollary 1.2 (Section 1.2, proved in Section 3.2) states the first
two clauses, with the norm of Section 2.4. The source does not state the third clause; it
applies the second to the differences of challenges (Section 1.2, after Corollary 1.2, and
Section 3.3). -/
public theorem partialSplitting_and_isUnit_of_short {j k : ℕ} (hkj : 2 ^ k ≤ 2 ^ j)
    (hk : 1 < 2 ^ k) {q : ℕ} [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ((normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X])).card = 2 ^ k ∧
      ∀ g ∈ normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X]), g.natDegree = 2 ^ j / 2 ^ k) ∧
    (∀ y : AjtaiRing q j, y ≠ 0 →
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift y) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k) → IsUnit y) ∧
    ∀ C : Finset (AjtaiRing q j),
      (∀ a ∈ C, ∀ b ∈ C, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (a - b)) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k)) →
      IsStrongSamplingSet C := by
  refine ⟨partialSplitting_clause1 hkj hk hq, partialSplitting_clause2 hkj hk hq, ?_⟩
  intro C hC
  rw [isStrongSamplingSet_iff]
  intro a ha b hb hab
  exact partialSplitting_clause2 hkj hk hq (a - b) (sub_ne_zero.mpr hab) (hC a ha b hb)

end Cslib.Crypto.Protocols.LatticeFolding
