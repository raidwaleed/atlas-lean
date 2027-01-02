/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Multiplicity of F-pure local rings (AimPL, Test ideals and multiplier ideals, Problem 2.45)

AimPL, Test ideals and multiplier ideals, Problem 2.45 (K. Schwede): if `R` is a local,
equidimensional, `F`-pure ring of dimension `d` with embedding dimension `n`, is the multiplicity of
`R` at most `(n choose d)`?
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import MathlibExt.RingTheory.HilbertSamuel.FunctionBridge
import MathlibExt.RingTheory.HilbertSamuel.Reduction
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Flat.Localization

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted

/-!
Source: AimPL: Test ideals and multiplier ideals, Problem 2.45 (K. Schwede),
http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by Huneke-Watanabe at the
AIM workshop). UnsolvedMath record UM-20000295 (`AIM-ALGEBRAIC_GEOMETRY-0295`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Rings are Noetherian local rings of prime characteristic `p`, the setting of `F`-purity. `F`-pure is
Huneke and Watanabe's definition (3): `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is injective for every
`R`-module `M`, where `F_* R` is `R` with `r • x = r ^ p * x`; modules range over the universe of
`R`. The embedding dimension `dim_k 𝔪 / 𝔪²` (the question's `n`) is written `v`, as by Huneke and
Watanabe. The multiplicity is `e(R) = lim_m d! ℓ(R / 𝔪ᵐ) / mᵈ`; the bound is stated on the limit
superior (for every `ε > 0`, eventually `d! ℓ(R / 𝔪ᵐ) ≤ ((v choose d) + ε) mᵈ`), which equals `e(R)`
because the limit exists (Hilbert-Samuel). The question's equidimensionality hypothesis is dropped:
Huneke and Watanabe's theorem does not assume it, so the statement is stronger than the question.

We prove the finite bound `ℓ(R / 𝔪ⁿ⁺¹) ≤ (n + d choose d) (v choose d)`. First we pass to
`R[X]` localized at the extension of `𝔪` to make the residue field infinite. This preserves
colengths and the contraction of ideals under Frobenius. The reduction argument then gives
`d` generators among `v` generating `𝔪` whose ideal `J` satisfies `𝔪ⁿ⁺ᶜ ≤ Jⁿ` for a fixed `c`.
Contracting a sufficiently high Frobenius power gives `𝔪ᵈ⁺¹ ≤ J`. The two binomial coefficients
come from bounding the colengths of `Jⁿ⁺¹` and of `J` using the two groups of generators.
-/

universe u

/-- The Frobenius pushforward `F_* R` (written `R^{1/p}` by Huneke and Watanabe): a copy of the
additive group of `R`, made an `R`-module below through `r • x = r ^ p * x`. -/
def FrobeniusPushforward (R : Type u) (_p : ℕ) : Type u := R

/-- `F_* R` has the additive group of `R`. -/
instance instAddCommGroupFrobeniusPushforwardOfCommRing (R : Type u) [CommRing R] (p : ℕ) :
    AddCommGroup (FrobeniusPushforward R p) :=
  inferInstanceAs (AddCommGroup R)

/-- `R` acts on `F_* R` through the Frobenius: `r • x = r ^ p * x`. -/
noncomputable instance instModuleFrobeniusPushforwardOfExpChar (R : Type u) [CommRing R]
    (p : ℕ) [ExpChar R p] : Module R (FrobeniusPushforward R p) :=
  Module.compHom R (frobenius R p)

/-- `R` is `F`-pure: for every `R`-module `M` the map `M → M ⊗_R F_* R`, `m ↦ m ⊗ 1`, is
injective (Huneke and Watanabe, definition (3)). -/
def IsFPure (R : Type u) [CommRing R] (p : ℕ) [ExpChar R p] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Function.Injective fun m : M => m ⊗ₜ[R] (show FrobeniusPushforward R p from (1 : R))

/-- The embedding dimension `dim_k 𝔪 / 𝔪²` of a local ring. -/
noncomputable def embeddingDimension (R : Type u) [CommRing R] [IsLocalRing R] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)

/-- Schwede's question (AimPL, Test ideals and multiplier ideals, Problem 2.45): a Noetherian
`F`-pure local ring of prime characteristic, dimension `d` and embedding dimension `v` has
multiplicity `e(R) = lim d! ℓ(R / 𝔪ⁿ) / nᵈ` at most `(v choose d)`, stated as
`limsup d! ℓ(R / 𝔪ⁿ) / nᵈ ≤ (v choose d)`, with `ℓ(R / 𝔪ⁿ)` MathlibExt's
`Ideal.hilbertSamuelFunction` of `𝔪`, which is `(Module.length R (R ⧸ 𝔪 ^ n)).toNat`
(`Ideal.hilbertSamuelFunction_eq_length_quotient` in
`MathlibExt.RingTheory.HilbertSamuel.FunctionBridge`). -/
def fPureMultiplicityBound : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p], IsFPure R p → ∀ d : ℕ, ringKrullDim R = d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop,
        (d.factorial : ℝ) * (IsLocalRing.maximalIdeal R).hilbertSamuelFunction R n ≤
          (((embeddingDimension R).choose d : ℕ) + ε) * (n : ℝ) ^ d

open IsLocalRing Polynomial TensorProduct

section Frobenius

variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- Let `A` be a commutative algebra over a commutative ring `R`, let `I` be an ideal of `R[X]`, and
let `x` be an element of `R[X]` whose image in `A[X]` lies in the ideal generated by the image of
`I`. Then the class of `x` modulo `I`, tensored with `1`, vanishes in `(R[X] / I) ⊗[R] A`. -/
private lemma mk_tmul_one_eq_zero {A : Type*} [CommRing A] [Algebra R A] (I : Ideal R[X]) (x : R[X])
    (hx : x.map (algebraMap R A) ∈ I.map (mapRingHom (algebraMap R A))) :
    Ideal.Quotient.mk I x ⊗ₜ[R] (1 : A) = 0 := by
  let L := (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := A)).comp (Ideal.Quotient.mk I)
  let D := eval₂RingHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom (L X)
  have hD : D.comp (mapRingHom (algebraMap R A)) = L :=
    ringHom_ext (fun _ => by simp [D, L, IsScalarTower.algebraMap_apply R R[X] (R[X] ⧸ I)])
      (by simp [D])
  have hI : I.map (mapRingHom (algebraMap R A)) ≤ RingHom.ker D := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hD, ← RingHom.comap_ker]
    exact I.mk_ker.ge.trans (Ideal.comap_mono bot_le)
  exact (RingHom.congr_fun hD x).symm.trans (hI hx)

-- Contracting exponents by p turns g ^ p * f into the product of g, with Frobenius applied to its
-- coefficients, and the contraction of f. So x, with Frobenius applied to its coefficients, lies in
-- the extension of I along Frobenius on coefficients, and F-purity applies to R[X] / I.
private lemma polynomial_contraction (h : IsFPure R p) (I : Ideal R[X]) (x : R[X])
    (hx : x ^ p ∈ I.map (frobenius R[X] p)) : x ∈ I := by
  have hp0 := hp.out.ne_zero
  have hc (u : R[X]) (hu : u ∈ I.map (frobenius R[X] p)) :
      contract p u ∈ I.map (mapRingHom (frobenius R p)) := by
    induction hu using Submodule.closure_induction with
    | zero => simp [contract]
    | add _ _ _ _ ha hb => rw [contract_add hp0]; exact add_mem ha hb
    | smul_mem f _ hg =>
      obtain ⟨g, hg, rfl⟩ := hg
      rw [smul_eq_mul, frobenius_def, ← map_frobenius_expand, map_expand, contract_mul_expand hp0]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hg)
  have hx' := hc _ hx
  rw [← map_frobenius_expand, map_expand, contract_expand p hp0] at hx'
  have hz := @mk_tmul_one_eq_zero R _ R _ (frobenius R p).toAlgebra I x hx'
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ (Eq.trans hz
    (zero_tmul (N := FrobeniusPushforward R p) _ _).symm))

private lemma localization_contraction (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] [CharP S p]
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    (I : Ideal S) (x : S) (hx : x ^ p ∈ I.map (frobenius S p)) : x ∈ I := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq M x
  rw [← IsLocalization.map_under M S I] at hx ⊢
  rw [Ideal.map_map, show (frobenius S p).comp (algebraMap R S) =
      (algebraMap R S).comp (frobenius R p) from RingHom.ext fun r =>
        ((algebraMap R S).map_frobenius p r).symm, ← Ideal.map_map, ← IsLocalization.mk'_pow,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hx
  obtain ⟨s, hs, ha⟩ := hx
  refine (IsLocalization.mk'_mem_map_algebraMap_iff ..).mpr ⟨s, hs, h _ _ ?_⟩
  rw [mul_pow]
  exact Ideal.mem_of_dvd _ (mul_dvd_mul_right (dvd_pow_self s hp.out.ne_zero) _) ha

private lemma iterate_contraction
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    (I : Ideal R) (x : R) (e : ℕ) (hx : x ^ p ^ e ∈ I.map (iterateFrobenius R p e)) : x ∈ I := by
  induction e with
  | zero => simpa using hx
  | succ e ih =>
    rw [pow_succ p, pow_mul, add_comm e, iterateFrobenius_add, iterateFrobenius_one,
      ← Ideal.map_map] at hx
    exact ih (h _ _ hx)

private lemma pow_le_frobenius_power {d : ℕ} (y : Fin d → R) (e : ℕ) :
    Ideal.span (Set.range y) ^ (d * p ^ e + 1) ≤
      (Ideal.span (Set.range y)).map (iterateFrobenius R p e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Fin.cons_self_tail y, Fin.range_cons, Ideal.span_insert, Ideal.map_sup,
      Nat.succ_mul, Nat.add_comm _ (p ^ e), add_assoc]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih _))
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, iterateFrobenius_def]

-- Take q large enough to absorb the shift c. Every product of dq + 1 generators contains
-- a qth power, so contracting Frobenius takes the resulting inclusion back to the reduction.
private lemma pow_le_reduction
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    {d c : ℕ} (y : Fin d → R) (M : Ideal R)
    (hc : ∀ n : ℕ, M ^ (n + c) ≤ Ideal.span (Set.range y) ^ n) :
    M ^ (d + 1) ≤ Ideal.span (Set.range y) := by
  intro x hx
  apply iterate_contraction h _ x c
  apply pow_le_frobenius_power y c
  apply hc
  have hq : c < p ^ c := Nat.lt_pow_self hp.out.one_lt
  have hle : d * p ^ c + 1 + c ≤ (d + 1) * p ^ c := by rw [Nat.succ_mul]; omega
  apply Ideal.pow_le_pow_right hle
  rw [pow_mul]
  exact Ideal.pow_mem_pow hx _

end Frobenius

open Order

private lemma residue_length (R : Type*) [CommRing R] [IsLocalRing R] :
    Module.length R (R ⧸ maximalIdeal R) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R)))

private lemma coheight_bound {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Infinite (ResidueField R)] {p : ℕ} [Fact p.Prime] [CharP R p]
    (h : ∀ (I : Ideal R) (x : R), x ^ p ∈ I.map (frobenius R p) → x ∈ I)
    {d v C : ℕ} (hdv : d ≤ v)
    (hg : ∀ n : ℕ, coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d) ^ d * C))
    (x : Fin v → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) (n : ℕ) :
    coheight (maximalIdeal R ^ (n + 1)) ≤ ↑((n + d).choose d * v.choose d) := by
  obtain ⟨y, z, c, hyz, hc⟩ := Ideal.exists_reduction_of_coheight_le hdv hg x hx
  let J := Ideal.span (Set.range y)
  have hy : J ≤ maximalIdeal R := le_sup_left.trans hyz.le
  have hz : Ideal.span (Set.range z) ≤ maximalIdeal R := le_sup_right.trans hyz.le
  have hz' : Ideal.span (Set.range z) ^ (d + 1) ≤ J :=
    (pow_le_pow_left' hz _).trans (pow_le_reduction h y _ hc)
  have hJ := Ideal.coheight_sup_pow_le_choose z J d
  rw [sup_eq_left.mpr hz', hyz, Nat.add_sub_of_le hdv, Nat.choose_symm hdv,
    ← Module.length_quotient (N := maximalIdeal R), residue_length, mul_one] at hJ
  have hy' := Ideal.coheight_sup_pow_le_choose y ⊥ n
  rw [bot_sup_eq, bot_sup_eq] at hy'
  rw [Nat.cast_mul]
  exact (coheight_anti (pow_le_pow_left' hy _)).trans (hy'.trans (mul_le_mul' le_rfl hJ))

private lemma coheight_baseChange (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (n : ℕ) :
    coheight (maximalIdeal S ^ n) = coheight (maximalIdeal R ^ n) := by
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr hm.le
  rw [← hm, ← Ideal.map_pow, ← Module.length_quotient, ← Module.length_quotient,
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S
      (maximalIdeal R ^ n)).toLinearEquiv.length_eq,
    length_baseChange, hm, residue_length, mul_one]

-- The powers of X have pairwise distinct images modulo the extended maximal ideal.
private lemma infinite_residue (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R[X] S] [IsLocalization.AtPrime S ((maximalIdeal R).map C)] :
    Infinite (ResidueField S) := by
  apply Infinite.of_injective (fun n : ℕ => residue S (algebraMap R[X] S (X ^ n)))
  intro i j hij
  by_contra hne
  have h : (X ^ i - X ^ j : R[X]) ∈ (maximalIdeal R).map C := by
    rwa [← IsLocalization.AtPrime.under_maximalIdeal S ((maximalIdeal R).map C), Ideal.mem_under,
      ← residue_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
  simpa [coeff_X_pow, hne] using Ideal.mem_map_C_iff.mp h i

private lemma hilbertSamuel_bound (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] (h : IsFPure R p)
    {d : ℕ} (hd : ringKrullDim R = d) (n : ℕ) :
    (maximalIdeal R).hilbertSamuelFunction R (n + 1) ≤
      (n + d).choose d * (embeddingDimension R).choose d := by
  let P := (maximalIdeal R).map (C : R →+* R[X])
  let S := Localization.AtPrime P
  have hinf : Infinite (ResidueField S) := infinite_residue R S
  have hchar : CharP S p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero R p, map_zero]
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    rw [IsScalarTower.algebraMap_eq R R[X] S, ← Ideal.map_map]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal P S
  have hdv := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hd] at hdv
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  let x : Fin s.card → R := (↑) ∘ s.equivFin.symm
  have hx : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [s.equivFin.symm.surjective.range_comp, Subtype.range_coe]
    exact hspan
  have hxS : Ideal.span (Set.range (algebraMap R S ∘ x)) = maximalIdeal S := by
    rw [Set.range_comp, ← Ideal.map_span, hx, hm]
  obtain ⟨B, hg⟩ := Ideal.exists_coheight_pow_le hd
  have hd' : d ≤ s.card := by rw [hs]; exact_mod_cast hdv
  have hb := coheight_bound
    (localization_contraction P.primeCompl S (polynomial_contraction h)) hd'
    (fun m => (coheight_baseChange R S hm (m + 1)).trans_le (hg m)) _ hxS n
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  rw [coheight_baseChange R S hm, hs, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hb
  rw [Ideal.hilbertSamuelFunction_eq_length_quotient, Module.length_quotient]
  exact ENat.toNat_le_of_le_natCast hb

open Filter Topology

/--
Resolved true: Huneke and Watanabe proved that every Noetherian `F`-pure local ring of prime
characteristic with dimension `d` and embedding dimension `v` has multiplicity `e(R) ≤ (v choose
d)`, without the question's equidimensionality hypothesis; AimPL records the problem as answered
positively by Huneke and Watanabe. Source: AimPL: Test ideals and multiplier ideals, Problem 2.45
(K. Schwede), http://aimpl.org/testandmultiplierideals/2/ (remark: answered positively by
Huneke-Watanabe at the AIM workshop); resolution: C. Huneke and K.-i. Watanabe, Upper bound of
multiplicity of F-pure rings, Proc. Amer. Math. Soc. 143 (2015), 5021-5026, arXiv:1310.0584, Theorem
3.1(2): a Noetherian local ring (R, m) of dimension d and embedding dimension v that is F-pure has
e(R) ≤ (v choose d); AimPL records Problem 2.45 as answered positively by Huneke-Watanabe,
https://doi.org/10.1090/proc/12851.
-/
public theorem fPureMultiplicityBound_holds : fPureMultiplicityBound := by
  intro R _ _ _ p _ _ h d hd ε hε
  let B := (embeddingDimension R).choose d
  have hlim : Tendsto (fun n : ℕ => (1 + (d : ℝ) / n) ^ d * B) atTop (𝓝 (B : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((h0.const_add 1).pow d).mul_const (B : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right (B : ℝ) hε)),
    eventually_gt_atTop 0] with n hn hn0
  have hnat : d.factorial * (maximalIdeal R).hilbertSamuelFunction R n ≤ (n + d) ^ d * B := by
    have hm := (maximalIdeal R).hilbertSamuelFunction_monotone R (Nat.le_succ n)
    refine (Nat.mul_le_mul_left _ (hm.trans (hilbertSamuel_bound R h hd n))).trans ?_
    rw [← mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_right _ (Nat.ascFactorial_le_pow_add n d)
  have hn' : (1 + (d : ℝ) / n) ^ d * B < B + ε := hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  calc
    _ ≤ ((n : ℝ) + d) ^ d * B := by exact_mod_cast hnat
    _ = (1 + (d : ℝ) / n) ^ d * B * (n : ℝ) ^ d := by
      rw [mul_right_comm _ (B : ℝ), ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hn'.le (pow_nonneg hpos.le _)

end MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted
