/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

open CategoryTheory Polynomial TensorProduct

noncomputable section

universe u v

namespace MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted

/-- `hs_AllLE R d`: every object of `ModuleCat.{v} R` has projective dimension `≤ d`. -/
private def hs_AllLE (R : Type u) [Ring R] (d : ℕ) : Prop :=
  ∀ (N : ModuleCat.{v} R), CategoryTheory.HasProjectiveDimensionLE N d

/-- `hs_mapX f`: the `R[X]`-linear extension of `PolynomialModule.map R f`. -/
private def hs_mapX {R : Type u} [CommRing R] {L L' : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (f : L →ₗ[R] L') : PolynomialModule R L →ₗ[R[X]] PolynomialModule R L' where
  toFun := PolynomialModule.map R f
  map_add' := map_add _
  map_smul' := fun p q => by
    change PolynomialModule.map R f (p • q) = p • PolynomialModule.map R f q
    rw [PolynomialModule.map_smul, Algebra.algebraMap_self, Polynomial.map_id]

/-- Extension of scalars to `R[X]` preserves categorical projectivity. -/
private theorem hs_projective_polynomialModule {R : Type u} [CommRing R] [Small.{v} R[X]]
    {L : Type v} [AddCommGroup L] [Module R L] [Module.Projective R L] :
    Projective (ModuleCat.of R[X] (PolynomialModule R L)) :=
  (IsProjective.iff_projective _).mp <| Module.Projective.of_equiv'
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R L)

/-- Base change of projective dimension along `R → R[X]`. -/
private theorem hs_baseChange_pd {R : Type u} [CommRing R] [Small.{v} R] [Small.{v} R[X]]
    (d : ℕ) (L : Type v) [AddCommGroup L] [Module R L]
    [HasProjectiveDimensionLE (ModuleCat.of R L) d] :
    HasProjectiveDimensionLE (ModuleCat.of R[X] (PolynomialModule R L)) d := by
  induction d generalizing L with
  | zero =>
      have hmod : Module.Projective R L := (IsProjective.iff_projective L).mpr
        ((projective_iff_hasProjectiveDimensionLE_zero _).mpr ‹_›)
      exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hs_projective_polynomialModule
  | succ d ih =>
      rcases ModuleCat.enoughProjectives.1 (ModuleCat.of R L) with ⟨⟨P, f⟩⟩
      have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective _).mp ‹_›
      have T_exact : (LinearMap.shortComplexKer f.hom).ShortExact :=
        LinearMap.shortExact_shortComplexKer hsurj
      have hK : HasProjectiveDimensionLT (LinearMap.shortComplexKer f.hom).X₁ (d + 1) :=
        (T_exact.hasProjectiveDimensionLT_X₃_iff d ‹_›).mp ‹_›
      have ihK := ih (LinearMap.ker f.hom)
      have hcomp : (hs_mapX f.hom).comp (hs_mapX (LinearMap.ker f.hom).subtype) = 0 := by
        refine LinearMap.ext fun q => PolynomialModule.coeff_eq_zero.mp ?_
        ext n
        exact (q.coeff n).property
      let T' := ShortComplex.mk (ModuleCat.ofHom (hs_mapX (LinearMap.ker f.hom).subtype))
        (ModuleCat.ofHom (hs_mapX f.hom)) (by
          rw [← ModuleCat.ofHom_comp, hcomp, ModuleCat.ofHom_zero])
      have hPmod : Module.Projective R (P : Type v) :=
        (IsProjective.iff_projective (P : Type v)).mpr ‹_›
      have hPX₂ : Projective T'.X₂ := hs_projective_polynomialModule
      have T'_exact : T'.ShortExact := by
        have hinj := Submodule.injective_subtype (LinearMap.ker f.hom)
        refine ModuleCat.shortComplex_shortExact T' ?_ ?_ ?_
        · change Function.Exact (PolynomialModule.map R (LinearMap.ker f.hom).subtype)
            (PolynomialModule.map R f.hom)
          rw [PolynomialModule.map, PolynomialModule.map, LinearEquiv.postcomp_exact_iff_exact,
            LinearEquiv.conj_symm_exact_iff_exact, LinearEquiv.precomp_exact_iff_exact]
          rw [LinearMap.exact_iff, Finsupp.ker_mapRange,
            Finsupp.range_mapRange_linearMap _ (LinearMap.ker_eq_bot.mpr hinj),
            Submodule.range_subtype]
        · intro p q h
          apply PolynomialModule.coeff_injective
          exact Finsupp.mapRange_injective _ (map_zero _) hinj (congrArg PolynomialModule.coeff h)
        · intro q
          obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective _ (map_zero f.hom) hsurj q.coeff
          exact ⟨PolynomialModule.ofCoeff R c, PolynomialModule.coeff_injective hc⟩
      exact (T'_exact.hasProjectiveDimensionLT_X₃_iff d hPX₂).mpr ihK

/-- Coefficients of `X • q` at a successor index. -/
private theorem hs_coeff_X_smul_succ {R : Type u} [CommRing R] {N : Type v}
    [AddCommGroup N] [Module R N] (q : PolynomialModule R N) (n : ℕ) :
    ((Polynomial.X : R[X]) • q).coeff (n + 1) = q.coeff n := by
  rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply]
  simp

section hs_char

variable {R : Type u} [CommRing R] {N : Type v}
  [AddCommGroup N] [Module R[X] N] [Module R N] [IsScalarTower R R[X] N]

/- For an `R[X]`-module `N`, this instance lets `R[X]` act on the coefficients of
`PolynomialModule R N`. Here `R[X]` acts through `PolynomialModule.polynomialModule`. -/
attribute [-instance] PolynomialModule.instSMul

/-- Evaluation of coefficients: `Σ single i mᵢ ↦ Σ Xⁱ • mᵢ`. -/
private def hs_phi : PolynomialModule R N →ₗ[R[X]] N where
  toFun q := PolynomialModule.eval (Polynomial.X : R[X]) (PolynomialModule.map R[X] .id q)
  map_add' := by simp
  map_smul' p q := by
    rw [PolynomialModule.map_smul, PolynomialModule.eval_smul, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_X_left_apply, RingHom.id_apply]

/-- `p ↦ X • p − (X acting on each coefficient)`. -/
private def hs_psi : PolynomialModule R N →ₗ[R[X]] PolynomialModule R N :=
  (Polynomial.X : R[X]) • (LinearMap.id : PolynomialModule R N →ₗ[R[X]] _) -
    hs_mapX (Algebra.lsmul R R N (Polynomial.X : R[X]))

/-- `hs_phi` on singletons. -/
private theorem hs_phi_single (i : ℕ) (m : N) :
    hs_phi (PolynomialModule.single R i m) = (Polynomial.X : R[X]) ^ i • m := by
  simp [hs_phi]

/-- `hs_psi` on singletons. -/
private theorem hs_psi_single (i : ℕ) (m : N) :
    hs_psi (PolynomialModule.single R i m) = PolynomialModule.single R (i + 1) m
      - PolynomialModule.single R i ((Polynomial.X : R[X]) • m) := by
  change (Polynomial.X : R[X]) • PolynomialModule.single R i m -
    PolynomialModule.map R (Algebra.lsmul R R N (Polynomial.X : R[X]))
      (PolynomialModule.single R i m) = _
  rw [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, add_comm 1 i,
    one_smul, PolynomialModule.map_single, Algebra.lsmul_coe]

/-- `hs_phi` is surjective. -/
private theorem hs_phi_surjective : Function.Surjective (hs_phi (R := R) (N := N)) :=
  fun m => ⟨PolynomialModule.single R 0 m, by rw [hs_phi_single, pow_zero, one_smul]⟩

/-- `hs_phi (hs_psi q) = 0` for all `q`. -/
private theorem hs_phi_psi_apply (q : PolynomialModule R N) : hs_phi (hs_psi q) = 0 := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i m =>
      rw [hs_psi_single, map_sub, hs_phi_single, hs_phi_single, pow_succ, mul_smul,
        sub_self]

/-- `hs_phi ∘ₗ hs_psi = 0`. -/
private theorem hs_phi_comp_psi :
    (hs_phi (R := R) (N := N)).comp (hs_psi (R := R) (N := N)) = 0 :=
  LinearMap.ext hs_phi_psi_apply

/-- `hs_psi` is injective. -/
private theorem hs_psi_injective : Function.Injective (hs_psi (R := R) (N := N)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hrec : ∀ n, q.coeff n = (Polynomial.X : R[X]) • q.coeff (n + 1) := fun n => by
    have h : ((Polynomial.X : R[X]) • q).coeff (n + 1) - (Polynomial.X : R[X]) • q.coeff (n + 1)
        = 0 := congrArg (fun p : PolynomialModule R N => p.coeff (n + 1)) hq
    rwa [hs_coeff_X_smul_succ, sub_eq_zero] at h
  have hpow : ∀ (n j : ℕ),
      q.coeff n = ((Polynomial.X : R[X]) ^ j) • q.coeff (n + j) := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_smul, ih, hrec (n + j), Nat.add_assoc]
  obtain ⟨j, hj⟩ := q.coeff.support.exists_nat_subset_range
  refine PolynomialModule.coeff_eq_zero.mp (Finsupp.ext fun n => ?_)
  have hmem : q.coeff (n + j) = 0 := Finsupp.notMem_support_iff.mp fun h => by
    have := Finset.mem_range.mp (hj h)
    omega
  rw [hpow n j, hmem, smul_zero, Finsupp.zero_apply]

/-- Every `p` differs from `single 0 (phi p)` by an element of the range of `psi`. -/
private theorem hs_sub_single_mem_range (p : PolynomialModule R N) :
    p - PolynomialModule.single R 0 (hs_phi (R := R) (N := N) p)
      ∈ LinearMap.range (hs_psi (R := R) (N := N)) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, PolynomialModule.single_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
  | single i m =>
      induction i generalizing m with
      | zero =>
          rw [hs_phi_single, pow_zero, one_smul, sub_self]
          exact Submodule.zero_mem _
      | succ i ih =>
          have ih' := ih ((Polynomial.X : R[X]) • m)
          rw [hs_phi_single] at ih'
          have h := Submodule.add_mem _
            (LinearMap.mem_range_self hs_psi (PolynomialModule.single R i m)) ih'
          rwa [hs_psi_single, sub_add_sub_cancel, ← mul_smul, ← pow_succ, ← hs_phi_single] at h

/-- Exactness of `hs_psi` followed by `hs_phi`. -/
private theorem hs_exact_psi_phi :
    Function.Exact (hs_psi (R := R) (N := N)) (hs_phi (R := R) (N := N)) := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro p hp
    have h := hs_sub_single_mem_range (R := R) (N := N) p
    rwa [LinearMap.mem_ker.mp hp, PolynomialModule.single_zero, sub_zero] at h
  · rintro p ⟨q, rfl⟩
    exact hs_phi_psi_apply q

/-- The characteristic short exact sequence. -/
private theorem hs_char_shortExact :
    (ShortComplex.mk (ModuleCat.ofHom (hs_psi (R := R) (N := N)))
      (ModuleCat.ofHom (hs_phi (R := R) (N := N)))
      (by rw [← ModuleCat.ofHom_comp, hs_phi_comp_psi, ModuleCat.ofHom_zero])).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (hs_exact_psi_phi (R := R) (N := N))
    (hs_psi_injective (R := R) (N := N)) (hs_phi_surjective (R := R) (N := N))

end hs_char

/-- Polynomial extension raises the uniform projective-dimension bound by one. -/
private theorem hs_polynomial_step {R : Type u} [CommRing R] [Small.{v} R] [Small.{v} R[X]]
    (d : ℕ) (h : hs_AllLE.{u, v} (R := R) d) : hs_AllLE.{u, v} (R := R[X]) (d + 1) := by
  intro N
  let : Module R (N : Type v) := Module.compHom _ (algebraMap R R[X])
  have htower : IsScalarTower R R[X] (N : Type v) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hL : HasProjectiveDimensionLE (ModuleCat.of R (N : Type v)) d :=
    h (ModuleCat.of R (N : Type v))
  have hNLT : HasProjectiveDimensionLT (ModuleCat.of R[X]
      (PolynomialModule R (N : Type v))) (d + 1) := hs_baseChange_pd d (N : Type v)
  exact (hs_char_shortExact (R := R) (N := (N : Type v))).hasProjectiveDimensionLT_X₃ (d + 1) hNLT
    (hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 2) (by omega))

attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Transport of the uniform bound along a ring isomorphism. -/
private theorem hs_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [Small.{v} A] [Small.{v} B] (e : A ≃+* B) (d : ℕ)
    (h : hs_AllLE.{u, v} (R := B) d) : hs_AllLE.{u, v} (R := A) d := by
  intro N
  let : Module B (N : Type v) := Module.compHom _ (RingEquiv.toRingHom e.symm)
  have hN' : HasProjectiveDimensionLE (ModuleCat.of B (N : Type v)) d :=
    h (ModuleCat.of B (N : Type v))
  let e' : (ModuleCat.of B (N : Type v)) ≃ₛₗ[RingHomClass.toRingHom e.symm] N :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e.symm e' d

/-- Uniform bound zero over a field. -/
private theorem hs_field (k : Type u) [Field k] [Small.{v} k] :
    hs_AllLE.{u, v} (R := k) 0 := by
  intro N
  exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
    ((IsProjective.iff_projective (N : Type v)).mp .of_free)

/-- Over the polynomial ring in `n` variables over a field `k` small in universe `v`,
every module in that universe has projective dimension at most `n`. -/
public theorem hs_mvPolynomial (k : Type u) [Field k] [Small.{v} k]
    (n : ℕ) : ∀ M : ModuleCat.{v} (MvPolynomial (Fin n) k), HasProjectiveDimensionLE M n := by
  induction n with
  | zero =>
      exact hs_ringEquiv (MvPolynomial.isEmptyRingEquiv k (Fin 0)) 0 (hs_field k)
  | succ n ih =>
      have hsmall : Small.{v} (Polynomial (MvPolynomial (Fin n) k)) :=
        small_map (MvPolynomial.finSuccEquiv k n).symm.toEquiv
      have hpoly := hs_polynomial_step (R := MvPolynomial (Fin n) k) n ih
      exact hs_ringEquiv (MvPolynomial.finSuccEquiv k n).toRingEquiv (n + 1) hpoly

/-- A nontrivial module forces the field to be small. -/
private theorem hs_small_of_nontrivial {k : Type u} [Field k] {n : ℕ} {M : Type v}
    [AddCommGroup M] [Module (MvPolynomial (Fin n) k) M] [Nontrivial M] :
    Small.{v} k := by
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let : Module k M := Module.compHom M (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)
  exact small_of_injective (smul_left_injective k hm₀)

end MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted

@[expose] public section

/-!
# Hilbert syzygy theorem

Hilbert's syzygy theorem: finitely generated modules over
`MvPolynomial (Fin n) k` have projective dimension at most `n`.
-/

namespace MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted

/--
**Hilbert's syzygy theorem.** Let $k$ be a field, let $n$ be a natural number, and let $M$ be a
finitely generated module over the polynomial ring $k[X_1, \dots, X_n]$ in $n$ variables. Then
$M$ has projective dimension at most $n$ in the category of $k[X_1, \dots, X_n]$-modules.

Proves `Wanted` entry `hilbert_syzygy`.

Source: D. Hilbert, Math. Ann. 36 (1890)
473–534 finite free resolution length ≤n; Lang, Algebra; Lean states field case
`k[X₁, …, Xₙ]` with `HasProjectiveDimensionLE n` and n=0 field case.
-/
theorem hilbert_syzygy
    {k : Type*} [Field k]
    {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) k) M]
    [Module.Finite (MvPolynomial (Fin n) k) M] :
    CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of (MvPolynomial (Fin n) k) M) n := by
  rcases subsingleton_or_nontrivial M with hsing | hnontriv
  · have hzero : Limits.IsZero (ModuleCat.of (MvPolynomial (Fin n) k) M) :=
      ModuleCat.isZero_of_subsingleton _
    have hlt0 : HasProjectiveDimensionLT (ModuleCat.of (MvPolynomial (Fin n) k) M) 0 :=
      hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ (n := 0) (m := n + 1) (h := Nat.zero_le _)
  · have hksmall : Small k := hs_small_of_nontrivial (k := k) (n := n) (M := M)
    exact hs_mvPolynomial k n (ModuleCat.of _ M)

end MathlibExt.RingTheory.Polynomial.HilbertSyzygyWanted
