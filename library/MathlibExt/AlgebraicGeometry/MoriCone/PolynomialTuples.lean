/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import MathlibExt.RingTheory.Nullstellensatz.PointAvoidance
import MathlibExt.RingTheory.Valuation.RankOnePole
public import MathlibExt.RingTheory.Valuation.ResidueField
import MathlibExt.RingTheory.Valuation.SimpleRootLifting

/-!
# C. Polynomial tuples and their degenerations

A rational curve in coordinates is a tuple of polynomials in one variable without common zero
(`Primitive u e`, where `e` is the largest degree). For polynomials these words mean in this chapter
that they generate the unit ideal, so that they have no common zero in any extension of the field
either; over an algebraically closed field it is enough that they have none in the field
(`exists_sum_mul_eq_one`). This chapter shows what happens to such tuples in families. Chapter 5
rests on nearly all of it, chapter 6 on what is said about degenerations and equations. Chapter 4
uses the polynomials that find a degree, and chapter 7 the local algebra and single lemmas. The
other chapters that work with polynomials need little more than the notions `Primitive` and
`Solves`.

**An infinite family has a member with a pole over a larger field.** `Degeneration x` for a family
`x` of tuples of scalars of one finite length consists of an algebraically closed field with a
valuation ring of rank one, a ring homomorphism from the functions on the index set to this field
that sends constants into the valuation ring, and a scalar `r` with positive valuation such that the
tuple of images, multiplied by `r`, is integral and has a coordinate equal to `1`. In the residue
field all coordinates which were constant in the family become zero, but not all coordinates. If
infinitely many of the tuples are distinct, over an algebraically closed field, such a degeneration
exists (`Degeneration.exists_of_infinite`): some coordinate takes infinitely many values; under a
suitable homomorphism from the ring of functions to a field it is no constant, hence transcendental,
and there is a valuation of rank one with a pole at any given transcendental element
(`Transcendental.exists_valuationSubring_mulArchimedean`). For `r` one takes the inverse of a
coordinate with the largest pole.

**Polynomials that find a degree.** Let the values of the tuples of a family be given, up to
factors, by polynomials in some parameters (`PolynomialEvaluation`), let no tuple have a common
zero, and let the field be infinite. For each member `a` there is then a polynomial in the
parameters that does not vanish at `a` but vanishes at every member of smaller degree
(`degree_test`, by `exists_polynomial_of_injective`). Chapter 4 explains why, and uses it to tell
curves of different degree apart.

**Conservation of degree.** Let `p` be a tuple of polynomials over a valuation ring of an
algebraically closed field.

* If all coordinates of its reduction vanish at a point, to a common order `m`, while the tuple
  itself has no common zero, one can shift and rescale the variable so that the new reduction has
  largest degree exactly `m` and only common zeros of smaller order (`rescale_base`). What the
  degree loses at the old place, it regains in the new picture.
* `RecordsDegrees V P S` says that the degrees of all reductions of tuples that lie in a given cone
  `P`, after division by their common factor, belong to a set `S` of numbers closed under addition.
  If the tuple itself has no common zero, then the order of a common zero of its reduction belongs
  to `S` too (`conserve_order`), and so does the largest degree of the reduction before the division
  (`conserve_affine`). For this largest degree is the degree after the division plus the orders of
  all common zeros (`reduced_degree`), and the orders are in `S` by induction: in the new picture of
  a zero, its order is the largest degree, and all orders are smaller. What the reduction loses at
  infinity is not counted here; chapter 5 finds it by exchanging `0` and infinity.

**Equations.** `Solves E f y` says that `y` satisfies the equations `E`, whose coefficients are
moved by `f`. A tuple of polynomials is called a solution if all multiples of its values satisfy
`E`. Let a family of tuples of one positive degree without common zero be given over an infinite
field. Under every homomorphism from the ring of functions on the index set to a field its image has
no common zero either (`family_free`), since the polynomials that show it can be chosen of bounded
degree (`family_bezout`); and if its members are solutions, so is its image (`family_solves`). The
reduction of a solution is again a solution after division by the common factor, and a solution
without common zero over an extension of an algebraically closed field gives one of the same degree
over the field (`descend_degree`). So, for the cone `P` given by `E`, `RecordsDegrees` holds if `S`
contains the degrees of all solutions without common zero over this field (`records_of_solves`).

**Local algebra** (`LocalEquations.lean`). Over an algebraically closed field, let a point be a
common zero of an ideal in a polynomial ring with `N` variables, and let fewer than `N` of its
elements generate it modulo its product with the maximal ideal of the point. Then there are
infinitely many common zeros, even outside any hypersurface that does not contain the point
(`MvPolynomial.infinite_zeroLocus_inter_of_ncard_lt`, a theorem of Atlas in
`RingTheory/MvPolynomial/InfiniteZeroLocus.lean`); this rests on Krull's height theorem. In a space
of functions of dimension `d`, a function is zero if it vanishes at certain `d` points, or fewer
(`SubspaceIntersectionCertificates.linear_certificate`, also in Atlas); from this one gets few
generators for an ideal modulo another one, as they are needed above (`exists_generators_modulo`).

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open IsLocalRing

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialTuples

section

/-! ### A polynomial that detects injectivity -/

section

open Module Matrix

variable {k σ α V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/- Let `W b` be subsets of a finite-dimensional vector space. Consider all linear forms with
polynomial coefficients that vanish on `W b` at `x b` for every `b`. If at `x a` their only
common zero is zero, some polynomial is nonzero at `x a` and vanishes at every `x b` for which
`W b` contains a nonzero vector. -/
theorem exists_polynomial_of_injective (x : α → σ → k) (a : α) (W : α → Set V)
    (h : ∀ v : V, (∀ f : V →ₗ[k] MvPolynomial σ k,
      (∀ b, ∀ w ∈ W b, MvPolynomial.aeval (x b) (f w) = 0) →
        MvPolynomial.aeval (x a) (f v) = 0) → v = 0) :
    ∃ P : MvPolynomial σ k, MvPolynomial.eval (x a) P ≠ 0 ∧
      ∀ b, (∃ w ∈ W b, w ≠ 0) → MvPolynomial.eval (x b) P = 0 := by
  classical
  let S : Submodule k (V →ₗ[k] MvPolynomial σ k) :=
    { carrier := {f | ∀ b, ∀ w ∈ W b, MvPolynomial.aeval (x b) (f w) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro f g hf hg b w hw
        rw [LinearMap.add_apply, map_add, hf b w hw, hg b w hw, zero_add]
      smul_mem' := by
        intro c f hf b w hw
        rw [LinearMap.smul_apply, map_smul, hf b w hw, smul_zero] }
  let e : S →ₗ[k] Dual k V :=
    { toFun := fun f ↦ (MvPolynomial.aeval (x a)).toLinearMap.comp f.val
      map_add' := by
        intro f g
        ext v
        exact map_add (MvPolynomial.aeval (x a)) (f.val v) (g.val v)
      map_smul' := by
        intro c f
        ext v
        exact map_smul (MvPolynomial.aeval (x a)) c (f.val v) }
  have he : Function.Surjective e := by
    rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro φ hφ
    obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective φ
    have hv : v = 0 := h v fun f hf ↦
      (Submodule.mem_dualAnnihilator _).mp hφ _ (LinearMap.mem_range_self e ⟨f, hf⟩)
    rw [hv, map_zero]
    exact Submodule.zero_mem _
  let b := finBasis k V
  choose f hf using fun i ↦ he (b.coord i)
  let A : Matrix (Fin (finrank k V)) (Fin (finrank k V)) (MvPolynomial σ k) :=
    Matrix.of fun i j ↦ (f i).val (b j)
  refine ⟨A.det, ?_, ?_⟩
  · have hA : (MvPolynomial.eval (x a)).mapMatrix A = 1 := by
      ext i j
      change e (f i) (b j) = _
      rw [hf, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      simp [eq_comm]
    rw [RingHom.map_det, hA, Matrix.det_one]
    exact one_ne_zero
  · rintro c ⟨w, hw, hw'⟩
    rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j ↦ b.repr w j, fun hz ↦ hw' (b.repr.injective ?_), ?_⟩
    · ext j
      rw [map_zero]
      exact congrFun hz j
    ext i
    have hh := (f i).property c w hw
    have h' := congrArg (fun z ↦ MvPolynomial.aeval (x c) ((f i).val z)) (b.sum_repr w)
    rw [hh, map_sum, map_sum] at h'
    simp only [map_smul, smul_eq_mul] at h'
    change ∑ j, MvPolynomial.eval (x c) ((f i).val (b j)) * b.repr w j = 0
    rw [← h']
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end

/-! ### Interpolation tests on polynomial maps from the projective line -/

section

open Polynomial

variable {k σ α : Type*} [Field k] {m : ℕ}

/- A tuple of polynomials in one variable over a field which generate the unit ideal and have
maximal degree `e`. -/
structure Primitive (u : Fin m → k[X]) (e : ℕ) : Prop where
  /-- The polynomials generate the unit ideal. -/
  unit : ∃ w : Fin m → k[X], ∑ i, w i * u i = 1
  /-- The polynomials have degree at most `e`. -/
  bound : ∀ i, (u i).natDegree ≤ e
  /-- One of the polynomials is nonzero of degree `e`. -/
  top : ∃ i, u i ≠ 0 ∧ (u i).natDegree = e

/- Over an infinite field, a tuple of polynomials of degree less than `e` whose value at every
point is a multiple of that of a primitive tuple of degree `e` is zero. -/
theorem Primitive.minimal [Infinite k] {e : ℕ} {u : Fin m → k[X]} (hu : Primitive u e)
    (v : Fin m → degreeLT k e)
    (h : ∀ i j t, (u i).eval t * (v j).val.eval t = (u j).eval t * (v i).val.eval t) :
    v = 0 := by
  have he : ∀ i j, u i * (v j).val = u j * (v i).val := fun i j ↦
    Polynomial.funext fun t ↦ by simpa only [eval_mul] using h i j t
  obtain ⟨w, hw⟩ := hu.unit
  let p := ∑ j, w j * (v j).val
  have hp : ∀ i, (v i).val = u i * p := by
    intro i
    calc
      (v i).val = (∑ j, w j * u j) * (v i).val := by rw [hw, one_mul]
      _ = u i * p := by
        rw [Finset.sum_mul, show p = _ from rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, he j i, mul_left_comm]
  have hp0 : p = 0 := by
    obtain ⟨i, hi, hei⟩ := hu.top
    by_contra hne
    have hv : (v i).val ≠ 0 := (hp i).symm ▸ mul_ne_zero hi hne
    have hlt := (natDegree_lt_iff_degree_lt hv).mpr (mem_degreeLT.mp (v i).property)
    rw [hp i, natDegree_mul hi hne, hei] at hlt
    omega
  funext i
  apply Subtype.ext
  rw [hp, hp0, mul_zero]
  rfl

/- For every member `a` of the family and every `t` there are polynomials in the parameters whose
values at `x a` are those of `u a` at `t`, and whose values at each `x b` are a multiple, possibly
zero, of those of `u b` at `t`. -/
def PolynomialEvaluation (x : α → σ → k) (u : α → Fin m → k[X]) : Prop :=
  ∀ a t, ∃ f : Fin m → MvPolynomial σ k,
    (∀ i, MvPolynomial.eval (x a) (f i) = (u a i).eval t) ∧
    ∀ b, ∃ c : k, ∀ i, MvPolynomial.eval (x b) (f i) = c * (u b i).eval t

private def ev (e : ℕ) (t : k) (i : Fin m) : (Fin m → degreeLT k e) →ₗ[k] k where
  toFun v := (v i).val.eval t
  map_add' _ _ := eval_add
  map_smul' c _ := eval_smul c _ t

/- Over an infinite field, let a family of tuples satisfy `PolynomialEvaluation`, and let `u a` be
primitive of degree `d`. Some polynomial in the parameters does not vanish at `x a`, and vanishes at
`x b` whenever the values of `u b` are everywhere multiples of those of a primitive tuple of degree
less than `d`. -/
theorem lower_test [Infinite k] (x : α → σ → k) (u : α → Fin m → k[X]) {d : ℕ}
    (h : PolynomialEvaluation x u) (a : α) (ha : Primitive (u a) d) :
    ∃ P : MvPolynomial σ k, MvPolynomial.eval (x a) P ≠ 0 ∧
      ∀ b (v : Fin m → k[X]) (e : ℕ), Primitive v e → e < d →
        (∀ t, ∃ c : k, ∀ i, (u b i).eval t = c * (v i).eval t) → MvPolynomial.eval (x b) P = 0 := by
  have : Module.Finite k (degreeLT k d) := Module.Finite.equiv (degreeLTEquiv k d).symm
  let W := fun b ↦ {v : Fin m → degreeLT k d |
    ∀ t, ∃ c : k, ∀ i, (u b i).eval t = c * (v i).val.eval t}
  have hinj : ∀ v, (∀ f : (Fin m → degreeLT k d) →ₗ[k] MvPolynomial σ k,
      (∀ b, ∀ w ∈ W b, MvPolynomial.aeval (x b) (f w) = 0) →
        MvPolynomial.aeval (x a) (f v) = 0) → v = 0 := by
    intro v hv
    apply ha.minimal
    intro i j t
    obtain ⟨f, hf, hf'⟩ := h a t
    let g := (ev d t j).smulRight (f i) - (ev d t i).smulRight (f j)
    have hg : ∀ b w, MvPolynomial.aeval (x b) (g w) =
        (w j).val.eval t * MvPolynomial.eval (x b) (f i) -
          (w i).val.eval t * MvPolynomial.eval (x b) (f j) := by
      intro b w
      simp only [g, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
        MvPolynomial.aeval_eq_eval, smul_eq_mul]
      rfl
    have he := hv g fun b w hw ↦ by
      obtain ⟨c, hc⟩ := hf' b
      obtain ⟨r, hr⟩ := hw t
      rw [hg, hc, hc, hr, hr]
      ring
    rw [hg, hf, hf] at he
    linear_combination he
  obtain ⟨P, hp, hP⟩ := exists_polynomial_of_injective x a W hinj
  refine ⟨P, hp, fun b v e hv he hprop ↦ hP b ?_⟩
  have hm : ∀ i, v i ∈ degreeLT k d := by
    intro i
    by_cases h0 : v i = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h0).mp ((hv.bound i).trans_lt he))
  refine ⟨fun i ↦ ⟨_, hm i⟩, hprop, fun hz ↦ ?_⟩
  obtain ⟨i, hi, -⟩ := hv.top
  exact hi (congrArg Subtype.val (congrFun hz i))

/- Over an infinite field, let a family of primitive tuples of degrees `e` satisfy
`PolynomialEvaluation`. For each `a`, some polynomial in the parameters does not vanish at `x a` and
vanishes at every `x b` with `e b < e a`. -/
theorem degree_test [Infinite k] (x : α → σ → k) (u : α → Fin m → k[X]) (e : α → ℕ)
    (hu : ∀ a, Primitive (u a) (e a)) (h : PolynomialEvaluation x u) (a : α) :
    ∃ P : MvPolynomial σ k, MvPolynomial.eval (x a) P ≠ 0 ∧
      ∀ b, e b < e a → MvPolynomial.eval (x b) P = 0 := by
  obtain ⟨P, hp, hP⟩ := lower_test x u h a (hu a)
  exact ⟨P, hp, fun b hb ↦ hP b _ _ (hu b) hb fun _ ↦ ⟨1, fun _ ↦ (one_mul _).symm⟩⟩

end

end

section

/-! ### Specializing an infinite family of projective coordinates at infinity -/

section

open Filter

universe u

variable {k α : Type u} [Field k] {ι : Type*}

/- A specialization of a family of affine tuples. The generic values are obtained by a
ring homomorphism from the ring of all functions on the parameter set. After multiplying
by a nonzero scalar of positive order, all the coordinates are integral and one is `1`. -/
structure Degeneration (x : α → ι → k) where
  /-- The field in which the family is sampled. -/
  F : Type u
  /-- Field structure on the target of the sample. -/
  [field : Field F]
  /-- The sampling field is algebraically closed. -/
  [closed : IsAlgClosed F]
  /-- A ring map assigning a value to each function of the family parameter. -/
  sample : (α → k) →+* F
  /-- The valuation ring used for specialization. -/
  V : ValuationSubring F
  /-- The valuation has rank one. -/
  rankOne : MulArchimedean V.ValueGroup
  /-- Sampled constants lie in the valuation ring. -/
  constant : ∀ c : k, sample (fun _ ↦ c) ∈ V
  /-- The common factor normalizing the sampled coordinates. -/
  r : V
  /-- The normalizing factor is nonzero. -/
  nonzero : r ≠ 0
  /-- The normalizing factor has zero residue. -/
  small : residue V r = 0
  /-- The integral coordinates after normalization. -/
  y : ι → V
  /-- Each integral coordinate is the corresponding sample multiplied by `r`. -/
  normalized : ∀ i, (y i).val = sample (fun a ↦ x a i) * r.val
  /-- One normalized coordinate equals `1`. -/
  unit : ∃ i, y i = 1

attribute [instance] Degeneration.field Degeneration.closed

private def supported (k α : Type u) [Field k] : Ideal (α → k) where
  carrier := {f : α → k | ∀ᶠ a in cofinite, f a = 0}
  zero_mem' := by
    change ∀ᶠ a in cofinite, (0 : α → k) a = 0
    exact Eventually.of_forall fun _ ↦ rfl
  add_mem' := by
    intro f g hf hg
    change ∀ᶠ a in cofinite, f a = 0 at hf
    change ∀ᶠ a in cofinite, g a = 0 at hg
    change ∀ᶠ a in cofinite, f a + g a = 0
    filter_upwards [hf, hg] with a ha hb
    rw [ha, hb, zero_add]
  smul_mem' := by
    intro f g hg
    change ∀ᶠ a in cofinite, g a = 0 at hg
    change ∀ᶠ a in cofinite, f a * g a = 0
    filter_upwards [hg] with a h
    rw [h, mul_zero]

/- For an infinite index set, the ring of functions to `k` admits a map to an algebraically closed
field that sends every function with finitely many zeroes to a nonzero element. -/
theorem exists_ringHom_ne_zero [Infinite α] :
    ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (s : (α → k) →+* F),
      ∀ f : α → k, (∀ᶠ a in cofinite, f a ≠ 0) → s f ≠ 0 := by
  have hp : supported k α ≠ ⊤ := by
    intro he
    have h : ∀ᶠ a in (cofinite : Filter α), (1 : α → k) a = 0 :=
      show (1 : α → k) ∈ supported k α by rw [he]; trivial
    obtain ⟨a, ha⟩ := h.exists
    exact one_ne_zero ha
  obtain ⟨I, hI, hs⟩ := (supported k α).exists_le_maximal hp
  let _ := Ideal.Quotient.field I
  let E := (α → k) ⧸ I
  let F := AlgebraicClosure E
  let s := (algebraMap E F).comp (Ideal.Quotient.mk I)
  refine ⟨F, inferInstance, inferInstance, s, fun f hf ↦ ?_⟩
  have he : s (f * f⁻¹) = s 1 := by
    apply congrArg (algebraMap E F)
    apply Ideal.Quotient.eq.mpr
    apply hs
    exact hf.mono fun a ha ↦ sub_eq_zero.mpr (mul_inv_cancel₀ ha)
  rw [map_mul, map_one] at he
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

namespace Degeneration

variable {x : α → ι → k}

/- A coordinate constant throughout the family vanishes in the
reduction of the normalized tuple. -/
theorem constant_vanishes (D : Degeneration x) (i : ι) {c : k} (h : ∀ a, x a i = c) :
    residue D.V (D.y i) = 0 := by
  let b : D.V := ⟨_, D.constant c⟩
  have e : D.y i = b * D.r := Subtype.ext ((D.normalized i).trans (by simp only [h]; rfl))
  rw [e, map_mul, D.small, mul_zero]

/- At least one normalized coordinate has nonzero residue. -/
theorem nontrivial_reduction (D : Degeneration x) : ∃ i, residue D.V (D.y i) ≠ 0 := by
  obtain ⟨i, hi⟩ := D.unit
  exact ⟨i, by rw [hi, map_one]; exact one_ne_zero⟩

private theorem has_pole {F : Type u} [Field F] [IsAlgClosed k] (f : k →+* F) (a : F)
    (ha : ∀ c : k, a ≠ f c) :
    ∃ V : ValuationSubring F, (∀ c, f c ∈ V) ∧ a ∉ V ∧ MulArchimedean V.ValueGroup := by
  let _ := f.toAlgebra
  apply Transcendental.exists_valuationSubring_mulArchimedean (k := k)
  intro h
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral
    (algebraMap k (integralClosure k F)) (fun z ↦ integralClosure.isIntegral z)).2
      ⟨a, h.isIntegral⟩
  exact ha c (congrArg Subtype.val hc.symm)

private theorem normalize [Finite ι] {F : Type u} [Field F] (V : ValuationSubring F)
    (z : ι → F) (i : ι) (hi : z i ∉ V) :
    ∃ (r : V) (y : ι → V), r ≠ 0 ∧ residue V r = 0 ∧
      (∀ j, (y j).val = z j * r.val) ∧ ∃ j, y j = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ V.valuation (z j))
    ⟨i, Finset.mem_univ _⟩
  have hj : 1 < V.valuation (z j) := (lt_of_not_ge (mt (V.valuation_le_one_iff _).mp hi)).trans_le
    (hmax i (Finset.mem_univ _))
  have hn := mt (V.valuation_le_one_iff (z j)).mpr hj.not_ge
  have hn0 : z j ≠ 0 := fun he ↦ hn (he.symm ▸ V.zero_mem)
  obtain ⟨hr, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
    (V.inv_mem_nonunits_iff.mpr (Or.inr hn))
  let r : V := ⟨(z j)⁻¹, hr⟩
  have hz (l : ι) : z l * r.val ∈ V := by
    rw [← V.valuation_le_one_iff]
    change V.valuation (z l * (z j)⁻¹) ≤ 1
    rw [← div_eq_mul_inv, Valuation.map_div, div_le_one₀ (zero_lt_one.trans hj)]
    exact hmax l (Finset.mem_univ _)
  exact ⟨r, fun l ↦ ⟨_, hz l⟩, fun h ↦ inv_ne_zero hn0 (congrArg Subtype.val h),
    (residue_eq_zero_iff r).mpr hm, fun _ ↦ rfl, j, Subtype.ext (mul_inv_cancel₀ hn0)⟩

/- An infinite family of distinct finite coordinate tuples over an algebraically closed
field admits a specialization at which all its constant coordinates vanish. -/
theorem exists_of_infinite [IsAlgClosed k] [Finite ι] (hx : (Set.range x).Infinite) :
    Nonempty (Degeneration x) := by
  have hex : ∃ i : ι, (Set.range fun a ↦ x a i).Infinite := by
    by_contra! h
    apply hx
    exact (Set.Finite.pi' (t := fun i ↦ Set.range fun a ↦ x a i) h).subset
      (by rintro _ ⟨a, rfl⟩ i; exact ⟨a, rfl⟩)
  obtain ⟨i, hi⟩ := hex
  let S := Set.range fun a ↦ x a i
  have : Infinite S := hi.to_subtype
  choose g hg using fun a : S ↦ a.property
  obtain ⟨F, hF, hcl, s, hs⟩ := exists_ringHom_ne_zero (α := S) (k := k)
  let φ : (α → k) →+* F := s.comp
    { toFun := fun p a ↦ p (g a)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : k →+* F := φ.comp
    { toFun := fun c _ ↦ c
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let z := fun j ↦ φ (fun a ↦ x a j)
  have ha : ∀ c : k, z i ≠ f c := by
    intro c
    change s (fun a ↦ x (g a) i) ≠ s (fun _ ↦ c)
    rw [← sub_ne_zero, ← map_sub]
    apply hs
    by_cases hc : c ∈ S
    · filter_upwards [eventually_cofinite_ne (⟨c, hc⟩ : S)] with a h
      exact sub_ne_zero.mpr (fun e ↦ h (Subtype.ext ((hg a).symm.trans e)))
    · exact Eventually.of_forall fun a ↦ sub_ne_zero.mpr fun e ↦ hc ⟨g a, e⟩
  obtain ⟨V, hv, hn, hV⟩ := has_pole f _ ha
  obtain ⟨r, y, hr, hm, hy, he⟩ := normalize V z i hn
  exact ⟨⟨F, φ, V, hV, hv, r, hr, hm, y, hy, he⟩⟩

end Degeneration

end

/-! ### Rescaling a parametrization at a common zero -/

section

open Polynomial

variable {F : Type*} [Field F] [IsAlgClosed F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation F Γ₀)

variable {ι : Type*} [Finite ι] {m : ℕ}

private theorem radius (p : ι → F[X]) (hm : 0 < m)
    (hl : ∀ i j, j < m → v ((p i).coeff j) < 1)
    (he : ∃ i, (p i).coeff 0 ≠ 0) :
    ∃ r : F, r ≠ 0 ∧ v r < 1 ∧ (∀ i j, j < m → v ((p i).coeff j) ≤ v r ^ (m - j)) ∧
      ∃ i j, j < m ∧ v ((p i).coeff j) = v r ^ (m - j) := by
  classical
  obtain ⟨i, hi⟩ := he
  let _ := Fintype.ofFinite ι
  choose z hz using fun a : ι × Fin m ↦ IsAlgClosed.exists_pow_nat_eq
    ((p a.1).coeff a.2) (Nat.sub_pos_of_lt a.2.isLt)
  obtain ⟨a, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun a ↦ v (z a))
    ⟨(i, ⟨0, hm⟩), Finset.mem_univ _⟩
  have ha : v (z a) < 1 := by
    by_contra! h
    have := hl a.1 a.2 a.2.isLt
    rw [← hz a, Valuation.map_pow] at this
    exact this.not_ge (one_le_pow₀ h)
  have h0 : z a ≠ 0 := by
    intro h
    let b : ι × Fin m := (i, ⟨0, hm⟩)
    have hle := hmax b (Finset.mem_univ _)
    rw [h, map_zero] at hle
    have hb : z b = 0 := (map_eq_zero v).mp (le_antisymm hle (zero_le))
    apply hi
    exact (hz b).symm.trans (by rw [hb, zero_pow (Nat.sub_pos_of_lt b.2.isLt).ne'])
  refine ⟨z a, h0, ha, fun l j hj ↦ ?_, a.1, a.2, a.2.isLt, ?_⟩
  · let b : ι × Fin m := (l, ⟨j, hj⟩)
    have e : z b ^ (m - j) = (p l).coeff j := hz b
    rw [← e, Valuation.map_pow]
    exact pow_le_pow_left₀ (zero_le) (hmax b (Finset.mem_univ _)) _
  · rw [← hz a, Valuation.map_pow]

/- Substitute `rX` and divide by `c`. -/
def zoom (r c : F) (p : F[X]) : F[X] := p.comp (C r * X) * C c⁻¹

omit [IsAlgClosed F] in
/- The coefficient of degree `j` of `zoom r c p` is the original coefficient times `r ^ j`, divided
by `c`. -/
theorem coeff_zoom (p : F[X]) (r c : F) (j : ℕ) :
    (zoom r c p).coeff j = p.coeff j * r ^ j / c := by
  rw [zoom, coeff_mul_C, comp_C_mul_X_coeff, div_eq_mul_inv]

omit [IsAlgClosed F] in
/- The value of `zoom r c p` at `x` is `p (r * x) / c`. -/
theorem eval_zoom (p : F[X]) (r c x : F) : (zoom r c p).eval x = p.eval (r * x) / c := by
  rw [zoom, eval_mul, eval_C, eval_comp, eval_mul, eval_X, eval_C, div_eq_mul_inv]

/-- For an integral tuple over an algebraically closed field with a nonzero constant term whose
reduction has a common zero of order at least `m > 0` at zero, a rescaling makes at least one lower
coefficient a unit, preserves the coefficient of degree `m`, and sends all higher coefficients into
the maximal ideal. -/
private theorem exists_zoom (p : ι → F[X]) (hm : 0 < m)
    (hi : ∀ i j, v ((p i).coeff j) ≤ 1) (hl : ∀ i j, j < m → v ((p i).coeff j) < 1)
    (he : ∃ i, (p i).coeff 0 ≠ 0) :
    ∃ r : F, r ≠ 0 ∧ v r < 1 ∧ (∀ i j, v ((zoom r (r ^ m) (p i)).coeff j) ≤ 1) ∧
      (∀ i, (zoom r (r ^ m) (p i)).coeff m = (p i).coeff m) ∧
      (∀ i j, m < j → v ((zoom r (r ^ m) (p i)).coeff j) < 1) ∧
      ∃ i j, j < m ∧ v ((zoom r (r ^ m) (p i)).coeff j) = 1 := by
  obtain ⟨r, hr, hr', hle, l, t, ht, ht'⟩ := radius v p hm hl he
  have h0 : 0 < v r := lt_of_le_of_ne (zero_le) (Ne.symm (fun h ↦ hr ((map_eq_zero v).mp h)))
  have val (i : ι) (j : ℕ) : v ((zoom r (r ^ m) (p i)).coeff j) =
      v ((p i).coeff j) * v r ^ j / v r ^ m := by
    rw [coeff_zoom, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  have hu (i : ι) (j : ℕ) (hj : m < j) : v ((zoom r (r ^ m) (p i)).coeff j) < 1 := by
    rw [val, div_lt_one₀ (pow_pos h0 _)]
    have h1 := pow_lt_one₀ h0.le hr' (Nat.sub_pos_of_lt hj).ne'
    calc
      _ ≤ v r ^ j := mul_le_of_le_one_left (zero_le) (hi i j)
      _ = v r ^ (j - m) * v r ^ m := by rw [← pow_add, Nat.sub_add_cancel hj.le]
      _ < v r ^ m := mul_lt_of_lt_one_left (pow_pos h0 _) h1
  have hm' (i : ι) : (zoom r (r ^ m) (p i)).coeff m = (p i).coeff m := by
    rw [coeff_zoom, mul_div_cancel_right₀ _ (pow_ne_zero _ hr)]
  refine ⟨r, hr, hr', fun i j ↦ ?_, hm', hu, l, t, ht, ?_⟩
  · rcases lt_trichotomy j m with hj | rfl | hj
    · rw [val, div_le_one₀ (pow_pos h0 _)]
      exact (mul_le_mul_of_nonneg_right (hle i j hj) (zero_le)).trans_eq (by
        rw [← pow_add, Nat.sub_add_cancel hj.le])
    · rw [hm']; exact hi _ _
    · exact (hu _ _ hj).le
  · rw [val, ht', ← pow_add, Nat.sub_add_cancel ht.le, div_self (pow_pos h0 _).ne']

end

/-! ### Multiplicities of the base points after rescaling -/

section

open Polynomial

variable {F : Type*} [Field F] (V : ValuationSubring F)

/- Coefficientwise reduction modulo the maximal ideal. -/
abbrev reduce (p : V[X]) : (ResidueField V)[X] := p.map (residue V)

/- Generic polynomial over the fraction field. -/
abbrev generic (p : V[X]) : F[X] := p.map V.subtype

/- A coefficient vanishes after reduction exactly when its generic
value has valuation less than one. -/
theorem coeff_reduction (p : V[X]) (j : ℕ) :
    (reduce V p).coeff j = 0 ↔ V.valuation ((generic V p).coeff j) < 1 := by
  rw [reduce, generic, coeff_map, coeff_map, residue_eq_zero_iff, V.valuation_lt_one_iff]
  rfl

/- Each coefficient of a polynomial over a valuation ring has generic
value of valuation at most one. -/
theorem valuation_coeff_generic_le_one (p : V[X]) (j : ℕ) :
    V.valuation ((generic V p).coeff j) ≤ 1 := by
  rw [generic, coeff_map, V.valuation_le_one_iff]
  exact (p.coeff j).property

/- A polynomial whose coefficients all have valuation at most one lifts to a
polynomial over the valuation ring. -/
theorem exists_generic_eq (p : F[X]) (h : ∀ j, V.valuation (p.coeff j) ≤ 1) :
    ∃ q : V[X], generic V q = p := by
  have hp : p ∈ Polynomial.lifts V.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro j
    exact ⟨⟨_, (V.valuation_le_one_iff _).mp (h j)⟩, rfl⟩
  exact hp

variable [IsAlgClosed F] {ι : Type*} {m : ℕ}

/-- Over an algebraically closed field, any root of the reduction of a primitive polynomial lifts to
an actual root. -/
private theorem lift_residue_root (p : V[X]) (t : ResidueField V) (h : (reduce V p).eval t = 0)
    (hn : reduce V p ≠ 0) : ∃ a : V, residue V a = t ∧ (generic V p).eval a.val = 0 := by
  classical
  have he := ValuationSubringSimpleRootAux.rootMultiplicity_map_residue_eq_card_filter_roots V p hn
    (IsAlgClosed.splits _) t
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (he ▸ (rootMultiplicity_pos hn).mpr h)
  obtain ⟨hr, hv, hat⟩ := Multiset.mem_filter.mp ha
  exact ⟨⟨a, hv⟩, hat, (mem_roots'.mp hr).2⟩

/- The tuple over the fraction field has no common finite zero. -/
def FreeTuple (p : ι → V[X]) : Prop := ∀ a : F, ∃ i, (generic V (p i)).eval a ≠ 0

/- The least order of vanishing at `t` among the coordinates of the reduction is `m`. For `m > 0`
this makes `t` a base point of multiplicity `m`. -/
def BaseOrder (p : ι → V[X]) (t : ResidueField V) (m : ℕ) : Prop :=
  (∀ i j, j < m → (taylor t (reduce V (p i))).coeff j = 0) ∧
    ∃ i, (taylor t (reduce V (p i))).coeff m ≠ 0

omit [IsAlgClosed F] in
private theorem lower_order (q : ι → V[X]) (hm : 0 < m)
    (hdeg : ∀ i, (reduce V (q i)).natDegree ≤ m)
    (htop : ∃ i, (reduce V (q i)).coeff m ≠ 0 ∧ (reduce V (q i)).eval 0 = 0)
    (hl : ∃ i j, j < m ∧ (reduce V (q i)).coeff j ≠ 0)
    (u : ResidueField V) (l : ℕ) (h : BaseOrder V q u l) : l < m := by
  by_contra! he
  obtain ⟨i, hi, h0⟩ := htop
  have hh := h.1 i
  let p := taylor u (reduce V (q i))
  have hd : p.natDegree ≤ m := by rw [show p = _ from rfl, natDegree_taylor]; exact hdeg i
  have hmono : p = C (p.coeff m) * X ^ m := by
    ext j
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy j m with hj | rfl | hj
    · exact (hh j (hj.trans_le he)).trans (ite_eq_right hj.ne).symm
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)).trans (ite_eq_right hj.ne').symm
  have hn : p.coeff m ≠ 0 := by
    have hd' := le_antisymm (hdeg i) (le_natDegree_of_ne_zero hi)
    unfold p
    rw [← hd', coeff_taylor_natDegree, ← coeff_natDegree, hd']
    exact hi
  have heval : p.eval (-u) = 0 := by rw [show p = _ from rfl, taylor_eval, neg_add_cancel, h0]
  rw [hmono, eval_mul, eval_C, eval_pow, eval_X] at heval
  have hu : u = 0 :=
    neg_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heval).resolve_left hn))
  subst u
  obtain ⟨j, d, hd, hne⟩ := hl
  have hzero := h.1 j d (hd.trans_le he)
  rw [taylor_zero] at hzero
  exact hne hzero

variable [Finite ι]

/-- Over an algebraically closed field, at a common residue zero of a tuple without common zero,
change the coordinate on the source so that the new reduction has degree exactly the old base order,
with all its finite base orders strictly smaller. -/
private theorem rescale_base (p : ι → V[X]) (hf : FreeTuple V p) (t : ResidueField V)
    (hm : 0 < m) (h : BaseOrder V p t m) :
    ∃ (a r : F) (q : ι → V[X]), r ≠ 0 ∧
      (∀ i, generic V (q i) = zoom r (r ^ m) (taylor a (generic V (p i)))) ∧ FreeTuple V q ∧
      (∀ i, (reduce V (q i)).natDegree ≤ m) ∧ (∃ i, (reduce V (q i)).coeff m ≠ 0) ∧
      ∀ u l, BaseOrder V q u l → l < m := by
  obtain ⟨i, hi⟩ := h.2
  have hp : reduce V (p i) ≠ 0 := by
    intro he
    rw [he, _root_.map_zero, coeff_zero] at hi
    contradiction
  have h0 := h.1 i 0 hm
  rw [taylor_coeff_zero] at h0
  obtain ⟨a, ha, hz⟩ := lift_residue_root V _ t h0 hp
  let w (j : ι) := taylor a (p j)
  have hw (j : ι) : reduce V (w j) = taylor t (reduce V (p j)) := by
    unfold reduce w
    rw [map_taylor, ha]
  have low (j : ι) (d : ℕ) (hd : d < m) : V.valuation ((generic V (w j)).coeff d) < 1 := by
    rw [← coeff_reduction, hw]
    exact h.1 _ _ hd
  have hgen (j : ι) : generic V (w j) = taylor a.val (generic V (p j)) := map_taylor _ _ _
  have he : ∃ j, (generic V (w j)).coeff 0 ≠ 0 := by
    obtain ⟨j, hj⟩ := hf a.val
    exact ⟨j, by rw [hgen, taylor_coeff_zero]; exact hj⟩
  obtain ⟨r, hr, -, hb, hkeep, hu, l, d, hd, hun⟩ :=
    exists_zoom V.valuation (fun j ↦ generic V (w j)) hm
    (fun j ↦ valuation_coeff_generic_le_one _ _) low he
  choose q hq using fun j ↦ exists_generic_eq V _ (hb j)
  have hdeg (j) : (reduce V (q j)).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_reduction, hq]
    exact hu j n hn
  have hi' : (reduce V (q i)).coeff m ≠ 0 := by
    rw [Ne, coeff_reduction, hq, hkeep, ← coeff_reduction, hw]
    exact hi
  have h0' : (reduce V (q i)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reduction, hq, hgen, coeff_zoom, taylor_coeff_zero,
      hz, zero_mul, zero_div, _root_.map_zero]
    exact zero_lt_one
  refine ⟨a.val, r, q, hr, fun j ↦ by rw [hq, hgen], ?_, hdeg, ⟨i, hi'⟩,
    lower_order V q hm hdeg ⟨i, hi', h0'⟩ ⟨l, d, hd, ?_⟩⟩
  · intro x
    obtain ⟨j, hj⟩ := hf (r * x + a.val)
    exact ⟨j, by rw [hq, hgen, eval_zoom, taylor_eval]; exact div_ne_zero hj (pow_ne_zero _ hr)⟩
  · rw [Ne, coeff_reduction, hq, hun]
    exact lt_irrefl _

end

/-! ### Degree of a specialization and its finite base points -/

section

open Polynomial

variable {k F : Type*} [Field k] [Field F] {n d : ℕ}

/- A tuple with a nonzero coefficient in its largest allowed degree is a common
polynomial factor times a primitive tuple. -/
theorem primitive_part (p : Fin n → k[X]) (hd : ∀ i, (p i).natDegree ≤ d)
    (ht : ∃ i, (p i).coeff d ≠ 0) :
    ∃ (g : k[X]) (q : Fin n → k[X]) (e : ℕ), g ≠ 0 ∧ (∀ i, p i = g * q i) ∧
      Primitive q e ∧ d = g.natDegree + e := by
  obtain ⟨j, hj⟩ := ht
  have hj0 : p j ≠ 0 := fun h ↦ hj (by rw [h, coeff_zero])
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range p))
  have hdiv (i : Fin n) : g ∣ p i := by
    have h : p i ∈ Ideal.span (Set.range p) := Ideal.subset_span (Set.mem_range_self _)
    rw [hg, Ideal.mem_span_singleton] at h
    exact h
  choose q hq using hdiv
  have hne : g ≠ 0 ∧ q j ≠ 0 := mul_ne_zero_iff.mp ((hq j).symm.trans_ne hj0)
  have he : d = g.natDegree + (q j).natDegree := by
    rw [← natDegree_mul hne.1 hne.2, ← hq]
    exact le_antisymm (le_natDegree_of_ne_zero hj) (hd _)
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show g ∈ Ideal.span (Set.range p) by rw [hg]; exact Ideal.mem_span_singleton.mpr (dvd_refl _))
  refine ⟨g, q, _, hne.1, hq, ⟨⟨w, ?_⟩, fun i ↦ ?_, ⟨j, hne.2, rfl⟩⟩, he⟩
  · apply mul_left_cancel₀ hne.1
    rw [Finset.mul_sum, mul_one]
    refine Eq.trans ?_ hw
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← hq]
  · by_cases h : q i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    have hle := hd i
    rw [hq, natDegree_mul hne.1 h, he] at hle
    exact Nat.le_of_add_le_add_left hle

/- At each finite parameter value, some coordinate of a primitive tuple is nonzero. -/
theorem primitive_eval {q : Fin n → k[X]} (h : Primitive q d) (t : k) :
    ∃ i, (q i).eval t ≠ 0 := by
  obtain ⟨w, hw⟩ := h.unit
  by_contra! hz
  have he := congrArg (eval t) hw
  simp [eval_finsetSum, hz] at he

variable (V : ValuationSubring F)

private theorem order_common_factor {p : Fin n → V[X]} {g : (ResidueField V)[X]}
    {q : Fin n → (ResidueField V)[X]} (hg : g ≠ 0) (hp : ∀ i, reduce V (p i) = g * q i)
    (hq : Primitive q d) (t : ResidueField V) : BaseOrder V p t (g.rootMultiplicity t) := by
  have hm : g.rootMultiplicity t = (taylor t g).natTrailingDegree :=
    rootMultiplicity_eq_natTrailingDegree
  rw [hm]
  constructor
  · intro i j hj
    rw [hp, taylor_mul]
    by_cases he : q i = 0
    · rw [he, _root_.map_zero, mul_zero, coeff_zero]
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rw [natTrailingDegree_mul ((taylor_eq_zero _ _).not.mpr hg) ((taylor_eq_zero _ _).not.mpr he)]
    exact hj.trans_le (Nat.le_add_right ..)
  · obtain ⟨i, hi⟩ := primitive_eval hq t
    refine ⟨i, ?_⟩
    have h0 : (taylor t (q i)).coeff 0 ≠ 0 := by rwa [taylor_coeff_zero]
    have hq' : taylor t (q i) ≠ 0 := fun e ↦ h0 (by rw [e, coeff_zero])
    have ht := natTrailingDegree_eq_zero.mpr (Or.inr h0)
    rw [hp, taylor_mul, ← Nat.add_zero (taylor t g).natTrailingDegree, ← ht,
      ← natTrailingDegree_mul ((taylor_eq_zero _ _).not.mpr hg) hq']
    exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero ((taylor_eq_zero _ _).not.mpr hg) hq')

variable [IsAlgClosed F]

/-- Over an algebraically closed field, the degree of a nonzero reduced tuple is the degree of its
primitive part plus the sum of its common orders of vanishing. -/
private theorem reduced_degree (p : Fin n → V[X]) (hd : ∀ i, (reduce V (p i)).natDegree ≤ d)
    (ht : ∃ i, (reduce V (p i)).coeff d ≠ 0) :
    ∃ (g : (ResidueField V)[X]) (q : Fin n → (ResidueField V)[X]) (e : ℕ)
      (s : Finset (ResidueField V)) (m : ResidueField V → ℕ),
      g ≠ 0 ∧ (∀ i, reduce V (p i) = g * q i) ∧ Primitive q e ∧
        d = (∑ t ∈ s, m t) + e ∧ ∀ t ∈ s, 0 < m t ∧ BaseOrder V p t (m t) := by
  classical
  have : IsAlgClosed (ResidueField V) := V.isAlgClosed_residueField
  obtain ⟨g, q, e, hg, hp, hq, he⟩ := primitive_part _ hd ht
  refine ⟨g, q, e, g.roots.toFinset, fun t ↦ g.roots.count t, hg, hp, hq, ?_, fun t h ↦ ?_⟩
  · rw [Multiset.toFinset_sum_count_eq, ← (IsAlgClosed.splits g).natDegree_eq_card_roots, he]
  · refine ⟨Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h), ?_⟩
    change BaseOrder V p t (g.roots.count t)
    rw [count_roots]
    exact order_common_factor V hg hp hq t

variable (P : (Fin n → F) → Prop) (S : AddSubmonoid ℕ)

/- Every multiple of every value of the generic tuple belongs to the cone `P`. -/
def OnCone (p : Fin n → V[X]) : Prop :=
  ∀ x c : F, P (fun i ↦ c * (generic V (p i)).eval x)

/- For every tuple on the cone `P` (`OnCone`) with nonzero reduction, the degree of the primitive
part of the reduction belongs to `S`. -/
def RecordsDegrees : Prop :=
  ∀ (p : Fin n → V[X]), OnCone V P p →
    ∀ (g : (ResidueField V)[X]) (q : Fin n → (ResidueField V)[X]) (e : ℕ), g ≠ 0 →
      (∀ i, reduce V (p i) = g * q i) → Primitive q e → e ∈ S

/- Over an algebraically closed valued field, assume `RecordsDegrees V P S`. If a tuple on the cone
`P` has no common zero, then the multiplicity of every finite base point of its reduction belongs to
`S`. -/
theorem conserve_order (hs : RecordsDegrees V P S) (m : ℕ) (p : Fin n → V[X])
    (hf : FreeTuple V p) (hp : OnCone V P p) (t : ResidueField V) (ht : BaseOrder V p t m) :
    m ∈ S := by
  induction m using Nat.strong_induction_on generalizing p t with
  | ind m ih =>
    by_cases hm : m = 0
    · rw [hm]; exact S.zero_mem
    obtain ⟨a, r, q, -, hq, hfree, hd, htop, hl⟩ := rescale_base V p hf t (Nat.pos_of_ne_zero hm) ht
    have hc : OnCone V P q := by
      intro x c
      convert hp (r * x + a) (c / r ^ m) using 1
      funext i
      rw [hq, eval_zoom, taylor_eval, mul_div_assoc', div_mul_eq_mul_div]
    obtain ⟨g, u, e, s, b, hg, hu, hu', he, hb⟩ := reduced_degree V q hd htop
    rw [he]
    refine S.add_mem (S.sum_mem fun z hz ↦ ?_) (hs q hc g u e hg hu hu')
    exact ih (b z) (hl _ _ (hb z hz).2) q hfree hc z (hb z hz).2

/- Over an algebraically closed valued field, assume `RecordsDegrees V P S`. If a tuple on the cone
`P` has no common zero and its reduction is not zero, then the largest degree of the reduction
belongs to `S`. This accounts for the primitive part and the finite base points, not for the degree
lost at infinity. -/
theorem conserve_affine (hs : RecordsDegrees V P S) (p : Fin n → V[X]) (hf : FreeTuple V p)
    (hp : OnCone V P p) (hd : ∀ i, (reduce V (p i)).natDegree ≤ d)
    (ht : ∃ i, (reduce V (p i)).coeff d ≠ 0) : d ∈ S := by
  obtain ⟨g, q, e, s, m, hg, hq, hprim, he, hm⟩ := reduced_degree V p hd ht
  rw [he]
  exact S.add_mem (S.sum_mem fun t h ↦ conserve_order V P S hs (m t) p hf hp t (hm t h).2)
    (hs p hp g q e hg hq hprim)

end

/-! ### Polynomial families over the ring of functions on an index set -/

section

open Polynomial

variable {k F α : Type*} [Field k] [Field F] {n d : ℕ}

/-- For positive degree the coefficients of a Bézout identity may be taken of degree
at most twice the degree of the parametrization. -/
private theorem bounded_bezout {p : Fin n → k[X]} (h : Primitive p d) (hd : 0 < d) :
    ∃ w : Fin n → k[X], (∀ i, (w i).natDegree ≤ d + d) ∧ ∑ i, w i * p i = 1 := by
  obtain ⟨j, hj, he⟩ := h.top
  obtain ⟨u, hu⟩ := h.unit
  let v (i) := u i % p j
  let b := ∑ i, (u i / p j) * p i
  have hv (i) : (v i).natDegree ≤ d :=
    (natDegree_mod_lt (u i) (show (p j).natDegree ≠ 0 by omega)).le.trans_eq he
  have hb : (∑ i, v i * p i) + b * p j = 1 := by
    unfold b
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ hu
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_right_comm, mul_comm (u i / p j), ← add_mul]
    exact congrArg (· * p i) (EuclideanDomain.mod_add_div (u i) (p j))
  have hble : b.natDegree ≤ d + d := by
    by_cases hz : b = 0
    · simp [hz]
    have hh : b * p j = 1 - ∑ i, v i * p i := eq_sub_of_add_eq' hb
    have hsum : (∑ i, v i * p i).natDegree ≤ d + d := natDegree_sum_le_of_forall_le _ _
      fun i _ ↦ natDegree_mul_le.trans (Nat.add_le_add (hv i) (h.bound i))
    have hle := (natDegree_sub_le (1 : k[X]) _).trans (max_le (by simp) hsum)
    rw [← hh, natDegree_mul hz hj] at hle
    omega
  refine ⟨fun i ↦ v i + if i = j then b else 0, fun i ↦ ?_, ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le ((hv _).trans (Nat.le_add_right ..)) (by
      split <;> simp [hble]))
  · simpa only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hb

variable {K : α → Type*} [∀ a, Field (K a)]

open Classical in
/- Bundle the coefficients through degree `d` into a polynomial over a product of fields. -/
def familyPoly (d : ℕ) (p : ∀ a, (K a)[X]) : (∀ a, K a)[X] :=
  ofFn (d + 1) (fun i a ↦ (p a).coeff i)

/- For a family of degree at most `d`, coefficient extraction on `familyPoly d` is pointwise. -/
theorem familyPoly_coeff (p : ∀ a, (K a)[X]) (hp : ∀ a, (p a).natDegree ≤ d) (j : ℕ) :
    (familyPoly d p).coeff j = fun a ↦ (p a).coeff j := by
  classical
  by_cases h : j < d + 1
  · rw [familyPoly, ofFn_coeff_eq_val_of_lt _ h]
  · rw [familyPoly, ofFn_coeff_eq_zero_of_ge _ (not_lt.mp h)]
    funext a
    exact (coeff_eq_zero_of_natDegree_lt ((hp a).trans_lt (by omega))).symm

/- Evaluating the coefficient functions of `familyPoly d` at `a` recovers `p a` when
every member has degree at most `d`. -/
theorem familyPoly_at (p : ∀ a, (K a)[X]) (hp : ∀ a, (p a).natDegree ≤ d) (a : α) :
    (familyPoly d p).map (Pi.evalRingHom K a) = p a := by
  ext j
  rw [coeff_map, familyPoly_coeff _ hp]
  rfl

/- A family of fixed positive degree primitive at every parameter has a Bézout identity
in the polynomial ring over the product of the coefficient fields. -/
theorem family_bezout (p : ∀ a, Fin n → (K a)[X]) (hp : ∀ a, Primitive (p a) d)
    (hd : 0 < d) : ∃ W : Fin n → (∀ a, K a)[X],
      ∑ i, W i * familyPoly d (fun a ↦ p a i) = 1 := by
  choose w hw hw' using fun a ↦ bounded_bezout (hp a) hd
  let U (i) := familyPoly d (fun a ↦ p a i)
  let W (i) := familyPoly (d + d) (fun a ↦ w a i)
  refine ⟨W, ?_⟩
  ext j a
  let f := Pi.evalRingHom K a
  have H : (∑ i, W i * U i).map f = (1 : (∀ a, K a)[X]).map f := by
    rw [Polynomial.map_sum, Polynomial.map_one]
    refine Eq.trans ?_ (hw' a)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_mul, show (W i).map f = w a i from
      familyPoly_at _ (fun b ↦ hw b i) a, show (U i).map f = p a i from
        familyPoly_at _ (fun b ↦ (hp b).bound i) a]
  have e := congrArg (fun q : (K a)[X] ↦ q.coeff j) H
  rw [coeff_map, coeff_map] at e
  exact e

/- A family of fixed positive degree which is primitive at every parameter stays without a
common zero under any homomorphism from the function ring to a field. -/
theorem family_free (s : (α → k) →+* F) (p : α → Fin n → k[X]) (hp : ∀ a, Primitive (p a) d)
    (hd : 0 < d) (x : F) : ∃ i, ((familyPoly d (fun a ↦ p a i)).map s).eval x ≠ 0 := by
  obtain ⟨W, he⟩ := family_bezout p hp hd
  by_contra! hz
  have e := congrArg (fun q ↦ (Polynomial.map s q).eval x) he
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_one, eval_finsetSum,
    eval_mul, eval_one, hz, mul_zero, Finset.sum_const_zero] at e
  exact zero_ne_one e

end

/-! ### Equations under sampling and reduction of a family -/

section

open Polynomial

variable {k F α : Type*} [Field k] [Field F] {n d : ℕ} (E : Set (MvPolynomial (Fin n) k))

/- The polynomial equations `E` after mapping their coefficients to `R`. -/
def Solves {R : Type*} [CommRing R] (f : k →+* R) (y : Fin n → R) : Prop :=
  ∀ e ∈ E, e.eval₂ f y = 0

variable {E} {R A : Type*} [CommRing R] [CommRing A] {f : k →+* R} {y : Fin n → R}

/- A ring homomorphism carries solutions to solutions of the mapped equations. -/
theorem Solves.map (h : Solves E f y) (g : R →+* A) : Solves E (g.comp f) (fun i ↦ g (y i)) := by
  intro e he
  rw [← MvPolynomial.hom_eval₂, h e he, _root_.map_zero]

/-- An injective ring homomorphism reflects solutions of polynomial equations. -/
private theorem solves_of_map (g : R →+* A) (hg : Function.Injective g)
    (h : Solves E (g.comp f) (fun i ↦ g (y i))) : Solves E f y := by
  intro e he
  apply hg
  rw [MvPolynomial.hom_eval₂, h e he, _root_.map_zero]

/- Equations on polynomial tuples need only be tested on an infinite set. -/
theorem solves_infinite (f : k →+* F) (p : Fin n → F[X]) {T : Set F} (ht : T.Infinite)
    (h : ∀ x ∈ T, Solves E f (fun i ↦ (p i).eval x)) (x : F) :
    Solves E f (fun i ↦ (p i).eval x) := by
  intro e he
  let q := e.eval₂ (C.comp f) p
  have hq (z : F) : q.eval z = e.eval₂ f (fun i ↦ (p i).eval z) := by
    change evalRingHom z (e.eval₂ (C.comp f) p) = _
    rw [MvPolynomial.hom_eval₂, show (evalRingHom z).comp (C.comp f) = f by ext; simp]
    rfl
  have hz : q = 0 := eq_of_infinite_eval_eq _ _ (ht.mono (by
    intro t ht'
    change q.eval t = eval t 0
    rw [hq, h t ht' e he, eval_zero]))
  rw [← hq, hz, eval_zero]

private theorem solves_sample (s : (α → k) →+* F) (p : α → Fin n → k)
    (h : ∀ a, Solves E (RingHom.id k) (p a)) :
    Solves E (s.comp (Pi.constRingHom α k)) (fun i ↦ s (fun a ↦ p a i)) := by
  refine Solves.map (f := Pi.constRingHom α k) (y := fun i a ↦ p a i) ?_ s
  intro e he
  funext a
  let ev := Pi.evalRingHom (fun _ : α ↦ k) a
  change ev (e.eval₂ (Pi.constRingHom α k) (fun i a ↦ p a i)) = 0
  rw [MvPolynomial.hom_eval₂]
  exact h a e he

variable [Infinite k]

/- Over an infinite base field, if every base-field multiple of `z` solves `E`, then so does every
multiple over the extension field. -/
theorem solves_scalar (f : k →+* F) (z : Fin n → F)
    (h : ∀ c : k, Solves E f (fun i ↦ f c * z i)) (c : F) :
    Solves E f (fun i ↦ c * z i) := by
  have hu := solves_infinite (E := E) f (fun i ↦ X * C (z i))
    (Set.infinite_range_of_injective f.injective) (by
      rintro _ ⟨a, rfl⟩
      simpa only [eval_mul, eval_X, eval_C] using h a) c
  simpa only [eval_mul, eval_X, eval_C] using hu

/- Over an infinite field, a ring map on the coefficient functions of a family of primitive
solutions of one degree gives a tuple solving the equations at every parameter and scalar in the
target field. -/
theorem family_solves (s : (α → k) →+* F) (p : α → Fin n → k[X]) (hp : ∀ a, Primitive (p a) d)
    (h : ∀ a t c, Solves E (RingHom.id k) (fun i ↦ c * (p a i).eval t)) (x c : F) :
    Solves E (s.comp (Pi.constRingHom α k))
      (fun i ↦ c * ((familyPoly d (fun a ↦ p a i)).map s).eval x) := by
  let U (i) := familyPoly d (fun a ↦ p a i)
  let f := s.comp (Pi.constRingHom α k)
  have hev (i) (t : k) : ((U i).map s).eval (f t) = s (fun a ↦ (p a i).eval t) := by
    rw [show f t = s (Pi.constRingHom α k t) from rfl, eval_map_apply]
    apply congrArg s
    funext a
    let ev := Pi.evalRingHom (fun _ : α ↦ k) a
    change ev ((U i).eval _) = _
    rw [← eval_map_apply, show (U i).map ev = p a i from familyPoly_at _ (fun b ↦ (hp b).bound i) a]
    rfl
  apply solves_scalar f _ _ c
  intro a
  have hu := solves_infinite (E := E) f (fun i ↦ C (f a) * (U i).map s)
    (Set.infinite_range_of_injective f.injective) (by
      rintro _ ⟨t, rfl⟩
      simp only [eval_mul, eval_C, hev]
      have hv := solves_sample s _ (fun b ↦ h b t a)
      change Solves E f (fun i ↦ s (Pi.constRingHom α k a * fun b ↦ (p b i).eval t)) at hv
      simpa only [_root_.map_mul, f, RingHom.comp_apply] using hv) x
  simpa only [eval_mul, eval_C] using hu

/-- For equations over an infinite field, reduction followed by cancellation of a common polynomial
preserves the equations of the affine cone. -/
private theorem reduction_solves (V : ValuationSubring F) (j : k →+* V) (p : Fin n → V[X])
    (hp : OnCone V (Solves E (V.subtype.comp j)) p)
    (g : (ResidueField V)[X]) (q : Fin n → (ResidueField V)[X])
    (hg : g ≠ 0) (hq : ∀ i, reduce V (p i) = g * q i) (t c : ResidueField V) :
    Solves E ((residue V).comp j) (fun i ↦ c * (q i).eval t) := by
  classical
  let f := (residue V).comp j
  have : Infinite (ResidueField V) := Infinite.of_injective f f.injective
  have ht : {x | g.eval x ≠ 0}.Infinite := by
    apply Set.infinite_of_finite_compl
    exact g.roots.toFinset.finite_toSet.subset (by
      intro z hz
      change ¬ g.eval z ≠ 0 at hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (not_not.mp hz)))
  have hu := solves_infinite (E := E) f (fun i ↦ C c * q i) ht (by
    intro x hx
    change g.eval x ≠ 0 at hx
    obtain ⟨a, ha⟩ := residue_surjective (R := V) x
    obtain ⟨b, hb⟩ := residue_surjective (R := V) (c / g.eval x)
    have hw : Solves E j (fun i ↦ b * (p i).eval a) := by
      apply solves_of_map V.subtype Subtype.val_injective
      simp only [_root_.map_mul, ← eval_map_apply]
      exact hp _ _
    have hv := hw.map (residue V)
    simp only [_root_.map_mul, ← eval_map_apply, ha, hb] at hv
    simp only [eval_mul, eval_C]
    convert hv using 1
    funext i
    rw [show (p i).map (residue V) = _ from hq i, eval_mul, ← mul_assoc,
      div_mul_cancel₀ _ hx]) t
  simpa only [eval_mul, eval_C] using hu

end

/-! ### Descending degrees of primitive parametrizations to an algebraically closed field -/

section

open Polynomial

variable {k F : Type*} [Field k] [Field F] [IsAlgClosed k] {n d : ℕ}
  {E : Set (MvPolynomial (Fin n) k)}

/- The degree of a primitive parametrization satisfying the cone equations over an extension of an
algebraically closed field is realized over this field. -/
theorem descend_degree (f : k →+* F) (p : Fin n → F[X]) (hp : Primitive p d)
    (he : ∀ t c, Solves E f (fun i ↦ c * (p i).eval t)) :
    ∃ q : Fin n → k[X], Primitive q d ∧
      ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (q i).eval t) := by
  let _ := f.toAlgebra
  obtain ⟨w, hw⟩ := hp.unit
  obtain ⟨j, hj, hd⟩ := hp.top
  have hn : (p j).coeff d ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hj
  let s := (⋃ i, Set.range (p i).coeff) ∪ (⋃ i, Set.range (w i).coeff) ∪ {((p j).coeff d)⁻¹}
  have hs : s.Finite := ((Set.finite_iUnion fun i ↦ (p i).coeff.finite_range).union
    (Set.finite_iUnion fun i ↦ (w i).coeff.finite_range)).union (Set.finite_singleton _)
  let A := Algebra.adjoin k s
  let a := algebraMap k A
  let b : A →+* F := A.val.toRingHom
  have hb : Function.Injective b := Subtype.val_injective
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨z, -⟩ := Algebra.exists_algHom_forall_ne_zero (k := k) (B := A) Empty.elim (·.elim)
  let φ := z.toRingHom
  have hc : φ.comp a = RingHom.id k := RingHom.ext fun x ↦ z.commutes x
  have lift (u : Fin n → F[X]) (hu : (⋃ i, Set.range (u i).coeff) ⊆ s) (i) :
      ∃ q : A[X], q.map b = u i := by
    apply (lifts_iff_coeff_lifts _).mpr
    exact fun m ↦ ⟨⟨_, Algebra.subset_adjoin (hu (Set.mem_iUnion.mpr ⟨i, m, rfl⟩))⟩, rfl⟩
  choose P hP using lift p (fun _ hx ↦ Or.inl (Or.inl hx))
  choose W hW using lift w (fun _ hx ↦ Or.inl (Or.inr hx))
  have hW' : ∑ i, W i * P i = 1 := by
    apply Polynomial.map_injective b hb
    simpa only [Polynomial.map_sum, Polynomial.map_mul, hW, hP, Polynomial.map_one] using hw
  have hbound (i) : ((P i).map φ).natDegree ≤ d := by
    apply natDegree_map_le.trans
    rw [← natDegree_map_eq_of_injective hb, hP]
    exact hp.bound i
  let u : A := ⟨((p j).coeff d)⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  have ht : ((P j).map φ).coeff d ≠ 0 := by
    have hu : (P j).coeff d * u = 1 := by
      apply hb
      rw [_root_.map_mul, _root_.map_one, ← coeff_map, hP]
      exact mul_inv_cancel₀ hn
    rw [coeff_map]
    exact left_ne_zero_of_mul (show φ ((P j).coeff d) * φ u ≠ 0 by
      rw [← _root_.map_mul, hu, _root_.map_one]; exact one_ne_zero)
  refine ⟨fun i ↦ (P i).map φ, ⟨⟨fun i ↦ (W i).map φ, ?_⟩, hbound,
    ⟨j, fun h ↦ ht (by rw [h, coeff_zero]), le_antisymm (hbound j) (le_natDegree_of_ne_zero ht)⟩⟩,
      fun t c ↦ ?_⟩
  · simpa only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_one] using
      congrArg (Polynomial.map φ) hW'
  · have hs' : Solves E a (fun i ↦ a c * (P i).eval (a t)) := by
      apply solves_of_map b hb
      simp only [_root_.map_mul, ← eval_map_apply, hP]
      exact he (f t) (f c)
    have h := hs'.map φ
    simpa only [hc, _root_.map_mul, ← eval_map_apply, ← RingHom.comp_apply φ a,
      RingHom.id_apply] using h

/- Let an algebraically closed field `k` map to the valuation ring `V`. If `S` contains the degrees
of all primitive solutions of the cone equations `E` over `k`, then it records the degrees of the
primitive parts of all nonzero reductions of solutions over `V` (`RecordsDegrees`). -/
theorem records_of_solves (S : AddSubmonoid ℕ)
    (hs : ∀ (d : ℕ) (p : Fin n → k[X]), Primitive p d →
      (∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t)) → d ∈ S)
    (V : ValuationSubring F) (j : k →+* V) :
    RecordsDegrees V (Solves E (V.subtype.comp j)) S := by
  intro p hp g q e hg hq hprim
  obtain ⟨u, hu, hw⟩ := descend_degree _ q hprim (reduction_solves V j p hp g q hg hq)
  exact hs e u hu hw

end

/-! ### The coefficients of a tuple as parameters -/

section

open Polynomial

/- The coefficients of degrees `0, …, d` of the member `a` of a family of tuples of polynomials. -/
def coordinates {k α : Type*} [Field k] {n : ℕ} (d : ℕ) (p : α → Fin n → k[X]) (a : α)
    (i : Fin n × Fin (d + 1)) : k :=
  (p a i.1).coeff i.2

namespace Degeneration

universe u

variable {k α : Type u} [Field k]

/- The homomorphism from `k` to the valuation ring of a degeneration given by the constant
functions. -/
def ground {ι : Type*} {x : α → ι → k} (D : Degeneration x) : k →+* D.V :=
  (D.sample.comp (Pi.constRingHom α k)).codRestrict D.V D.constant

end Degeneration

end

end

/-! ### Tuples without common zero generate the unit ideal -/

section

open Module Filter Polynomial

variable {k : Type*} [Field k] {m : ℕ}

/- A finite tuple of univariate polynomials over an algebraically closed field with no common
zero admits a polynomial linear combination equal to one. -/
theorem exists_sum_mul_eq_one [IsAlgClosed k] (u : Fin m → k[X])
    (h : ∀ t, ∃ i, (u i).eval t ≠ 0) : ∃ w : Fin m → k[X], ∑ i, w i * u i = 1 := by
  apply Ideal.mem_span_range_iff_exists_fun.mp
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range u))
  have hu : IsUnit p := by
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    by_contra hn
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hn
    obtain ⟨i, hi⟩ := h t
    have hm : u i ∈ Ideal.span (Set.range u) := Ideal.subset_span (Set.mem_range_self i)
    rw [hp, Ideal.mem_span_singleton] at hm
    obtain ⟨q, hq⟩ := hm
    exact hi (by rw [hq, eval_mul, show p.eval t = 0 from ht, zero_mul])
  rw [hp]
  exact Ideal.mem_span_singleton.mpr hu.dvd

end

section

/-! ### Two extensions of a domain meet in a common field -/

section

open Polynomial
open scoped TensorProduct nonZeroDivisors

universe u v

variable {R k : Type u} [CommRing R] [Field k]

/-- Two injective homomorphisms from a commutative ring, one of them to a field, agree after mapping
the two targets to a common field. The second target need not be a domain. -/
theorem _root_.RingHom.exists_field_comp_eq_comp {A : Type v} [CommRing A] (j : R →+* k)
    (hj : Function.Injective j) (g : R →+* A) (hg : Function.Injective g) :
    ∃ (F : Type (max u v)) (_ : Field F) (f : k →+* F) (s : A →+* F), f.comp j = s.comp g := by
  have := hj.isDomain j
  let _ := j.toAlgebra
  let _ := g.toAlgebra
  let b := IsFractionRing.lift (K := FractionRing R) hj
  let _ := b.toAlgebra
  have : IsScalarTower R (FractionRing R) k := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsFractionRing.lift_algebraMap (K := FractionRing R) hj r).symm
  have : Module.Flat R (FractionRing R) := IsLocalization.flat _ R⁰
  have : Module.Flat R k := Module.Flat.trans R (FractionRing R) k
  have : Nontrivial (k ⊗[R] A) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left R k A hg
  obtain ⟨I, hi⟩ := Ideal.exists_maximal (k ⊗[R] A)
  let _ := Ideal.Quotient.field I
  let π := Ideal.Quotient.mk I
  let l := (Algebra.TensorProduct.includeLeft : k →ₐ[R] k ⊗[R] A)
  let r := (Algebra.TensorProduct.includeRight : A →ₐ[R] k ⊗[R] A)
  refine ⟨_, inferInstance, π.comp l.toRingHom, π.comp r.toRingHom, RingHom.ext fun a ↦ ?_⟩
  exact congrArg π ((l.commutes a).trans (r.commutes a).symm)

end

/-! ### Homogeneous polynomials at multiples of a point -/

section

open Polynomial

variable {R A F : Type*} [CommRing R] [CommRing A] [Field F] {n m w : ℕ}
  {e : MvPolynomial (Fin n) R}

/- Scaling every argument by `c` scales a homogeneous polynomial of degree `w` by `c ^ w`. -/
theorem eval₂_const_mul_of_isHomogeneous (he : e.IsHomogeneous w) (f : R →+* A) (c : A)
    (v : Fin n → A) :
    e.eval₂ f (fun i ↦ c * v i) = c ^ w * e.eval₂ f v := by
  have h := (he.map f).eval_smul c v
  simp only [MvPolynomial.eval_map, Pi.smul_def, smul_eq_mul] at h
  exact h

end

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialTuples
