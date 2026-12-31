/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic
public import MathlibExt.AlgebraicGeometry.MoriCone.BoundedDegree
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.LengthBound
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.LocalEquations
public import MathlibExt.AlgebraicGeometry.MoriCone.NormalVectors
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates
public import MathlibExt.AlgebraicGeometry.MoriCone.RationalCoordinates
import MathlibExt.RingTheory.MvPolynomial.InfiniteZeroLocus

/-!
# 5. Rational curves of large degree split

The key statement is `NormalPresentations.splits`: let `X` be a Noetherian scheme over an
algebraically closed field that satisfies `Charts X`, and let `H` be ample. If
`NormalPresentations K n` holds, then so does `Splits K H n`: a curve of genus zero with `H·C > 0`
and `-K·C > n + 1` has the same degrees as a sum of at least two curves of genus zero with positive
degree for `H`.

`NormalPresentations K n` says that `X` has equations like those of an embedded manifold of
dimension `n`: there is a line bundle `L` such that for every globally generated `G` the coordinates
of some system of `A = L ⊗ G` satisfy equations with the following data (`ConeEquations`,
`NormalData`). There are finitely many equations, homogeneous of one degree `w > 0`. For every
polynomial solution without common zero, of degree `d > 0`, there is a curve of genus zero on `X` of
degree `d` for `A`. At each point of `X` the normal vectors of the equations form a space of
dimension `r`, where `r + n + 1` is the number `m` of coordinates; this space lies in the span of
the columns of the Jacobian matrix. And certain determinants made of `r` independent normal vectors
are, up to a common factor that is not zero, the coordinates of a line bundle of degree at least
`(r·w - m)·deg A - deg K` on every curve.

By chapter 3 a curve of genus zero is a tuple `p` of `m` polynomials without common zero, of largest
degree `d = A·C`, that satisfies the equations. The idea is to move `p` while its two ends stay
fixed.

**1. Counting the conditions.** Keep the coefficients of `p` in degrees `0` and `d` and let the
`m·(d - 1)` others vary (`Interior`, `universal`). That all multiples of all values solve the
equations `E` is an ideal in these free coefficients (`constraints`). `FewConstraints E d p` says
that fewer than `m·(d - 1)` elements of this ideal generate it modulo its product with the maximal
ideal of the point `p`. To bound the number, look at a linear functional `l` on polynomials in the
free coefficients. On the condition that comes from one equation, the parameter `t` and the multiple
`c`, the functional `l` has the value `c^w·t·q(t)`, with a polynomial `q` of degree less than
`w·d - 1` that depends only on `l` and the equation; both ends are fixed and solve the equations, so
nothing happens at `t = 0` and at infinity (`obstruction`). If `l` vanishes on the product with the
maximal ideal, then the polynomials `q`, one for each equation, form a normal vector along `p`. So
the number of conditions is at most the dimension of a space of polynomial normal vectors
(`few_of_profiles`).

This dimension is counted by a frame. Let `N = w·d - 1`, and let the values at `0` of the normal
vectors of degree at most `N` form a space of dimension `r`. Then there are `r` normal vectors of
degrees at most `a₁, …, a_r` with independent values at `0`, such that the normal vectors of degree
less than `N` form a space of dimension at most `r·N - ∑ aⱼ` (`frame_count`, `normal_count`). Hence
`FewConstraints` holds if `r·N < ∑ aⱼ + m·(d - 1)` for every such frame (`few_of_frames`).

**2. Where `-K·C > n + 1` enters.** Since the normal space at the point `p(0)` lies in the span of
the Jacobian columns, each of its vectors is the value at `0` of a polynomial normal vector along
`p` of degree at most `N` (`evaluated_normal`); so these values fill the normal space, which has
dimension `r`, as step 1 asks. The determinants of a frame are polynomials of degree at most `∑ aⱼ`,
not all zero at `0`, and up to a factor their values are the coordinates of the line bundle of
determinants; so `∑ aⱼ` is at least the degree of that line bundle on `C` (`plucker_bound`), which
is at least `(r·w - m)·d - K·C`. With `r + n + 1 = m` the inequality of step 1 follows from
`-K·C > n + 1` (`degree_inequality` and `NormalData.localEstimate`). So few conditions are imposed:
this is `LocalEstimate`.

**3. Moving and degenerating.** If fewer conditions than unknowns hold at a solution, there are
infinitely many solutions near it (`MvPolynomial.infinite_zeroLocus_inter_of_ncard_lt`, chapter C),
and near `p` a tuple still has no common zero (`primitive_open`). So there is an infinite family of
tuples of degree `d` without common zero, all with the ends of `p`, all satisfying the equations
(`split_of_few`). An infinite family has a degeneration (`Degeneration.exists_of_infinite`, chapter
C): a member over a larger field with a valuation, some of whose coefficients have a pole. Divide by
the largest coefficient and reduce. The two ends, which are constant, become zero, but not all
coefficients do; so the largest degree `e` of the limit lies strictly between `0` and `d`. The
limit, divided by the common factor of its polynomials, is again a solution. The degree lost at the
common zeros and at infinity is made up by solutions of the equations that appear when one looks
closer there, by conservation of the degree under rescaling. So `d` is the sum of `e` and `d - e`,
each a sum of degrees of solutions (`two_point_split`, `split_family`).

**4. From one degree to all.** Step 3 splits only the number `A·C`. But `A` may be chosen: by
chapter 4 only finitely many degree functions belong to sums of curves of genus zero whose degrees
for `H` are positive and add up to at most `3·(H·C)`, and one can choose a globally generated `G`
such that the degree for `A = L ⊗ G` tells the degree function of `C` from all others of them
(`testing_line`). Moreover, on every curve the degree for `A` lies between `s` and `3s` times that
for `H`, with a fixed `s ≥ 1`, so the parts of a splitting of `A·C` respect this bound. A splitting
of the number `A·C` is then a splitting of all degrees at once (`SplitsDegree.splits`).

The chain of the proof is `NormalPresentations.estimate`, then `EmbeddedEstimate.splitsDegree`, then
`SplitsDegree.splits`.

In `GenusZeroSplitting.lean` the theorem `exists_curveClass_eq_sum_of_genus_eq_zero` puts this
together with chapter 8: the same for a smooth projective variety `X` with `K = Ωⁿ`, without the
conditions `Charts` and `NormalPresentations`. There `H·C > 0` need not be assumed: by
`exists_abs_curveDegrees_le` the degree of `H` bounds that of `Ωⁿ`, which is not zero on `C`.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open Module

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Splitting

open PolynomialTuples

/-! ### Degree on the two charts of a degenerating parametrization -/

section

open Polynomial IsLocalRing

variable {F : Type*} [Field F] {d n : ℕ}

/-- At a nonzero `x`, the degree-`d` reflection of a polynomial of degree at most
`d` evaluates to `x ^ d * p (x⁻¹)`. -/
private theorem reflect_eval (p : F[X]) (h : p.natDegree ≤ d) {x : F} (hx : x ≠ 0) :
    (reflect d p).eval x = x ^ d * p.eval x⁻¹ := by
  let _ := invertibleOfNonzero hx
  have he := eval₂_reflect_mul_pow (RingHom.id F) x d (reflect d p)
    (natDegree_reflect_le.trans (max_le le_rfl h))
  rw [reflect_reflect, invOf_eq_inv, mul_comm] at he
  exact he.symm

variable (V : ValuationSubring F) (P : (Fin n → F) → Prop)

private theorem other_chart (p : Fin n → V[X]) (hf : FreeTuple V p) (h : OnCone V P p)
    (hd : ∀ i, (generic V (p i)).natDegree ≤ d)
    (ht : ∃ i, (generic V (p i)).coeff d ≠ 0)
    (hinf : ∀ c, P (fun i ↦ c * (generic V (p i)).coeff d)) :
    FreeTuple V (fun i ↦ reflect d (p i)) ∧ OnCone V P (fun i ↦ reflect d (p i)) := by
  have h0 (i) : (generic V (reflect d (p i))).eval 0 = (generic V (p i)).coeff d := by
    simp only [generic, ← reflect_map, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  have hx (x : F) (h : x ≠ 0) (i) : (generic V (reflect d (p i))).eval x =
      x ^ d * (generic V (p i)).eval x⁻¹ := by
    unfold generic
    rw [← reflect_map, reflect_eval _ (hd i) h]
  constructor
  · intro x
    by_cases he : x = 0
    · simpa only [he, h0] using ht
    obtain ⟨i, hi⟩ := hf x⁻¹
    exact ⟨i, by rw [hx x he]; exact mul_ne_zero (pow_ne_zero _ he) hi⟩
  · intro x c
    by_cases he : x = 0
    · simpa only [he, h0] using hinf c
    simpa only [hx x he, mul_assoc] using h x⁻¹ (c * x ^ d)

/-- The drop in degree is the order at the origin in the other chart. -/
private theorem order_at_infinity (p : Fin n → V[X]) {e : ℕ} (he : e ≤ d)
    (hb : ∀ i, (reduce V (p i)).natDegree ≤ e) (ht : ∃ i, (reduce V (p i)).coeff e ≠ 0) :
    BaseOrder V (fun i ↦ reflect d (p i)) 0 (d - e) := by
  constructor
  · intro i j hj
    rw [taylor_zero, reduce, ← reflect_map, coeff_reflect, revAt_le (by omega : j ≤ d)]
    exact coeff_eq_zero_of_natDegree_lt ((hb i).trans_lt (by omega))
  · obtain ⟨i, hi⟩ := ht
    refine ⟨i, ?_⟩
    rw [taylor_zero, reduce, ← reflect_map, coeff_reflect, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self he]
    exact hi

/-- Over an algebraically closed field, consider a generic parametrization without common zero that
lies on the cone `P` together with all multiples of its leading coefficients. If its reduction is
not zero, but vanishes at both ends, then its degree is a sum of two strictly positive sums of
degrees of primitive specializations. -/
private theorem two_point_split [IsAlgClosed F] (S : AddSubmonoid ℕ) (hs : RecordsDegrees V P S)
    (p : Fin n → V[X]) (hf : FreeTuple V p) (hp : OnCone V P p)
    (hd : ∀ i, (p i).natDegree ≤ d) (ht : ∃ i, (generic V (p i)).coeff d ≠ 0)
    (hinf : ∀ c, P (fun i ↦ c * (generic V (p i)).coeff d))
    (hz : ∀ i, (reduce V (p i)).coeff 0 = 0) (hl : ∀ i, (reduce V (p i)).coeff d = 0)
    (hn : ∃ i j, (reduce V (p i)).coeff j ≠ 0) :
    ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∈ S ∧ f ∈ S ∧ d = e + f := by
  obtain ⟨i, j, hij⟩ := hn
  obtain ⟨l, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ (reduce V (p i)).natDegree) ⟨i, Finset.mem_univ _⟩
  let e := (reduce V (p l)).natDegree
  have hb (i) : (reduce V (p i)).natDegree ≤ e := hmax i (Finset.mem_univ _)
  have hj : j ≠ 0 := fun h ↦ hij (h ▸ hz i)
  have he : 0 < e := (Nat.pos_of_ne_zero hj).trans_le ((le_natDegree_of_ne_zero hij).trans (hb i))
  have hh : (reduce V (p l)).coeff e ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    exact fun h ↦ he.ne (by simp [e, h])
  have hle : e ≤ d := natDegree_map_le.trans (hd l)
  have hlt : e < d := lt_of_le_of_ne hle (fun h ↦ hh (h.symm ▸ hl l))
  obtain ⟨hf', hp'⟩ := other_chart V P p hf hp (fun i ↦ natDegree_map_le.trans (hd i)) ht hinf
  exact ⟨e, d - e, he, Nat.sub_pos_of_lt hlt, conserve_affine V P S hs p hf hp hb ⟨l, hh⟩,
    conserve_order V P S hs _ _ hf' hp' 0 (order_at_infinity V p hle hb ⟨l, hh⟩),
    (Nat.add_sub_of_le hle).symm⟩

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Splitting

/-! ### Splitting a degree in a family of parametrizations with two fixed values -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialTuples.Degeneration

open Splitting

open IsLocalRing Polynomial

variable {k α : Type u} [Field k] {n d : ℕ} {p : α → Fin n → k[X]}
  (D : Degeneration (coordinates d p))

open Classical in
/-- Integral coordinates on the generic parametrization. -/
private def tuple (i : Fin n) : D.V[X] := ofFn (d + 1) (fun j ↦ D.y (i, j))

private theorem tuple_bound (i : Fin n) : (D.tuple i).natDegree ≤ d := by
  classical
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d + 1) _)

private theorem tuple_coefficient (i : Fin n) (j : ℕ) (hj : j ≤ d) :
    (D.tuple i).coeff j = D.y (i, ⟨j, Nat.lt_succ_of_le hj⟩) := by
  classical
  rw [tuple, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj)]

private theorem tuple_generic (hp : ∀ a, Primitive (p a) d) (i : Fin n) :
    generic D.V (D.tuple i) = (familyPoly d (fun a ↦ p a i)).map D.sample * C D.r.val := by
  ext j
  rw [generic, coeff_map, coeff_mul_C, coeff_map, familyPoly_coeff _ (fun a ↦ (hp a).bound i)]
  by_cases hj : j ≤ d
  · rw [tuple_coefficient _ _ _ hj]
    exact D.normalized _
  · have hz : (fun a ↦ (p a i).coeff j) = 0 := funext fun a ↦
      coeff_eq_zero_of_natDegree_lt (((hp a).bound i).trans_lt (lt_of_not_ge hj))
    rw [coeff_eq_zero_of_natDegree_lt ((D.tuple_bound i).trans_lt (lt_of_not_ge hj)), hz,
      _root_.map_zero, _root_.map_zero, zero_mul]

private theorem tuple_free (hp : ∀ a, Primitive (p a) d) (hd : 0 < d) : FreeTuple D.V D.tuple := by
  intro x
  obtain ⟨i, hi⟩ := family_free D.sample p hp hd x
  refine ⟨i, ?_⟩
  rw [tuple_generic _ hp, eval_mul, eval_C]
  exact mul_ne_zero hi (fun h ↦ D.nonzero (Subtype.ext h))

private theorem tuple_fixed (i : Fin n) (j : ℕ) (hj : j ≤ d) {c : k}
    (h : ∀ a, (p a i).coeff j = c) : (reduce D.V (D.tuple i)).coeff j = 0 := by
  rw [reduce, coeff_map, tuple_coefficient _ _ _ hj]
  exact D.constant_vanishes _ h

private theorem tuple_nonzero : ∃ i j, (reduce D.V (D.tuple i)).coeff j ≠ 0 := by
  obtain ⟨⟨i, j⟩, hj⟩ := D.nontrivial_reduction
  refine ⟨i, j, ?_⟩
  rw [reduce, coeff_map, tuple_coefficient _ _ _ (Nat.le_of_lt_succ j.isLt)]
  exact hj

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialTuples.Degeneration

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Splitting

open CurveDegrees ProjectiveCoordinates NormalVectors PolynomialTuples LocalEquations LengthBound
open RationalCoordinates BoundedDegree

section

open IsLocalRing Polynomial

variable {k α : Type u} [Field k] {n d : ℕ} {E : Set (MvPolynomial (Fin n) k)}

/-- Over an algebraically closed field, let a family of primitive tuples of degree `d > 0`, all with
the same coefficients in degrees `0` and `d`, have infinitely many distinct members. Let all
multiples of their values, and of the tuple of coefficients of degree `d`, solve `E`. Then `d` is
the sum of two positive elements of every additive submonoid of `ℕ` containing the degrees of all
primitive tuples all multiples of whose values solve `E`. -/
private theorem split_family [IsAlgClosed k] (S : AddSubmonoid ℕ)
    (hs : ∀ (e : ℕ) (q : Fin n → k[X]), Primitive q e →
      (∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (q i).eval t)) → e ∈ S)
    (p : α → Fin n → k[X]) (hd : 0 < d) (hp : ∀ a, Primitive (p a) d)
    (he : ∀ a t c, Solves E (RingHom.id k) (fun i ↦ c * (p a i).eval t))
    (u v : Fin n → k) (hu : ∀ a i, (p a i).coeff 0 = u i) (hv : ∀ a i, (p a i).coeff d = v i)
    (hvsol : ∀ c, Solves E (RingHom.id k) (fun i ↦ c * v i))
    (hinf : (Set.range (coordinates d p)).Infinite) :
    ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∈ S ∧ f ∈ S ∧ d = e + f := by
  obtain ⟨D⟩ := Degeneration.exists_of_infinite hinf
  let j := D.V.subtype.comp D.ground
  have hcoeff (i) : (generic D.V (D.tuple i)).coeff d = j (v i) * D.r.val := by
    rw [D.tuple_generic hp, coeff_mul_C, coeff_map, familyPoly_coeff _ (fun a ↦ (hp a).bound i)]
    simp only [hv]
    rfl
  obtain ⟨a, ha⟩ := hinf.nonempty
  obtain ⟨b, -⟩ := ha
  obtain ⟨i, hi, hi'⟩ := (hp b).top
  have hv' : v i ≠ 0 := by rw [← hv b, ← hi']; exact leadingCoeff_ne_zero.mpr hi
  refine two_point_split D.V _ S (records_of_solves S hs D.V D.ground) D.tuple
    (D.tuple_free hp hd) ?_ D.tuple_bound ⟨i, ?_⟩ ?_
      (fun l ↦ D.tuple_fixed l 0 (Nat.zero_le _) (fun a ↦ hu a l))
      (fun l ↦ D.tuple_fixed l d le_rfl (fun a ↦ hv a l)) D.tuple_nonzero
  · intro x c
    change Solves E (D.sample.comp (Pi.constRingHom α k)) _
    simp only [D.tuple_generic hp, eval_mul, eval_C, ← mul_assoc]
    convert family_solves D.sample p hp he x (c * D.r.val) using 1
    funext l
    rw [mul_right_comm]
  · rw [hcoeff]
    exact mul_ne_zero ((map_ne_zero_iff j j.injective).mpr hv')
      (fun h ↦ D.nonzero (Subtype.ext h))
  · intro c
    simp only [hcoeff]
    have hj : ∀ a : k, Solves E j (fun i ↦ j a * j (v i)) := by
      intro a
      simpa only [_root_.map_mul, RingHom.comp_id] using (hvsol a).map j
    convert solves_scalar j (fun i ↦ j (v i)) hj (c * D.r.val) using 1
    funext l
    ring

end

/-! ### The affine parameter space of polynomial tuples with fixed endpoints -/

section

open Polynomial

variable {k : Type*} [Field k] {m d : ℕ} {E : Set (MvPolynomial (Fin m) k)}

/- The indices of the coefficients of degrees `1, …, d - 1` of `m` polynomials of degree at most
`d`, called free coefficients. -/
abbrev Interior (m d : ℕ) := Fin m × Fin (d - 1)

section

variable (d) (p : Fin m → k[X])

/- The coefficients of degrees `1, …, d - 1` of the tuple `p`, called the parameter of `p`. -/
def point (i : Interior m d) : k := (p i.1).coeff (i.2.val + 1)

/- The tuple of polynomials of degree at most `d` with the coefficients of `p` in degrees `0` and
`d` and independent variables as free coefficients. -/
def universal (i : Fin m) : (MvPolynomial (Interior m d) k)[X] := by
  classical
  exact ofFn (d + 1) (fun j ↦ if h : 0 < j.val ∧ j.val < d then
    MvPolynomial.X (i, ⟨j.val - 1, by omega⟩) else MvPolynomial.C ((p i).coeff j))

/-- The tuple with parameter `x`: its coefficients in degrees `0` and `d` are those of `p`, and its
free coefficients are given by `x`. -/
private def atParam (x : Interior m d → k) (i : Fin m) : k[X] :=
  (universal d p i).map (MvPolynomial.eval x)

private theorem bound (x : Interior m d → k) (i) : (atParam d p x i).natDegree ≤ d := by
  classical
  apply natDegree_map_le.trans
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d + 1) _)

private theorem coeff_atParam (x : Interior m d → k) (i) (j : ℕ) (hj : j ≤ d) :
    (atParam d p x i).coeff j = if h : 0 < j ∧ j < d then x (i, ⟨j - 1, by omega⟩)
      else (p i).coeff j := by
  classical
  rw [atParam, coeff_map, universal, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj)]
  split <;> simp_all

/-- The tuple with parameter `x` has the coefficients of `p` in degrees `0` and `d`. -/
private theorem ends (x : Interior m d → k) (i) :
    (atParam d p x i).coeff 0 = (p i).coeff 0 ∧ (atParam d p x i).coeff d = (p i).coeff d := by
  simp [coeff_atParam d p x i 0 (Nat.zero_le _), coeff_atParam d p x i d le_rfl]

/-- The tuple with the parameter of a primitive tuple `p` of degree `d` is `p`. -/
private theorem source (hp : Primitive p d) : atParam d p (point d p) = p := by
  funext i
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_atParam _ _ _ _ _ hj]
    split
    · rename_i h
      simp only [point, Nat.sub_add_cancel h.1]
    · rfl
  · rw [coeff_eq_zero_of_natDegree_lt ((bound d p _ i).trans_lt (not_le.mp hj)),
      coeff_eq_zero_of_natDegree_lt ((hp.bound i).trans_lt (not_le.mp hj))]

/-- Distinct parameters give tuples with distinct coefficients. -/
private theorem coordinates_injective : Function.Injective (coordinates d (atParam d p)) := by
  intro x y he
  funext ⟨i, j⟩
  have h := congrFun he (i, ⟨j.val + 1, by omega⟩)
  change (atParam d p x i).coeff (j.val + 1) = (atParam d p y i).coeff (j.val + 1) at h
  rw [coeff_atParam _ _ _ _ _ (by omega), coeff_atParam _ _ _ _ _ (by omega),
    dite_eq_left (by omega), dite_eq_left (by omega)] at h
  exact h

private theorem polynomial_evaluation : PolynomialEvaluation id (atParam d p) := by
  intro x t
  have he (y : Interior m d → k) (i) :
      MvPolynomial.eval y ((universal d p i).eval (MvPolynomial.C t)) =
        (atParam d p y i).eval t := by
    rw [← eval_map_apply, MvPolynomial.eval_C]
    rfl
  exact ⟨fun i ↦ (universal d p i).eval (MvPolynomial.C t), he x, fun y ↦ ⟨1, fun i ↦ by
    rw [one_mul]; exact he y i⟩⟩

/-- Over an infinite field, let `p` be a primitive tuple of degree `d`. Some polynomial in the free
coefficients does not vanish at the parameter of `p`, and the tuple is primitive of degree `d` at
every parameter where this polynomial does not vanish. -/
private theorem primitive_open [Infinite k] (hp : Primitive p d) :
    ∃ f : MvPolynomial (Interior m d) k, MvPolynomial.eval (point d p) f ≠ 0 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 → Primitive (atParam d p x) d := by
  have h0 : Primitive (atParam d p (point d p)) d := by rwa [source d p hp]
  obtain ⟨f, hf, hv⟩ := lower_test id _ (polynomial_evaluation d p) _ h0
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hid⟩ := hp.top
  have htop : (atParam d p x i).coeff d ≠ 0 := by
    rw [(ends d p x i).2, ← hid]; exact leadingCoeff_ne_zero.mpr hi
  obtain ⟨g, q, e, hg, hq, hprim, he⟩ := primitive_part _ (bound d p x) ⟨i, htop⟩
  have hn : ¬ e < d := by
    intro h
    exact hx (hv x q e hprim h fun t ↦ ⟨g.eval t, fun j ↦ by rw [hq, eval_mul]⟩)
  have hu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hg, show g.natDegree = 0 by omega]; rfl)
  obtain ⟨r, hr⟩ := (hu.dvd : g ∣ 1)
  obtain ⟨w, hw⟩ := hprim.unit
  refine ⟨⟨fun j ↦ r * w j, ?_⟩, bound d p x, ⟨i, fun h ↦ htop (by rw [h, coeff_zero]),
    le_antisymm (bound d p x i) (le_natDegree_of_ne_zero htop)⟩⟩
  calc
    _ = (g * r) * ∑ j, w j * q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hq]; ring
    _ = 1 := by rw [hw, mul_one, ← hr]

end

end

/-! ### Local constraints for the two-point splitting criterion -/

section

open Polynomial

variable {k : Type*} [Field k] {m : ℕ} (E : Set (MvPolynomial (Fin m) k)) (d : ℕ)
    (p : Fin m → k[X])

/- The polynomial in the free coefficients of the universal tuple which expresses that `c` times
the value of this tuple at `t` satisfies the equation `e`. -/
def condition (e : MvPolynomial (Fin m) k) (t c : k) : MvPolynomial (Interior m d) k :=
  e.eval₂ MvPolynomial.C fun i ↦ MvPolynomial.C c * (universal d p i).eval (MvPolynomial.C t)

/- The ideal generated by the conditions that all multiples of all values of the universal tuple
solve the equations `E`. -/
def constraints : Ideal (MvPolynomial (Interior m d) k) :=
  Ideal.span {f | ∃ e ∈ E, ∃ t c, f = condition d p e t c}

/-- At the parameter `x`, the polynomial `condition d p e t c` takes the value of `e` at `c` times
the value at `t` of the tuple with parameter `x`. -/
private theorem eval_condition (e : MvPolynomial (Fin m) k) (t c : k) (x : Interior m d → k) :
    MvPolynomial.aeval x (condition d p e t c) =
      e.eval₂ (RingHom.id k) (fun i ↦ c * (atParam d p x i).eval t) := by
  rw [MvPolynomial.aeval_eq_eval, condition, MvPolynomial.hom_eval₂,
    show (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id k by ext; simp]
  simp only [map_mul, MvPolynomial.eval_C, ← eval_map_apply, atParam]

private theorem mem_constraints (x : Interior m d → k) :
    x ∈ MvPolynomial.zeroLocus k (constraints E d p) ↔
      ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (atParam d p x i).eval t) := by
  rw [constraints, MvPolynomial.zeroLocus_span]
  constructor
  · intro h t c e he
    rw [← eval_condition]
    exact h _ ⟨e, he, t, c, rfl⟩
  · rintro h _ ⟨e, he, t, c, rfl⟩
    rw [eval_condition]
    exact h t c e he

/- The equations `E` impose few constraints at `p`: the ideal `constraints E d p` is generated,
modulo its product with the maximal ideal of the point of `p`, by fewer of its elements than the
number `m * (d - 1)` of free coefficients. -/
def FewConstraints : Prop :=
  ∃ s : Set (MvPolynomial (Interior m d) k), s.Finite ∧ s.ncard < m * (d - 1) ∧
    s ⊆ constraints E d p ∧ constraints E d p ≤ Ideal.span s ⊔
      MvPolynomial.vanishingIdeal k {point d p} • constraints E d p

variable {d p E} [IsAlgClosed k]

/-- Over an algebraically closed field, let all multiples of the values of a primitive tuple of
degree `d` solve `E`. All multiples of the tuple of its coefficients of degree `d` solve `E`. -/
private theorem leading_solves (hp : Primitive p d)
    (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t)) (c : k) :
    Solves E (RingHom.id k) (fun i ↦ c * (p i).coeff d) := by
  have ht : {x : k | x ≠ 0}.Infinite := Set.infinite_of_finite_compl (by simp)
  have h := solves_infinite (E := E) (RingHom.id k) (fun i ↦ C c * reflect d (p i)) ht (by
    intro x hx
    simp only [eval_mul, eval_C, reflect_eval _ (hp.bound _) (show x ≠ 0 from hx), ← mul_assoc]
    exact he x⁻¹ (c * x ^ d)) 0
  simpa only [eval_mul, eval_C, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero] using h

/-- Over an algebraically closed field, let all multiples of the values of a primitive tuple `p` of
degree `d > 0` solve `E`, and let `E` impose few constraints at `p`. Then `d` is the sum of two
positive elements of every additive submonoid of `ℕ` containing the degrees of all primitive tuples
all multiples of whose values solve `E`. -/
private theorem split_of_few (S : AddSubmonoid ℕ)
    (hs : ∀ (e : ℕ) (q : Fin m → k[X]), Primitive q e →
      (∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (q i).eval t)) → e ∈ S)
    (hd : 0 < d) (hp : Primitive p d)
    (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t))
    (h : FewConstraints E d p) :
    ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e ∈ S ∧ f ∈ S ∧ d = e + f := by
  obtain ⟨s, hs', hc, hsub, hgen⟩ := h
  have hx : point d p ∈ MvPolynomial.zeroLocus k (constraints E d p) := by
    rw [mem_constraints, source d p hp]
    exact he
  obtain ⟨f, hf, hv⟩ := primitive_open d p hp
  let T := {y ∈ MvPolynomial.zeroLocus k (constraints E d p) | MvPolynomial.eval y f ≠ 0}
  have ht : T.Infinite := MvPolynomial.infinite_zeroLocus_inter_of_ncard_lt _ hx hs'
    (by simpa only [Interior, Nat.card_prod, Nat.card_fin] using hc) hsub hgen hf
  have : Infinite T := ht.to_subtype
  refine split_family S hs (fun y : T ↦ atParam d p y) hd (fun y ↦ hv _ y.property.2)
    (fun y ↦ (mem_constraints _ _ _ _).mp y.property.1) (fun i ↦ (p i).coeff 0)
    (fun i ↦ (p i).coeff d) (fun y i ↦ (ends d p y i).1) (fun y i ↦ (ends d p y i).2)
    (leading_solves hp he) ?_
  exact Set.infinite_range_of_injective (fun _ _ h ↦ Subtype.ext (coordinates_injective d p h))

end

/-! ### Detecting decompositions of rational curve classes by one degree -/

section

open _root_.CategoryTheory _root_.AlgebraicGeometry CoherentCurveLinearSeries CurveVectorBundles
open ProjectiveLineSystems NumericalCurveCones
open Finsupp (linearCombination)

section Avoid

variable {Λ : Type*}

private theorem separate (c : Λ → ℝ) (W : Set (Λ → ℝ)) (hf : W.Finite) :
    ∃ R : Λ →₀ ℤ, ∀ v ∈ W, v ≠ c → linearCombination ℤ v R ≠ linearCombination ℤ c R := by
  classical
  induction W, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert w S hw hs ih =>
    obtain ⟨R, hR⟩ := ih
    by_cases he : w = c
    · refine ⟨R, fun v hv hn ↦ hR v ?_ hn⟩
      exact (Set.mem_insert_iff.mp hv).resolve_left fun h ↦ hn (h.trans he)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    let a := fun v ↦ linearCombination ℤ v R - linearCombination ℤ c R
    let t := fun v : Λ → ℝ ↦ (c i - v i) / a v
    obtain ⟨B, hB⟩ := ((hs.insert w).image t).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_gt B
    refine ⟨(m : ℤ) • R + Finsupp.single i 1, fun v hv hn eq ↦ ?_⟩
    simp only [map_add, map_smul, Finsupp.linearCombination_single, zsmul_eq_mul] at eq
    push_cast at eq
    have e : (m : ℝ) * a v = c i - v i := by unfold a; linarith
    by_cases h : a v = 0
    · rw [h, mul_zero] at e
      rcases Set.mem_insert_iff.mp hv with rfl | h'
      · exact hi (sub_eq_zero.mp e.symm).symm
      · exact hR v h' hn (sub_eq_zero.mp h)
    · have lt := (hB (Set.mem_image_of_mem t hv)).trans_lt hm
      exact lt.ne ((eq_div_iff h).mpr e).symm

private theorem perturb (c : Λ → ℝ) (W : Set (Λ → ℝ)) (hf : W.Finite) (H : Λ)
    (R : Λ →₀ ℤ) (hR : ∀ v ∈ W, v ≠ c → linearCombination ℤ v R ≠ linearCombination ℤ c R) (B : ℝ) :
    ∃ m : ℕ, B < m ∧ ∀ v ∈ W,
      linearCombination ℤ v R + m * v H = linearCombination ℤ c R + m * c H → v = c := by
  let t := fun v ↦ (linearCombination ℤ c R - linearCombination ℤ v R) / (v H - c H)
  obtain ⟨b, hb⟩ := (hf.image t).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max b B)
  refine ⟨m, (le_max_right _ _).trans_lt hm, fun v hv he ↦ ?_⟩
  by_contra hn
  have h : v H ≠ c H := by
    intro h
    rw [h] at he
    exact hR v hv hn (add_right_cancel he)
  have lt := (hb (Set.mem_image_of_mem t hv)).trans_lt ((le_max_left _ _).trans_lt hm)
  exact lt.ne ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith)).symm

end Avoid

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  [IsNoetherian X.left] {K H : LineBundle X.left} (hH : IsAmpleLine H)

/- The degree functions of sums of curves of genus zero, repetitions allowed, each of positive
degree for `H` and together of degree at most `B` for `H`. -/
def cycles (X : Over (Spec (.of k))) (H : LineBundle X.left) (B : ℝ) :
    Set (LineBundle X.left → ℝ) :=
  {v | ∃ (m : ℕ) (E : Fin m → Curve X),
    (∀ j, genus (E j).source.hom = 0 ∧ 0 < curveDegrees (E j) H) ∧
    (∑ j, curveDegrees (E j) H) ≤ B ∧ v = ∑ j, curveDegrees (E j)}

include hH in
private theorem finite_cycles (hc : Charts X) (B : ℝ) : (cycles X H B).Finite := by
  let S := {v | ∃ C : Curve X, Parametrized C ∧ curveDegrees C H ≤ B ∧ curveDegrees C = v}
  have : Finite S := finite_curveDegrees_le H hH hc B
  let W (m : ℕ) := Set.range (fun E : Fin m → S ↦ ∑ j, (E j).val)
  apply ((Set.finite_Iic ⌊B⌋₊).biUnion fun m _ ↦ show (W m).Finite from Set.finite_range _).subset
  rintro v ⟨m, E, he, hB, rfl⟩
  have hm : (m : ℝ) ≤ B := by
    refine le_trans ?_ hB
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ positive_degree (E i) H (he i).2))
  have hmem (i : Fin m) : curveDegrees (E i) ∈ S :=
    ⟨E i, rational_coordinates (E i) (he i).1,
      (Finset.single_le_sum (fun j _ ↦ (he j).2.le) (Finset.mem_univ i)).trans hB, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨m, Nat.le_floor hm, fun i ↦ ⟨_, hmem i⟩, rfl⟩

omit [IsAlgClosed k] [_root_.AlgebraicGeometry.IsNoetherian X.left] in
private theorem sum_linearCombination {m : ℕ} (E : Fin m → Curve X) (R : LineBundle X.left →₀ ℤ) :
    linearCombination ℤ (∑ j, curveDegrees (E j)) R =
      ∑ j, linearCombination ℤ (curveDegrees (E j)) R := by
  simp only [← integralForm_apply, map_sum]

/-- Let `H` be ample and let `Charts X` hold. For a given curve `C` some globally generated `G`
makes the degree of `L ⊗ G` on every curve at least that of `H`, and such that a splitting of the
degree of `C` for `L ⊗ G` into those of curves of genus zero, all positive, is a splitting for every
line bundle. The bundle `G` depends on `C`. -/
private theorem testing_line (hH : IsAmpleLine H) (hc : Charts X) (C : Curve X)
    (L : LineBundle X.left) :
    ∃ G : LineBundle X.left, GloballyGenerated G.val ∧
      let A := tensorLine L G
      (∀ E : Curve X, curveDegrees E H ≤ curveDegrees E A) ∧
      ∀ (m : ℕ) (E : Fin m → Curve X),
        (∀ j, genus (E j).source.hom = 0 ∧ 0 < curveDegrees (E j) A) →
        curveDegrees C A = ∑ j, curveDegrees (E j) A →
          ∀ L, curveDegrees C L = ∑ j, curveDegrees (E j) L := by
  let B := 3 * curveDegrees C H
  obtain ⟨R, hR⟩ := separate (curveDegrees C) _ (finite_cycles hH hc B)
  obtain ⟨T, hT⟩ := realize R
  obtain ⟨hn, hb⟩ := exists_abs_curveDegrees_le H hH
  obtain ⟨b, hb0, hbd⟩ := hb T
  obtain ⟨J⟩ := nonempty_inverseLine L
  let U := tensorLine J.inverse T
  obtain ⟨N, hN⟩ := hH U.val U.property.isFinitePresentation
  obtain ⟨q, hq, hsep⟩ := perturb (curveDegrees C) _ (finite_cycles hH hc B) H R hR
    (max (2 * b + 1) N)
  let G := tensorLine U (powerLine H q)
  let A := tensorLine L G
  have hA (E : Curve X) :
      curveDegrees E A = linearCombination ℤ (curveDegrees E) R + q * curveDegrees E H := by
    unfold A G U
    simp only [curveDegrees_tensor, curveDegrees_power,
      curveDegrees_inverse E L J, hT]
    ring
  have hq' : 2 * b + 1 < q := (le_max_left _ _).trans_lt hq
  have hqN : (N : ℝ) ≤ q := (le_max_right _ _).trans hq.le
  have hlow (E : Curve X) : ((q : ℝ) - b) * curveDegrees E H ≤ curveDegrees E A := by
    rw [hA, ← hT]
    linarith only [(abs_le.mp (hbd E)).1]
  have hhigh (E : Curve X) : curveDegrees E A ≤ 3 * ((q : ℝ) - b) * curveDegrees E H := by
    rw [hA, ← hT]
    linarith only [(abs_le.mp (hbd E)).2, mul_le_mul_of_nonneg_right
      (show 2 * b ≤ (q : ℝ) by linarith) (hn E)]
  refine ⟨G, hN q (by exact_mod_cast hqN), fun E ↦ ?_, fun m E he hsum ↦ ?_⟩
  · exact (le_mul_of_one_le_left (hn E) (by linarith : 1 ≤ (q : ℝ) - b)).trans (hlow E)
  change curveDegrees C A = ∑ j, curveDegrees (E j) A at hsum
  have hE : ∀ i, genus (E i).source.hom = 0 ∧ 0 < curveDegrees (E i) H := fun i ↦
    ⟨(he i).1, pos_of_mul_pos_right ((he i).2.trans_le (hhigh _)) (by linarith)⟩
  have htot : (∑ i, curveDegrees (E i) H) ≤ B := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (q : ℝ) - b)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ ↦ hlow (E i))).trans ?_
    rw [← hsum]
    exact (hhigh C).trans_eq (by unfold B; ring)
  have heq := hsep _ ⟨m, E, hE, htot, rfl⟩ (by
    rw [sum_linearCombination, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← hA]
    simpa only [hA] using hsum.symm)
  exact fun L ↦ by simpa only [Finset.sum_apply] using congrFun heq.symm L

/- There is a line bundle `L` such that, for every globally generated `G`, the degree for
`A = L ⊗ G` of every curve of genus zero with positive degree for `A` and `n + 1 < -deg K` is the
sum of those of at least two curves of genus zero of positive degree for `A`. -/
def SplitsDegree (K : LineBundle X.left) (n : ℕ) : Prop :=
  ∃ L : LineBundle X.left, ∀ G : LineBundle X.left, GloballyGenerated G.val →
    let A := tensorLine L G
    ∀ C : Curve X, genus C.source.hom = 0 → 0 < curveDegrees C A →
    n + 1 < -curveDegrees C K → ∃ m : ℕ, 2 ≤ m ∧ ∃ E : Fin m → Curve X,
      (∀ j, genus (E j).source.hom = 0 ∧ 0 < curveDegrees (E j) A) ∧
      curveDegrees C A = ∑ j, curveDegrees (E j) A

include hH in
/-- Let `X` be a Noetherian scheme over an algebraically closed field satisfying `Charts X`, and let
`H` be ample. If degrees split for `K` and `n` (`SplitsDegree`), then the classes of curves of genus
zero split (`Splits`). -/
private theorem SplitsDegree.splits {n : ℕ} (hc : Charts X) (hs : SplitsDegree (X := X) K n) :
    Splits (X := X) K H n := by
  intro C hg hp hlen
  obtain ⟨L, hs⟩ := hs
  obtain ⟨G, ha, hdom, ht⟩ := testing_line hH hc C L
  let A := tensorLine L G
  obtain ⟨m, hm, E, he, hsum⟩ := hs G ha C hg (hp.trans_le (hdom C)) hlen
  refine ⟨m, hm, E, fun j ↦ ⟨(he j).1, ?_⟩, ht m E he hsum⟩
  obtain ⟨b, hb, h⟩ := (exists_abs_curveDegrees_le H hH).2 A
  exact pos_of_mul_pos_right ((he j).2.trans_le ((le_abs_self _).trans (h _))) hb

end

/-! ### Rational cycles from local equations for maps into a cone -/

section

open _root_.CategoryTheory _root_.AlgebraicGeometry CoherentCurveLinearSeries CurveVectorBundles
open ProjectiveLineSystems NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))} (A : LineBundle X.left)

/-- The degree of a cycle of `m` rational curves, each of positive degree. -/
private def CycleDegree (m d : ℕ) : Prop :=
  ∃ C : Fin m → Curve X, (∀ i, genus (C i).source.hom = 0 ∧ 0 < curveDegrees (C i) A) ∧
    (d : ℝ) = ∑ i, curveDegrees (C i) A

variable {A} {m n d e : ℕ}

private theorem CycleDegree.add (h : CycleDegree (X := X) A m d) (h' : CycleDegree (X := X) A n e) :
    CycleDegree (X := X) A (m + n) (d + e) := by
  obtain ⟨C, hc, hd⟩ := h
  obtain ⟨D, hD, he⟩ := h'
  refine ⟨Fin.append C D, ?_, ?_⟩
  · intro i
    let good (E : Curve X) := genus E.source.hom = 0 ∧ 0 < curveDegrees E A
    change good (Fin.append C D i)
    refine Fin.addCases (m := m) (n := n) ?_ ?_ i
    · intro j; rw [Fin.append_left]; exact hc j
    · intro j; rw [Fin.append_right]; exact hD j
  · rw [Nat.cast_add, hd, he, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

private theorem CycleDegree.pos (h : CycleDegree (X := X) A m d) (hd : 0 < d) : 0 < m := by
  by_contra! hm
  obtain rfl := Nat.eq_zero_of_le_zero hm
  obtain ⟨C, -, he⟩ := h
  simp at he
  omega

/-- Degrees of rational cycles, including the empty one. -/
private def cycleDegrees (A : LineBundle X.left) : AddSubmonoid ℕ where
  carrier := {d | ∃ m, CycleDegree (X := X) A m d}
  zero_mem' := ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  add_mem' := by
    rintro d e ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨_, hm.add hn⟩

variable {S : System (X := X) A}

private theorem mem_cycleDegrees (B : ConeEquations S) (d : ℕ) (p : Fin S.size → Polynomial k)
    (hp : Primitive p d) (he : ∀ t c, Solves B.equations (RingHom.id k)
      (fun i ↦ c * (p i).eval t)) : d ∈ cycleDegrees (X := X) A := by
  rcases d.eq_zero_or_pos with h | h
  · rw [h]; exact AddSubmonoid.zero_mem _
  obtain ⟨C, hC, hd⟩ := B.realizes d p h hp he
  exact ⟨1, fun _ ↦ C, fun _ ↦ ⟨hC, hd.symm ▸ (by exact_mod_cast h : (0 : ℝ) < d)⟩,
    by simp [hd]⟩

/- Let `C` be a curve on `X` with `n + 1 < -deg K`, and let `x t`, for `t` in `k`, be points of `C`
whose coordinates in every system of every line bundle `L` are the values at `t` of a primitive
tuple of degree the degree of `C` for `L`. When the degree `d` of `C` for `A` is positive, the
equations impose few constraints (`FewConstraints`) at every primitive tuple of degree `d` which
gives the coordinates of these points in `S`. -/
def LocalEstimate (B : ConeEquations S) (K : LineBundle X.left) (n : ℕ) : Prop :=
  ∀ (C : Curve X), n + 1 < -curveDegrees C K →
    ∀ x : k → C.source.left, (∀ (L : LineBundle X.left) (T : System (X := X) L),
      ∃ (b : ℕ) (u : Fin T.size → Polynomial k), curveDegrees C L = b ∧ Primitive u b ∧
        ∀ t, Evaluates T (C.map.left (x t)) (fun i ↦ (u i).eval t)) →
    ∀ (d : ℕ) (p : Fin S.size → Polynomial k), 0 < d → curveDegrees C A = d → Primitive p d →
      (∀ t, Evaluates S (C.map.left (x t)) (fun i ↦ (p i).eval t)) →
        FewConstraints B.equations d p

variable {K : LineBundle X.left}

/- There is a line bundle `L` such that, for every globally generated `G`, some system of `L ⊗ G`
has cone equations satisfying the local estimate for `K` and `n`. -/
def EmbeddedEstimate (K : LineBundle X.left) (n : ℕ) : Prop :=
  ∃ L : LineBundle X.left, ∀ G : LineBundle X.left, GloballyGenerated G.val →
    ∃ S : System (X := X) (tensorLine L G), ∃ B : ConeEquations S, LocalEstimate B K n

/-- Over an algebraically closed field, an embedded estimate for `K` and `n` implies the splitting
of degrees `SplitsDegree K n`. -/
private theorem EmbeddedEstimate.splitsDegree (h : EmbeddedEstimate (X := X) K n) :
    SplitsDegree (X := X) K n := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun G hG C hg hpos hlen ↦ ?_⟩
  let A := tensorLine L G
  obtain ⟨S, B, hb⟩ := hL G hG
  obtain ⟨x, hx⟩ := rational_coordinates C hg
  obtain ⟨d, p, hd, hp, he⟩ := hx A S
  have hd' : 0 < d := by exact_mod_cast (hpos.trans_eq hd)
  have hsmall := hb C hlen x hx d p hd' hd hp he
  obtain ⟨e, f, he', hf', ⟨a, ha⟩, ⟨b, hb'⟩, hef⟩ := split_of_few _ (mem_cycleDegrees B) hd' hp
    (fun t ↦ B.holds _ _ (he t)) hsmall
  have hn : 2 ≤ a + b := Nat.add_le_add (ha.pos he') (hb'.pos hf')
  obtain ⟨D, hD, hs⟩ := ha.add hb'
  exact ⟨_, hn, D, hD, hd.trans ((congrArg Nat.cast hef).trans hs)⟩

end

/-! ### Counting polynomial sections from degrees of independent frames -/

section

private theorem prefix_cost (u : ℕ → ℕ) (r N a : ℕ) (ha : a ≤ N)
    (h : ∀ i < a, u i ≤ r) :
    a + (∑ i ∈ Finset.range N, min (r + 1) (u i)) ≤
      N + ∑ i ∈ Finset.range N, min r (u i) := by
  let z := fun i ↦ if i < a then 1 else 0
  have hz : ∑ i ∈ Finset.range N, z i = a := by
    have he : (Finset.range N).filter (· < a) = Finset.range a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [z, ← Finset.sum_filter, he, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hN : ∑ _ ∈ Finset.range N, (1 : ℕ) = N := by simp
  conv_lhs => lhs; rw [← hz]
  conv_rhs => lhs; rw [← hN]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold z
  split
  · rename_i hi
    have := h i hi
    omega
  · omega

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (Q : ℕ → Submodule k V) [∀ i, FiniteDimensional k (Q i)] (π : V →ₗ[k] W)

omit [∀ i, FiniteDimensional k (Q i)] in
/-- Let spaces of sections of degree at most `i` be given such that the evaluation in degree `N` has
rank at least `r`. There is a frame of `r` independent values at the chosen point with total degree
bounded by the deficits of the ranks of evaluation in the smaller degrees. -/
private theorem cheap_frame (N r : ℕ) (hr : r ≤ finrank k ((Q N).map π)) :
    ∃ (v : Fin r → V) (d : Fin r → ℕ), (∀ j, d j ≤ N ∧ v j ∈ Q (d j)) ∧
      LinearIndependent k (fun j ↦ π (v j)) ∧
      (∑ j, d j) + (∑ i ∈ Finset.range N, min r (finrank k ((Q i).map π))) ≤ r * N := by
  classical
  let u (i) := finrank k ((Q i).map π)
  induction r with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, by simp⟩
  | succ r ih =>
    obtain ⟨v, d, hd, hv, hc⟩ := ih (le_trans (Nat.le_succ _) hr)
    have hex : ∃ i, r < u i := ⟨N, hr⟩
    let a := Nat.find hex
    have ha : a ≤ N := Nat.find_min' hex hr
    have hmin : ∀ i < a, u i ≤ r := fun i hi ↦ le_of_not_gt (Nat.find_min hex hi)
    have hlt : r < u a := Nat.find_spec hex
    have hn : ¬ (Q a).map π ≤ Submodule.span k (Set.range fun j ↦ π (v j)) := by
      intro h
      have : Module.Finite k (Submodule.span k (Set.range fun j ↦ π (v j))) :=
        Module.Finite.span_of_finite k (Set.finite_range _)
      have hle := Submodule.finrank_mono h
      rw [finrank_span_eq_card hv, Fintype.card_fin] at hle
      exact hlt.not_ge hle
    obtain ⟨w, ⟨b, hb, rfl⟩, hw⟩ := IsConcreteLE.not_le_iff_exists.mp hn
    refine ⟨Fin.cons b v, Fin.cons a d, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨ha, hb⟩
      | succ j => exact hd j
    · rw [linearIndependent_finSucc]
      exact ⟨hv, hw⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero, Nat.succ_mul]
      simp only [Fin.cons_succ]
      have ht := prefix_cost u r N a ha hmin
      unfold u at ht
      omega

/-- Let a filtration by finite-dimensional spaces start at zero. If sections vanishing at the chosen
point in filtration step `i + 1` come from step `i` by a linear operation, the dimensions are
bounded by the sum of the evaluation ranks. -/
private theorem section_count (h0 : Q 0 = ⊥) (X : V →ₗ[k] V)
    (hker : ∀ i, Q (i + 1) ⊓ LinearMap.ker π ≤ (Q i).map X) (N : ℕ) :
    finrank k (Q N) ≤ ∑ i ∈ Finset.range N, finrank k ((Q (i + 1)).map π) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    let f := π.domRestrict (Q (N + 1))
    have hr : LinearMap.range f = (Q (N + 1)).map π := by
      change LinearMap.range (π.comp (Q (N + 1)).subtype) = _
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hk : (LinearMap.ker f).map (Q (N + 1)).subtype ≤ (Q N).map X := by
      rintro _ ⟨x, hx, rfl⟩
      exact hker N ⟨x.property, hx⟩
    have hl := (Submodule.finrank_mono hk).trans (Submodule.finrank_map_le X (Q N))
    have he := ((LinearMap.ker f).equivMapOfInjective _ (Q (N + 1)).subtype_injective).finrank_eq
    rw [← he] at hl
    rw [← f.finrank_range_add_finrank_ker, hr, Finset.sum_range_succ, add_comm]
    exact Nat.add_le_add_right (hl.trans ih) _

/-- Let `Q` be an increasing sequence of finite-dimensional subspaces with `Q 0 = ⊥`, and let `π`
and `X` be linear maps such that the elements of `Q (i + 1)` in the kernel of `π` lie in the image
of `Q i` under `X`. If the image of `Q (N + 1)` under `π` has dimension `r`, there are `r` vectors
`v j ∈ Q (d j + 1)`, with `d j ≤ N` and linearly independent images under `π`, such that `∑ d j`
plus the dimension of `Q N` is at most `r * N`. -/
private theorem frame_count (h0 : Q 0 = ⊥) (hmono : Monotone Q) (X : V →ₗ[k] V)
    (hker : ∀ i, Q (i + 1) ⊓ LinearMap.ker π ≤ (Q i).map X) (N r : ℕ)
    (hr : finrank k ((Q (N + 1)).map π) = r) :
    ∃ (v : Fin r → V) (d : Fin r → ℕ), (∀ j, d j ≤ N ∧ v j ∈ Q (d j + 1)) ∧
      LinearIndependent k (fun j ↦ π (v j)) ∧ (∑ j, d j) + finrank k (Q N) ≤ r * N := by
  obtain ⟨v, d, hv, hi, hc⟩ := cheap_frame (fun i ↦ Q (i + 1)) π N r hr.ge
  refine ⟨v, d, hv, hi, (Nat.add_le_add_left (section_count Q π h0 X hker N) _).trans ?_⟩
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _) hc
  intro i hi'
  refine le_min ?_ le_rfl
  rw [← hr]
  exact Submodule.finrank_mono (Submodule.map_mono (hmono (Nat.add_le_add_right
    (Finset.mem_range.mp hi').le _)))

end

/-! ### A dual bound for the number of local equations -/

section

variable {k T R : Type*} [Field k] [CommRing R] [Algebra k R]

section

variable {m d : ℕ} (E : Set (MvPolynomial (Fin m) k)) (d : ℕ) (p : Fin m → Polynomial k)

/-- The function sending `(e, t, c)` to the value of the linear functional `l` at
`condition d p e t c`. -/
private def profile (l : Dual k (MvPolynomial (Interior m d) k)) : E × k × k → k :=
  fun t ↦ l (condition d p t.1 t.2.1 t.2.2)

/-- If a space of dimension less than `m * (d - 1)` contains the profiles of all linear functionals
vanishing on the product of `constraints E d p` with the maximal ideal of the point of `p`, then `E`
imposes few constraints at `p`. -/
private theorem few_of_profiles (V : Submodule k (E × k × k → k)) [FiniteDimensional k V]
    (hV : finrank k V < m * (d - 1))
    (h : ∀ l : Dual k (MvPolynomial (Interior m d) k),
      (∀ r ∈ MvPolynomial.vanishingIdeal k {point d p} • constraints E d p, l r = 0) →
        profile E d p l ∈ V) : FewConstraints E d p := by
  let g (t : E × k × k) := condition d p t.1 t.2.1 t.2.2
  have hg : Ideal.span (Set.range g) = constraints E d p := by
    unfold constraints
    congr 1
    ext r
    constructor
    · rintro ⟨⟨e, t, c⟩, rfl⟩; exact ⟨e, e.property, t, c, rfl⟩
    · rintro ⟨e, he, t, c, rfl⟩; exact ⟨(⟨e, he⟩, t, c), rfl⟩
  obtain ⟨s, hs, hd, hi, hj⟩ := exists_generators_modulo g _ V h
  rw [hg] at hi hj
  exact ⟨s, hs, hd.trans_lt hV, hi, hj⟩

end

end

/-! ### Polynomial normal vectors along a parametrized curve -/

section

open Polynomial

variable {k : Type*} [Field k] {m : ℕ} (E : Set (MvPolynomial (Fin m) k)) [Fintype E]
  (p : Fin m → k[X])

/-- Polynomial tuples of degree strictly below `j` satisfying the syzygies of the
equations evaluated along `p`. -/
private def normal (j : ℕ) : Submodule k (E → k[X]) where
  carrier := {v | (∀ e, v e ∈ degreeLT k j) ∧
    ∀ a : E → MvPolynomial (Fin m) k, (∑ e, a e * e.val) = 0 →
      ∑ e, (a e).eval₂ C p * v e = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨fun e ↦ Submodule.add_mem _ (hv e) (hw e), fun a ha ↦ ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv' a ha, hw' a ha, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨fun e ↦ Submodule.smul_mem _ c (hv e), fun a ha ↦ ?_⟩
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hv' a ha, smul_zero]

/-- The polynomial normal vectors along `p` of degree less than `j` form a finite-dimensional
space. -/
private instance finiteNormal (j : ℕ) : FiniteDimensional k (normal E p j) := by
  have : Module.Finite k (degreeLT k j) := Module.Finite.equiv (degreeLTEquiv k j).symm
  let f : normal E p j →ₗ[k] (E → degreeLT k j) :=
    { toFun v e := ⟨v.val e, v.property.1 e⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective f fun v w h ↦
    Subtype.ext (funext fun e ↦ congrArg Subtype.val (congrFun h e))

private theorem normal_zero : normal E p 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  funext e
  by_contra hn
  have h := mem_degreeLT.mp (hv.1 e)
  rw [degree_eq_natDegree hn] at h
  exact (not_lt_of_ge (by exact_mod_cast (Nat.zero_le (v e).natDegree) :
    ((0 : ℕ) : WithBot ℕ) ≤ (v e).natDegree)) h

private theorem normal_mono : Monotone (normal E p) := by
  intro i j hij v hv
  exact ⟨fun e ↦ mem_degreeLT.mpr ((mem_degreeLT.mp (hv.1 e)).trans_le (by exact_mod_cast hij)),
    hv.2⟩

variable {E}

/-- The linear map sending a tuple of polynomials to the tuple of their values at zero. -/
private def atZero : (E → k[X]) →ₗ[k] (E → k) where
  toFun v e := (v e).eval 0
  map_add' _ _ := funext fun _ ↦ eval_add
  map_smul' c v := funext fun e ↦ eval_smul c (v e) 0

/-- Multiplication by the source parameter. -/
private def shift : (E → k[X]) →ₗ[k] (E → k[X]) where
  toFun v e := X * v e
  map_add' _ _ := funext fun _ ↦ mul_add ..
  map_smul' c v := by ext e : 1; simp

variable (E)

private theorem normal_div (j : ℕ) : normal E p (j + 1) ⊓ LinearMap.ker atZero ≤
    (normal E p j).map shift := by
  rintro v ⟨⟨hv, hs⟩, he⟩
  have hx (e) : X ∣ v e := by
    have h : X - C (0 : k) ∣ v e := dvd_iff_isRoot.mpr (show (v e).eval 0 = 0 from congrFun he e)
    simpa using h
  choose w hw using hx
  refine ⟨w, ⟨fun e ↦ ?_, fun a ha ↦ ?_⟩, funext fun e ↦ (hw e).symm⟩
  · by_cases hz : w e = 0
    · rw [hz]; exact Submodule.zero_mem _
    have h := hv e
    rw [hw, mem_degreeLT, degree_mul, degree_X] at h
    rw [mem_degreeLT]
    rw [degree_eq_natDegree hz] at h ⊢
    norm_cast at h ⊢
    omega
  · apply mul_left_cancel₀ (X_ne_zero (R := k))
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans ?_ (hs a ha)
    exact Finset.sum_congr rfl fun e _ ↦ by rw [mul_left_comm, ← hw]

/-- The linear map sending a tuple `v` of polynomials to the function
`(e, t, c) ↦ c ^ w * (t * (v e).eval t)`. -/
private def realizeProfile (w : ℕ) : (E → k[X]) →ₗ[k] (E × k × k → k) where
  toFun v x := x.2.2 ^ w * (x.2.1 * (v x.1).eval x.2.1)
  map_add' v u := by ext; simp [eval_add, mul_add]
  map_smul' c v := by ext; simp [eval_smul]; ring

/-- Let the values at zero of the polynomial normal vectors along `p` of degree at most `N` form a
space of dimension `r`, and let `r * N < ∑ a j + b` for all `r` normal vectors of degrees at most
`a j ≤ N` with linearly independent values at zero. The profiles (`realizeProfile`) of the normal
vectors of degree less than `N` form a space of dimension less than `b`. -/
private theorem normal_count (w N r b : ℕ)
    (hr : finrank k ((normal E p (N + 1)).map atZero) = r)
    (hdet : ∀ (v : Fin r → E → k[X]) (a : Fin r → ℕ),
      (∀ j, a j ≤ N ∧ v j ∈ normal E p (a j + 1)) →
        LinearIndependent k (fun j ↦ atZero (v j)) → r * N < (∑ j, a j) + b) :
    finrank k ((normal E p N).map (realizeProfile E w)) < b := by
  obtain ⟨v, a, hv, hi, hm⟩ := frame_count (normal E p) atZero (normal_zero E p)
    (normal_mono E p) shift (normal_div E p) N r hr
  apply lt_of_le_of_lt (Submodule.finrank_map_le _ _)
  exact lt_of_add_lt_add_left (hm.trans_lt (hdet v a hv hi))

end

/-! ### Homogeneous equations on the universal parametrization -/

section

open Polynomial

variable {k R ι : Type*} [Field k] [CommRing R] {w d m : ℕ}

private theorem monomial_top (f : k →+* R) (v : ι → R[X]) (hv : ∀ i, (v i).natDegree ≤ d)
    (s : ι →₀ ℕ) (c : k) :
    let e := MvPolynomial.monomial s c
    (e.eval₂ (C.comp f) v).natDegree ≤ s.degree * d ∧
      (e.eval₂ (C.comp f) v).coeff (s.degree * d) = e.eval₂ f (fun i ↦ (v i).coeff d) := by
  induction s using Finsupp.induction with
  | zero => simp [← MvPolynomial.C_apply]
  | single_add i n s _ _ ih =>
    dsimp only
    rw [map_add, Finsupp.degree_single, add_mul, MvPolynomial.monomial_single_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    have h := natDegree_pow_le_of_le n (hv i)
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1), by
      rw [coeff_mul_add_eq_of_natDegree_le h ih.1, coeff_pow_of_natDegree_le (hv i), ih.2]⟩

/-- Let `v i` be polynomials of degree at most `d` over a commutative ring `R` and `e` a homogeneous
polynomial of degree `w`, with coefficients mapped to `R` by `f`. The polynomial `e(v)` has degree
at most `w * d`, and its coefficient of degree `w * d` is the value of `e` at the coefficients of
degree `d` of the `v i`. -/
private theorem homogeneous_top (f : k →+* R) (v : ι → R[X]) (hv : ∀ i, (v i).natDegree ≤ d)
    (e : MvPolynomial ι k) (he : e.IsHomogeneous w) :
    (e.eval₂ (C.comp f) v).natDegree ≤ w * d ∧
      (e.eval₂ (C.comp f) v).coeff (w * d) = e.eval₂ f (fun i ↦ (v i).coeff d) := by
  induction he using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le ha.1 hb.1), by rw [coeff_add, ha.2, hb.2]⟩
  | monomial s c hs =>
    have hh : s.degree = w := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hs]
    rw [← hh]
    exact monomial_top f v hv s c

/-- Let `p` be a polynomial of degree at most `d` whose coefficients in degrees `0` and `d` are
zero. Applying a linear functional to its coefficients and dividing by `X` gives a polynomial of
degree less than `d - 1`. -/
private theorem apply_coefficients [Algebra k R] (l : Dual k R) (p : R[X])
    (hb : p.natDegree ≤ d) (h0 : p.coeff 0 = 0) (ht : p.coeff d = 0) :
    ∃ q : k[X], q ∈ degreeLT k (d - 1) ∧ ∀ t : k, l (p.eval (algebraMap k R t)) = t * q.eval t := by
  classical
  let u := ofFn (d + 1) (fun i ↦ l (p.coeff i))
  have hu (i : ℕ) : u.coeff i = l (p.coeff i) := by
    by_cases h : i < d + 1
    · rw [show u = _ from rfl, ofFn_coeff_eq_val_of_lt _ h]
    · rw [show u = _ from rfl, ofFn_coeff_eq_zero_of_ge _ (not_lt.mp h),
        coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)), _root_.map_zero]
  have hu' : u.natDegree ≤ d := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have hux : X ∣ u := by
    rw [X_dvd_iff, hu, h0, _root_.map_zero]
  obtain ⟨q, hq⟩ := hux
  refine ⟨q, ?_, fun t ↦ ?_⟩
  · by_cases hz : q = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hu0 : u ≠ 0 := hq.trans_ne (mul_ne_zero X_ne_zero hz)
    have hlt : u.natDegree < d := lt_of_le_of_ne hu' (fun h ↦ leadingCoeff_ne_zero.mpr hu0
      (by rw [leadingCoeff, h, hu, ht, _root_.map_zero]))
    rw [hq, natDegree_mul X_ne_zero hz, natDegree_X] at hlt
    exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hz).mp (by omega))
  · have he : l (p.eval (algebraMap k R t)) = u.eval t := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hb), eval_eq_sum_range' (Nat.lt_succ_of_le hu'),
        _root_.map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu, ← _root_.map_pow, mul_comm, ← Algebra.smul_def, _root_.map_smul,
        smul_eq_mul, mul_comm]
    rw [he, hq, eval_mul, eval_X]

variable {p : Fin m → k[X]}

/-- Let `e` be homogeneous of degree `w` and vanish at all values of `p` and at the tuple of its
coefficients of degree `d`. For every linear functional `l` on the polynomials in the free
coefficients, there is a polynomial `q` of degree less than `w * d - 1` such that `l` takes the
value `c ^ w * (t * q.eval t)` at `condition d p e t c`, for all `t` and `c`. -/
private theorem obstruction (e : MvPolynomial (Fin m) k) (he : e.IsHomogeneous w)
    (hz : ∀ t, MvPolynomial.eval (fun i ↦ (p i).eval t) e = 0)
    (ht : MvPolynomial.eval (fun i ↦ (p i).coeff d) e = 0)
    (l : Dual k (MvPolynomial (Interior m d) k)) :
    ∃ q : k[X], q ∈ degreeLT k (w * d - 1) ∧
      ∀ t c : k, l (condition d p e t c) = c ^ w * (t * q.eval t) := by
  let f := MvPolynomial.C (σ := Interior m d) (R := k)
  let U := universal d p
  have hb (i) : (U i).natDegree ≤ d := by
    classical
    exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d + 1) _)
  let r := e.eval₂ (C.comp f) U
  have hr (t : k) : r.eval (f t) = e.eval₂ f (fun i ↦ (U i).eval (f t)) := by
    change evalRingHom (f t) (e.eval₂ (C.comp f) U) = _
    rw [MvPolynomial.hom_eval₂, show (evalRingHom (f t)).comp (C.comp f) = f by ext; simp]
    rfl
  have ends' (j) (h : j = 0 ∨ j = d) (i) : (U i).coeff j = f ((p i).coeff j) := by
    classical
    unfold U universal
    rw [ofFn_coeff_eq_val_of_lt _ (by omega : j < d + 1)]
    split
    · rename_i hh
      change 0 < j ∧ j < d at hh
      omega
    · rfl
  obtain ⟨hdeg, htop⟩ := homogeneous_top f U hb e he
  have ht' : r.coeff (w * d) = 0 := by
    rw [show r = _ from rfl, htop]
    simp only [ends' d (Or.inr rfl)]
    exact (MvPolynomial.eval₂_comp f (fun i ↦ (p i).coeff d) e).symm.trans
      (by rw [ht, _root_.map_zero])
  have hz' : r.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, ← _root_.map_zero f, hr]
    simp only [_root_.map_zero, ← coeff_zero_eq_eval_zero, ends' 0 (Or.inl rfl)]
    rw [show (fun i ↦ f ((p i).coeff 0)) = f ∘ (fun i ↦ (p i).eval 0) by
      funext i; simp [coeff_zero_eq_eval_zero], ← MvPolynomial.eval₂_comp, hz, _root_.map_zero]
  obtain ⟨q, hq, hq'⟩ := apply_coefficients l r hdeg hz' ht'
  refine ⟨q, hq, fun t c ↦ ?_⟩
  change l (e.eval₂ f (f c • fun i ↦ (U i).eval (f t))) = _
  rw [he.eval₂_smul, ← hr, ← hq']
  have h := l.map_smul (c ^ w) (r.eval (f t))
  rw [smul_eq_mul, Algebra.smul_def] at h
  exact h

end

/-! ### Relations among the obstructions to deforming a parametrization -/

section

open Polynomial

variable {k ι : Type*} [Field k] {w d m : ℕ}
variable {E : Set (MvPolynomial (Fin m) k)} [Fintype E] {p : Fin m → k[X]}

private theorem syzygy (hp : Primitive p d) (l : Dual k (MvPolynomial (Interior m d) k))
    (hl : ∀ u ∈ MvPolynomial.vanishingIdeal k {point d p} • constraints E d p, l u = 0)
    (a : E → MvPolynomial (Fin m) k) (ha : ∑ e, a e * e.val = 0) (t : k) :
    ∑ e, ((a e).eval₂ C p).eval t * l (condition d p e t 1) = 0 := by
  let g := MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* MvPolynomial (Interior m d) k)
    (fun i ↦ (universal d p i).eval (MvPolynomial.C t))
  have hg (b : MvPolynomial (Fin m) k) : g b = condition d p b t 1 := by
    simp only [condition, _root_.map_one, one_mul]
    rfl
  have hval (b : MvPolynomial (Fin m) k) :
      MvPolynomial.eval (point d p) (g b) = (b.eval₂ C p).eval t := by
    rw [hg, ← MvPolynomial.aeval_eq_eval, eval_condition, source d p hp]
    change _ = evalRingHom t (b.eval₂ C p)
    rw [MvPolynomial.hom_eval₂, show (evalRingHom t).comp C = RingHom.id k by ext; simp]
    simp
  have h := congrArg l (congrArg g ha)
  rw [_root_.map_sum, _root_.map_sum, _root_.map_zero g, _root_.map_zero l] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [_root_.map_mul g, hg e.val, dual_mul_eq_eval_mul _ _ l hl _ _ (Ideal.subset_span
    (show condition d p e.val t 1 ∈ {f | ∃ b ∈ E, ∃ t c, f = condition d p b t c} from
      ⟨e, e.property, t, 1, rfl⟩)), hval]

variable [IsAlgClosed k]

private theorem profile_mem (hw : ∀ e ∈ E, MvPolynomial.IsHomogeneous e w)
    (hp : Primitive p d) (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t))
    (l : Dual k (MvPolynomial (Interior m d) k))
    (hl : ∀ u ∈ MvPolynomial.vanishingIdeal k {point d p} • constraints E d p, l u = 0) :
    profile E d p l ∈ (normal E p (w * d - 1)).map (realizeProfile E w) := by
  have hz (e : E) (t) : MvPolynomial.eval (fun i ↦ (p i).eval t) e.val = 0 := by
    simpa only [one_mul, MvPolynomial.eval₂_id] using he t 1 e.val e.property
  have ht (e : E) : MvPolynomial.eval (fun i ↦ (p i).coeff d) e.val = 0 := by
    simpa only [one_mul, MvPolynomial.eval₂_id] using leading_solves hp he 1 e.val e.property
  choose q hq hq' using fun e : E ↦ obstruction e.val (hw e e.property) (hz e) (ht e) l
  refine ⟨q, ⟨hq, fun a ha ↦ ?_⟩, funext fun x ↦ (hq' x.1 x.2.1 x.2.2).symm⟩
  apply mul_left_cancel₀ (X_ne_zero (R := k))
  rw [mul_zero]
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_X, eval_finsetSum, Finset.mul_sum, eval_zero]
  refine Eq.trans ?_ (syzygy hp l hl a ha t)
  exact Finset.sum_congr rfl fun e _ ↦ by rw [eval_mul, hq', one_pow, one_mul, mul_left_comm]

/-- Over an algebraically closed field, let all multiples of the values of a primitive tuple `p` of
degree `d` solve finitely many homogeneous equations `E` of degree `w`, and let the values at zero
of the normal vectors along `p` of degree at most `w * d - 1` form a space of dimension `r`. If
`r * (w * d - 1) < ∑ a j + m * (d - 1)` for all `r` normal vectors of degrees at most
`a j ≤ w * d - 1` with linearly independent values at zero, then `E` imposes few constraints at
`p`. -/
private theorem few_of_frames (hw : ∀ e ∈ E, MvPolynomial.IsHomogeneous e w)
    (hp : Primitive p d) (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t))
    (r : ℕ) (hr : finrank k ((normal E p (w * d - 1 + 1)).map atZero) = r)
    (hdet : ∀ (v : Fin r → E → k[X]) (a : Fin r → ℕ),
      (∀ j, a j ≤ w * d - 1 ∧ v j ∈ normal E p (a j + 1)) →
        LinearIndependent k (fun j ↦ atZero (v j)) → r * (w * d - 1) < (∑ j, a j) + m * (d - 1)) :
    FewConstraints E d p := by
  exact few_of_profiles E d p _ (normal_count E p w _ r _ hr hdet) (profile_mem hw hp he)

end

/-! ### Evaluation of polynomial normal sections and the Jacobian -/

section

open Polynomial

variable {k : Type*} [Field k] {m d w j : ℕ}
  (E : Set (MvPolynomial (Fin m) k)) [Fintype E]

variable {E} {p : Fin m → k[X]}

/-- The value at `t` of a polynomial normal vector along `p` lies in the fibre of the normal module
at the value of `p` at `t`. -/
private theorem normal_eval {v : E → k[X]} (hv : v ∈ normal E p j) (t : k) :
    (fun e ↦ (v e).eval t) ∈ fibre E (fun i ↦ (p i).eval t) := by
  refine mem_fibre.mpr fun a ha ↦ ?_
  have h := congrArg (evalRingHom t) (hv.2 a ha)
  rw [_root_.map_sum, _root_.map_zero] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [_root_.map_mul, MvPolynomial.hom_eval₂,
    show (evalRingHom t).comp C = RingHom.id k by ext; simp]
  rfl

variable [Infinite k]

private theorem column_normal (hw : 0 < w) (hd : 0 < d)
    (hE : ∀ e ∈ E, MvPolynomial.IsHomogeneous e w) (hp : Primitive p d)
    (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t)) (i : Fin m) :
    (fun e : E ↦ (MvPolynomial.pderiv i e.val).eval₂ C p) ∈ normal E p (w * d) := by
  have hz (e : E) : e.val.eval₂ C p = 0 := by
    apply Polynomial.funext
    intro t
    change evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂, show (evalRingHom t).comp C = RingHom.id k by ext; simp, eval_zero]
    have h := he t 1 e.val e.property
    simp only [one_mul] at h
    exact h
  constructor
  · intro e
    change (MvPolynomial.pderiv i e.val).eval₂ C p ∈ degreeLT k (w * d)
    have hh := (homogeneous_top (RingHom.id k) p hp.bound (MvPolynomial.pderiv i e.val)
      (hE _ e.property).pderiv).1
    rw [RingHom.comp_id] at hh
    by_cases h : (MvPolynomial.pderiv i e.val).eval₂ C p = 0
    · rw [h]; exact Submodule.zero_mem _
    exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h).mp
      (hh.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hd)))
  · intro a ha
    let φ := MvPolynomial.eval₂Hom C p
    have h := congrArg φ (congrArg (MvPolynomial.pderiv i) ha)
    rw [_root_.map_sum, _root_.map_sum, _root_.map_zero (MvPolynomial.pderiv i),
      _root_.map_zero φ] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.pderiv_mul, _root_.map_add, _root_.map_mul, _root_.map_mul,
      show φ e.val = 0 from hz e, mul_zero, zero_add]
    rfl

/-- Over an infinite field, let all multiples of the values of a primitive tuple `p` of degree
`d > 0` solve finitely many homogeneous equations of degree `w > 0`, and let the normal fibre at the
value of `p` at zero be contained in the span of the columns of the Jacobian. This fibre is the
space of the values at zero of the polynomial normal vectors along `p` of degree less than
`w * d`. -/
private theorem evaluated_normal (hw : 0 < w) (hd : 0 < d)
    (hE : ∀ e ∈ E, MvPolynomial.IsHomogeneous e w) (hp : Primitive p d)
    (he : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t))
    (hspan : fibre E (fun i ↦ (p i).eval 0) ≤
      Submodule.span k (Set.range (column E (fun i ↦ (p i).eval 0)))) :
    (normal E p (w * d)).map atZero = fibre E (fun i ↦ (p i).eval 0) := by
  refine le_antisymm ?_ (hspan.trans (Submodule.span_le.mpr ?_))
  · rintro _ ⟨v, hv, rfl⟩
    exact normal_eval hv 0
  · rintro _ ⟨i, rfl⟩
    refine ⟨_, column_normal hw hd hE hp he i, funext fun e ↦ ?_⟩
    change evalRingHom (0 : k) ((MvPolynomial.pderiv i e.val).eval₂ C p) = _
    rw [MvPolynomial.hom_eval₂, show (evalRingHom (0 : k)).comp C = RingHom.id k by ext; simp]
    exact (column_apply i e).symm

end

/-! ### The degree of the Plücker coordinates of a normal frame -/

section

open Polynomial

variable {k ι : Type*} [Field k] {m w d r n b : ℕ}

private theorem eval_minor (v : Fin r → ι → k[X]) (s : Fin r → ι) (t : k) :
    (minor v s).eval t = minor (fun j i ↦ (v j i).eval t) s := by
  unfold minor
  exact (evalRingHom t).map_det _

private theorem degree_minor (v : Fin r → ι → k[X]) (s : Fin r → ι) (a : Fin r → ℕ)
    (ha : ∀ i j, (v j i).natDegree ≤ a j) : (minor v s).natDegree ≤ ∑ j, a j := by
  unfold minor
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ha (s (σ j)) j)

variable {E : Set (MvPolynomial (Fin m) k)} [Fintype E] {p : Fin m → k[X]}

/-- Over an infinite field, let `v j` be `r` polynomial normal vectors along `p` of degrees at most
`a j` with linearly independent values at zero, and let `u` be a primitive tuple of degree `b`. If
at every `t` the minors with rows `s i` of any `r` vectors of the normal fibre at the value of `p`
are a multiple of the values of `u`, by a nonzero factor for linearly independent vectors, then
`b ≤ ∑ a j`. -/
private theorem plucker_bound [Infinite k] (v : Fin r → E → k[X]) (a : Fin r → ℕ)
    (hv : ∀ j, v j ∈ normal E p (a j + 1)) (hi : LinearIndependent k (fun j ↦ atZero (v j)))
    (s : Fin n → Fin r → E) {u : Fin n → k[X]} (hu : Primitive u b)
    (hs : ∀ t (z : Fin r → E → k), (∀ j, z j ∈ fibre E (fun i ↦ (p i).eval t)) →
      ∃ c : k, (LinearIndependent k z → c ≠ 0) ∧ ∀ i, minor z (s i) = c * (u i).eval t) :
    b ≤ ∑ j, a j := by
  have hdeg (i : E) (j) : (v j i).natDegree ≤ a j := by
    by_cases h : v j i = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp ((hv j).1 i)))
  let M (i) := minor v (s i)
  have hM (t : k) : ∃ c : k, (t = 0 → c ≠ 0) ∧ ∀ i, (M i).eval t = c * (u i).eval t := by
    obtain ⟨c, hc, he⟩ := hs t _ fun j ↦ normal_eval (hv j) t
    exact ⟨c, by rintro rfl; exact hc hi, fun i ↦ (eval_minor _ _ _).trans (he i)⟩
  by_contra! h
  have hm (i) : M i ∈ degreeLT k b := by
    by_cases hz : M i = 0
    · rw [hz]; exact Submodule.zero_mem _
    exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hz).mp
      ((degree_minor v (s i) a hdeg).trans_lt h))
  have hz := hu.minimal (fun i ↦ ⟨_, hm i⟩) (by
    intro i j t
    obtain ⟨c, -, hc⟩ := hM t
    change (u i).eval t * (M j).eval t = (u j).eval t * (M i).eval t
    rw [hc, hc]; ring)
  obtain ⟨c, hc, he⟩ := hM 0
  obtain ⟨i, hi⟩ := primitive_eval hu 0
  have hz' : M i = 0 := congrArg Subtype.val (congrFun hz i)
  exact mul_ne_zero (hc rfl) hi ((he i).symm.trans (by rw [hz', eval_zero]))

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Splitting

/-! ### Adjunction and the fixed-endpoint equation bound -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.NormalVectors

open ProjectiveCoordinates LengthBound Splitting

section

open _root_.CategoryTheory _root_.AlgebraicGeometry CoherentCurveLinearSeries CurveVectorBundles
open ProjectiveLineSystems NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))}
  {A K : LineBundle X.left} {S : System (X := X) A} {n : ℕ}

private theorem degree_inequality {w r m b d s : ℕ} {a : ℝ}
    (hcod : r + n + 1 = m) (hw : 0 < w) (hd : 0 < d) (hl : n + 1 < -a)
    (hdeg : (r * (w : ℝ) - m) * d - a ≤ b) (hb : b ≤ s) :
    r * (w * d - 1) < s + m * (d - 1) := by
  have hpos : 1 ≤ w * d := Nat.mul_pos hw hd
  have h : (r : ℝ) * ((w : ℝ) * d - 1) < s + (m : ℝ) * (d - 1 : ℝ) := by
    linarith only [hdeg, hl, (show (r : ℝ) + n + 1 = m by exact_mod_cast hcod),
      (show (b : ℝ) ≤ s by exact_mod_cast hb)]
  rwa [← Nat.cast_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hpos, ← Nat.cast_sub hd,
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt] at h

private theorem NormalData.localEstimate {B : ConeEquations S} (D : NormalData B K n) :
    LocalEstimate B K n := by
  let _ := D.finite
  intro C hlen x hx d p hd hdeg hp he
  have hs := fun t ↦ B.holds _ _ (he t)
  obtain ⟨b, u, hb, hu, hy⟩ := hx D.L D.T
  apply few_of_frames D.homogeneous hp hs D.r
  · rw [Nat.sub_add_cancel (Nat.mul_pos D.positive hd),
      evaluated_normal D.positive hd D.homogeneous hp hs (D.columns _ _ (he 0))]
    exact D.rank _ _ (he 0)
  intro v a hv hi
  refine degree_inequality D.codim D.positive hd hlen ?_
    (plucker_bound v a (fun j ↦ (hv j).2) hi D.indices hu ?_)
  · rw [← hb, ← hdeg]
    exact D.degree C
  · exact fun t ↦ D.plucker _ _ _ (he t) (hy t)

/-- Over an algebraically closed field, normal presentations for `K` and `n` give an embedded
estimate for `K` and `n`. -/
private theorem NormalPresentations.estimate (h : NormalPresentations (X := X) K n) :
    EmbeddedEstimate (X := X) K n := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun G hG ↦ ?_⟩
  obtain ⟨S, B, ⟨D⟩⟩ := hL G hG
  exact ⟨S, B, D.localEstimate⟩

/-! ### The key statement of the chapter -/

/- Let `X` be a Noetherian scheme over an algebraically closed field that satisfies `Charts`, and
let `H` be ample. If `NormalPresentations K n` holds, then every curve of genus zero with positive
degree for `H` and `n + 1 < -K · C` has the degrees of a sum of at least two curves of genus zero
with positive degree for `H`. -/
theorem NormalPresentations.splits {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (.of k))} [IsNoetherian X.left] {K H : LineBundle X.left} {n : ℕ}
    (h : NormalPresentations (X := X) K n) (hH : IsAmpleLine H) (hc : Charts X) :
    Splits (X := X) K H n :=
  h.estimate.splitsDegree.splits hH hc

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.NormalVectors
