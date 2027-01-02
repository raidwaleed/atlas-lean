/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates

/-!
# 4. Finitely many classes in bounded degree

Let `H` be ample on a Noetherian scheme `X` over an algebraically closed field. The key statement
`finite_curveDegrees_le` says that the curves `C` that are `Parametrized` (chapter 3) and have
`H·C ≤ B` have only finitely many degree functions. It assumes `Charts X`: some line bundle `A` has
a system of sections in whose coordinates the coordinates of every globally generated line bundle
are locally given by polynomials. For nonempty projective schemes this is `projective_charts`
(chapter B).

No parameter space of curves is built. The argument is the following.

1. *Polynomials that find a degree* (chapter C). Consider a family of tuples of polynomials in one
   variable, each without common zero, whose values are given by polynomials in finitely many
   parameters, up to factors (`PolynomialEvaluation`). The latter polynomials may be chosen anew for
   each value of the variable and each member; for this member they give the exact values, for the
   others the factor may be zero. For each member `a` there is a polynomial in the parameters that
   does not vanish at `a` but vanishes at every member of smaller degree (`degree_test`). The reason
   is a system of linear equations. Let `d` be the degree at `a`, and ask for tuples of polynomials
   of degree less than `d` that are proportional to the given tuple at every point. At `a` only the
   zero tuple is a solution, at a member of smaller degree the tuple itself is one; and a system
   with only the zero solution is told from those with others by the nonvanishing of a determinant
   (`exists_polynomial_of_injective`).
2. *Few classes.* If any two members of a family with different values of some invariant can be told
   apart by two polynomials in the parameters, one nonzero at the first, the other at the second,
   and no member with both nonzero, then the invariant takes finitely many values
   (`finite_of_separation`). This is Hilbert's basis theorem, in the form of an induction over the
   polynomial conditions on the parameters.
3. *Application.* Fix the degrees for `H` and for `A` (`finite_fixed`). The parameters of a curve
   are the coefficients of its polynomials in the coordinates of `A`. If two curves have different
   degree for some `L`, then for suitable numbers `m` and `m'` there are globally generated line
   bundles with the degrees of `L + mH` and of `-L + m'H`; for one of them the first curve has
   larger degree, for the other the second, since both have the same degree for `H`. Step 1 for
   these two gives the polynomials that step 2 asks for: any other curve has smaller degree than the
   first curve for the one line bundle, or smaller degree than the second for the other, so that one
   of the two polynomials vanishes at it.
4. The degree for `A` is bounded by a multiple of the degree for `H`, and both are integers bounded
   from below. So there are finitely many cases of step 3.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.BoundedDegree

open CurveDegrees ProjectiveCoordinates PolynomialTuples

/-! ### Polynomial tests for degree profiles -/

section

open Module Matrix

variable {k σ α V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
variable [Finite σ]

/-- For finitely many parameters over a field, only finitely many profiles occur if any two
points with different profiles have disjoint polynomial nonvanishing neighbourhoods in the
parameter set. -/
private theorem finite_of_separation {γ : Type*} (x : α → σ → k) (d : α → γ)
    (sep : ∀ a b, d a ≠ d b → ∃ P Q : MvPolynomial σ k,
      MvPolynomial.eval (x a) P ≠ 0 ∧ MvPolynomial.eval (x b) Q ≠ 0 ∧
      ∀ c, MvPolynomial.eval (x c) P = 0 ∨ MvPolynomial.eval (x c) Q = 0) :
    (Set.range d).Finite := by
  classical
  let R := MvPolynomial σ k
  let Z := fun I : Ideal R ↦ {a | ∀ p ∈ I, MvPolynomial.eval (x a) p = 0}
  suffices ∀ I, (d '' Z I).Finite by
    exact (this ⊥).subset (by rintro _ ⟨a, rfl⟩; exact ⟨a, by simp [Z], rfl⟩)
  have wf : WellFounded (fun I J : Ideal R ↦ I > J) :=
    IsNoetherian.wf (inferInstance : IsNoetherian R R)
  intro I
  induction I using wf.induction with
  | h I ih =>
    by_cases he : ∀ a ∈ Z I, ∀ b ∈ Z I, d a = d b
    · exact Set.Subsingleton.finite (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact he a ha b hb)
    push Not at he
    obtain ⟨a, ha, b, hb, hab⟩ := he
    obtain ⟨P, Q, hp, hq, hpq⟩ := sep a b hab
    have step : ∀ z ∈ Z I, ∀ p : R, MvPolynomial.eval (x z) p ≠ 0 →
        (d '' {c ∈ Z I | MvPolynomial.eval (x c) p = 0}).Finite := by
      intro z hz p h
      have hi : I < I ⊔ Ideal.span {p} := lt_of_le_not_ge le_sup_left fun hle ↦
        h (hz p (hle (Ideal.mem_sup_right (Ideal.subset_span rfl))))
      apply (ih _ hi).subset
      rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
      have hl : I ⊔ Ideal.span {p} ≤ RingHom.ker (MvPolynomial.eval (x c)) :=
        sup_le (fun y hy ↦ hc y hy) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc'))
      exact ⟨c, fun y hy ↦ hl hy, rfl⟩
    apply ((step a ha P hp).union (step b hb Q hq)).subset
    rintro _ ⟨c, hc, rfl⟩
    rcases hpq c with h | h
    · exact Or.inl ⟨c, ⟨hc, h⟩, rfl⟩
    · exact Or.inr ⟨c, ⟨hc, h⟩, rfl⟩

end

/-! ### Numerical degrees of parametrized rational curves -/

section

open Polynomial _root_.CategoryTheory _root_.AlgebraicGeometry CoherentCurveLinearSeries
open CurveVectorBundles ProjectiveLineSystems NumericalCurveCones

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
variable {α : Type*} {m d : ℕ}

private def atPoint (d : ℕ) (t : k) (i : Fin m) : MvPolynomial (Fin m × Fin (d + 1)) k :=
  ∑ j : Fin (d + 1), MvPolynomial.X (i, j) * MvPolynomial.C (t ^ (j : ℕ))

private theorem eval_atPoint (u : α → Fin m → k[X]) (hu : ∀ a, Primitive (u a) d)
    (a : α) (t : k) (i : Fin m) :
    MvPolynomial.aeval (coordinates d u a) (atPoint d t i) = (u a i).eval t := by
  rw [MvPolynomial.aeval_eq_eval, atPoint, map_sum,
    eval_eq_sum_range' (Nat.lt_succ_of_le ((hu a).bound i)), ← Fin.sum_univ_eq_sum_range]
  simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, coordinates]

private theorem polynomialEvaluation_coordinates {A L : LineBundle X.left} (S : System (X := X) A)
    (T : System (X := X) L) (h : ChartLaw S T) (p : α → k → X.left)
    (u : α → Fin S.size → k[X]) (hu : ∀ a, Primitive (u a) d)
    (v : α → Fin T.size → k[X])
    (hs : ∀ a t, Evaluates S (p a t) (fun i ↦ (u a i).eval t))
    (ht : ∀ a t, Evaluates T (p a t) (fun i ↦ (v a i).eval t)) :
    PolynomialEvaluation (coordinates d u) v := by
  intro a t
  obtain ⟨f, hf, hf'⟩ := h _ _ _ (hs a t) (ht a t)
  let g := fun i ↦ MvPolynomial.bind₁ (atPoint d t) (f i)
  have hg : ∀ b i, MvPolynomial.eval (coordinates d u b) (g i) =
      MvPolynomial.eval (fun j ↦ (u b j).eval t) (f i) := by
    intro b i
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    simp only [eval_atPoint u hu, MvPolynomial.aeval_eq_eval]
  refine ⟨g, fun i ↦ (hg a i).trans (hf i), fun b ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf' _ _ _ (hs b t) (ht b t)
  exact ⟨c, fun i ↦ (hg b i).trans (hc i)⟩

variable [IsAlgClosed k] [IsNoetherian X.left] (H : LineBundle X.left)
  (hH : IsAmpleLine H)

omit [IsAlgClosed k] in
include hH in
private theorem negative_twist (L : LineBundle X.left) :
    ∃ N : LineBundle X.left, GloballyGenerated N.val ∧ ∃ m : ℕ, ∀ C : Curve X,
      curveDegrees C N = -curveDegrees C L + m * curveDegrees C H := by
  obtain ⟨I⟩ := nonempty_inverseLine L
  obtain ⟨m, hm, -⟩ := exists_twist H hH I.inverse
  refine ⟨tensorLine I.inverse (powerLine H m), hm, m, fun C ↦ ?_⟩
  rw [curveDegrees_tensor, curveDegrees_inverse C L I,
    curveDegrees_power]

omit [IsAlgClosed k] in
include hH in
private theorem positive_twist (L : LineBundle X.left) :
    ∃ N : LineBundle X.left, GloballyGenerated N.val ∧ ∃ m : ℕ, ∀ C : Curve X,
      curveDegrees C N = curveDegrees C L + m * curveDegrees C H := by
  obtain ⟨m, hm, -⟩ := exists_twist H hH L
  refine ⟨tensorLine L (powerLine H m), hm, m, fun C ↦ ?_⟩
  rw [curveDegrees_tensor, curveDegrees_power]

include hH in
/-- Let `A` be a line bundle with a system as in `Charts`. Parametrized curves that all have the
same degree for an ample line bundle `H` and the same degree for `A` have only finitely many
numerical classes. -/
private theorem finite_fixed (A : LineBundle X.left) (S : System (X := X) A)
    (hS : ∀ L : LineBundle X.left, GloballyGenerated L.val →
      ∃ T : System (X := X) L, ChartLaw S T) (C : α → Curve X)
    (hc : ∀ a, Parametrized (C a)) (hdeg : ∀ a b, curveDegrees (C a) H = curveDegrees (C b) H)
    (hA : ∀ a b, curveDegrees (C a) A = curveDegrees (C b) A) :
    (Set.range fun a ↦ curveDegrees (C a)).Finite := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h => exact Set.finite_range _
  | inr h =>
    let a₀ := Classical.arbitrary α
    choose p hp using hc
    choose d u hd hu hval using fun a ↦ hp a _ S
    have hd' : ∀ a, Primitive (u a) (d a₀) := by
      intro a
      have he : (d a : ℝ) = d a₀ := by rw [← hd, ← hd, hA a a₀]
      rw [← (Nat.cast_injective (R := ℝ) he)]
      exact hu a
    let x := coordinates (d a₀) u
    have ht : ∀ L : LineBundle X.left, GloballyGenerated L.val → ∀ a,
        ∃ P : MvPolynomial (Fin S.size × Fin (d a₀ + 1)) k,
          MvPolynomial.eval (x a) P ≠ 0 ∧ ∀ b,
            curveDegrees (C b) L < curveDegrees (C a) L → MvPolynomial.eval (x b) P = 0 := by
      intro L hL a
      obtain ⟨T, hT⟩ := hS L hL
      choose e v he hv hev using fun b ↦ hp b L T
      have hcoord := polynomialEvaluation_coordinates S T hT (fun b t ↦ (C b).map.left (p b t)) u
        hd' v hval hev
      obtain ⟨P, hP, hP'⟩ := degree_test x v e hv hcoord a
      refine ⟨P, hP, fun b h ↦ hP' b ?_⟩
      rw [he, he] at h
      exact_mod_cast h
    have sep : ∀ a b L, curveDegrees (C b) L < curveDegrees (C a) L →
        ∃ P Q : MvPolynomial (Fin S.size × Fin (d a₀ + 1)) k,
          MvPolynomial.eval (x a) P ≠ 0 ∧ MvPolynomial.eval (x b) Q ≠ 0 ∧
          ∀ c, MvPolynomial.eval (x c) P = 0 ∨ MvPolynomial.eval (x c) Q = 0 := by
      intro a b L hlt
      obtain ⟨M, hM, m, hm⟩ := positive_twist (X := X) H hH L
      obtain ⟨N, hN, n, hn⟩ := negative_twist (X := X) H hH L
      obtain ⟨P, hp, hp'⟩ := ht M hM a
      obtain ⟨Q, hq, hq'⟩ := ht N hN b
      refine ⟨P, Q, hp, hq, fun c ↦ ?_⟩
      rcases lt_or_ge (curveDegrees (C c) L) (curveDegrees (C a) L) with h | h
      · exact Or.inl (hp' c (by rw [hm, hm, hdeg c a]; linarith))
      · exact Or.inr (hq' c (by rw [hn, hn, hdeg c b]; linarith))
    apply finite_of_separation x
    intro a b hab
    obtain ⟨L, hL⟩ := Function.ne_iff.mp hab
    rcases lt_or_gt_of_ne hL with h | h
    · obtain ⟨Q, P, hq, hp, he⟩ := sep b a L h
      exact ⟨P, Q, hp, hq, fun c ↦ (he c).symm⟩
    · exact sep a b L h

include hH in
/- On a Noetherian scheme admitting `Charts` over an algebraically closed field, parametrized
curves of bounded degree against an ample line bundle have only finitely many numerical degree
profiles. -/
theorem finite_curveDegrees_le (charts : Charts X) (B : ℝ) :
    {e | ∃ C : Curve X, Parametrized C ∧ curveDegrees C H ≤ B ∧ curveDegrees C = e}.Finite := by
  obtain ⟨A, S, hS⟩ := charts
  let F := fun d a : ℤ ↦ {C : Curve X // Parametrized C ∧ curveDegrees C H = d ∧
    curveDegrees C A = a}
  let D := fun d a : ℤ ↦ Set.range (fun C : F d a ↦ curveDegrees C.val)
  have hf : ∀ d a, (D d a).Finite := fun d a ↦ finite_fixed H hH A S hS (fun C : F d a ↦ C.val)
    (fun C ↦ C.property.1) (fun C E ↦ C.property.2.1.trans E.property.2.1.symm)
    (fun C E ↦ C.property.2.2.trans E.property.2.2.symm)
  obtain ⟨N, hN, hn⟩ := (exists_abs_curveDegrees_le H hH).2 A
  apply ((Set.finite_Icc (0 : ℤ) ⌊B⌋).biUnion (fun d _ ↦
    (Set.finite_Icc (-⌊N * B⌋) ⌊N * B⌋).biUnion fun a _ ↦ hf d a)).subset
  rintro _ ⟨C, hC, hB, rfl⟩
  obtain ⟨d, hd⟩ := integral_degree C H
  obtain ⟨a, ha⟩ := integral_degree C A
  have had := (hn C).trans (mul_le_mul_of_nonneg_left hB hN)
  rw [ha] at had
  have hlow : -a ≤ ⌊N * B⌋ := Int.le_floor.mpr (by
    rw [Int.cast_neg]; exact (neg_le_abs _).trans had)
  have hd0 := (exists_abs_curveDegrees_le H hH).1 C
  rw [hd] at hd0 hB
  refine Set.mem_iUnion₂.mpr ⟨d, ⟨by exact_mod_cast hd0, Int.le_floor.mpr hB⟩, ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨a, ⟨by omega, Int.le_floor.mpr ((le_abs_self _).trans had)⟩, ?_⟩
  exact ⟨⟨C, hC, hd, ha⟩, rfl⟩

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.BoundedDegree
