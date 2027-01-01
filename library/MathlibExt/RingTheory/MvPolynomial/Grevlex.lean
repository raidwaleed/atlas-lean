/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import MathlibExt.Algebra.LinearDeterminantalSquarefreeInitialOWR824Problem003
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# The graded reverse lexicographic monomial order

The graded reverse lexicographic (grevlex) order on exponent vectors compares total degree first
and breaks ties at the rightmost coordinate where two vectors differ, the vector with the smaller
entry there being larger. For homogeneous polynomials, its leading monomials detect divisibility
by the last variable, and if the last variable is a non-zerodivisor modulo a homogeneous ideal, it
is also one modulo the initial ideal.
-/

noncomputable section

namespace MathlibExt.RingTheory.MvPolynomial.Grevlex

open _root_.MvPolynomial
open MathlibExt.Algebra.LinearDeterminantalSquarefreeInitialOWR824Problem003Wanted (initialIdeal)
open scoped MonomialOrder

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

universe v

variable {n : ℕ}

/-- An exponent vector `α` as its total degree followed by its entries, both the coordinates and
the values of the entries in reverse order. Comparing these keys lexicographically compares the
total degrees first, then the entries from the last coordinate down, a smaller entry being larger.
-/
private def key (n : ℕ) : (Fin n →₀ ℕ) →+ ℕ ×ₗ Lex ((Fin n)ᵒᵈ → ℕᵒᵈ) where
  toFun α := toLex (α.degree, toLex fun i ↦ OrderDual.toDual (α (OrderDual.ofDual i)))
  map_zero' := by rw [map_zero]; rfl
  map_add' α β := by rw [map_add]; rfl

/-- The comparison of keys is the graded reverse lexicographic relation: smaller total degree, or
equal total degree and a larger entry at the last coordinate where the two vectors differ. -/
private theorem key_lt_key (α β : Fin n →₀ ℕ) : key n α < key n β ↔
    α.degree < β.degree ∨
      (α.degree = β.degree ∧ ∃ j : Fin n, β j < α j ∧ ∀ r, j < r → α r = β r) := by
  refine Prod.Lex.toLex_lt_toLex.trans (or_congr_right (and_congr_right fun _ ↦ ?_))
  exact exists_congr fun _ ↦ and_comm

private theorem key_injective : Function.Injective (key n) := fun _ _ h ↦
  Finsupp.ext fun i ↦ congrFun (congrArg (fun z ↦ (ofLex z).2) h) (OrderDual.toDual i)

/-- The keys are well-ordered: only finitely many exponent vectors have a given total degree. -/
private theorem wellFoundedLT_mrange_key : WellFoundedLT (AddMonoidHom.mrange (key n)) :=
  Set.wellFoundedOn_range.mpr <| wellFounded_lt.onFun.prod_lex_of_wellFoundedOn_fiber fun d ↦
    Set.wellFoundedOn_image.mp ((Finsupp.finite_of_degree_eq d).image _).wellFoundedOn

private theorem key_mono : Monotone (key n) := by
  intro α β h
  obtain ⟨γ, rfl⟩ := le_iff_exists_add.mp h
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [add_zero]
  · refine ((key_lt_key _ _).mpr (.inl ?_)).le
    rw [map_add]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (Finsupp.degree_eq_zero_iff γ |>.not.mpr hγ))

/-- The graded reverse lexicographic order on exponent vectors of length `n`, by comparing keys. -/
private def order (n : ℕ) : MonomialOrder.{0, v} (Fin n) where
  syn := ULift.{v} (AddMonoidHom.mrange (key n))
  isOrderedAddMonoid_syn :=
    { add_le_add_left := fun _ _ h c ↦ by
        rw [← ULift.down_le] at h ⊢
        exact add_le_add_left h c.down }
  toSyn := (AddEquiv.ofBijective (key n).mrangeRestrict
    ⟨fun _ _ h ↦ key_injective (congrArg Subtype.val h), (key n).mrangeRestrict_surjective⟩).trans
      AddEquiv.ulift.symm
  toSyn_monotone := fun _ _ h ↦ key_mono h
  wellFoundedLT_syn := have := wellFoundedLT_mrange_key (n := n); inferInstance

private theorem order_lt_iff (α β : Fin n →₀ ℕ) : α ≺[order.{v} n] β ↔
    α.degree < β.degree ∨
      (α.degree = β.degree ∧ ∃ j : Fin n, β j < α j ∧ ∀ r, j < r → α r = β r) :=
  key_lt_key α β

section LastVariable

variable {k : Type*} [Field k]

/-- For a nonzero homogeneous polynomial, the variable of the last index `i` divides the leading
monomial if and only if it divides every term. -/
private theorem X_dvd_leadingMonomial_iff {i : Fin n} (hi : ∀ r, r ≤ i)
    {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) (h0 : f ≠ 0) :
    (X i : MvPolynomial (Fin n) k) ∣ monomial ((order.{v} n).degree f) 1 ↔
      ∀ e ∈ f.support, (X i : MvPolynomial (Fin n) k) ∣ monomial e (f.coeff e) := by
  have hd : (order.{v} n).degree f ∈ f.support := (order n).degree_mem_support h0
  simp only [X_dvd_monomial, one_ne_zero, false_or]
  refine ⟨fun h e he ↦ .inr fun hei ↦ ?_, fun h ↦ (h _ hd).resolve_left (mem_support_iff.mp hd)⟩
  refine ((order.{v} n).le_degree he).not_gt ((order_lt_iff _ _).mpr (.inr ⟨?_, i, ?_, ?_⟩))
  · rw [Finsupp.degree_eq_weight_one]
    exact (hf (mem_support_iff.mp hd)).trans (hf (mem_support_iff.mp he)).symm
  · rw [hei]
    exact Nat.pos_of_ne_zero h
  · exact fun r hr ↦ ((hi r).not_gt hr).elim

/-- For any monomial order, a nonzero polynomial has the same leading exponent as its homogeneous
component in the total degree of that exponent, and this component is nonzero. -/
private theorem degree_homogeneousComponent {σ : Type*} (m : MonomialOrder σ)
    {f : MvPolynomial σ k} (h0 : f ≠ 0) :
    homogeneousComponent (m.degree f).degree f ≠ 0 ∧
      m.degree (homogeneousComponent (m.degree f).degree f) = m.degree f := by
  have hc : m.degree f ∈ (homogeneousComponent (m.degree f).degree f).support := by
    rw [mem_support_iff, coeff_homogeneousComponent, ite_eq_left rfl]
    exact m.coeff_degree_ne_zero_iff.mpr h0
  refine ⟨fun h ↦ by simp [h] at hc, m.toSyn.injective (le_antisymm ?_ (m.le_degree hc))⟩
  refine m.degree_le_degree_of_support_subset fun e he ↦ ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at he
  exact mem_support_iff.mpr fun h ↦ he (by rw [h, ite_self])

/-- If the variable of the last index `i` is a non-zerodivisor modulo a homogeneous ideal, it is
one modulo the initial ideal. -/
private theorem isSMulRegular_initialIdeal {i : Fin n} (hi : ∀ r, r ≤ i)
    {I : Ideal (MvPolynomial (Fin n) k)} (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (h : IsSMulRegular (MvPolynomial (Fin n) k ⧸ I) (X i : MvPolynomial (Fin n) k)) :
    IsSMulRegular (MvPolynomial (Fin n) k ⧸ initialIdeal (order.{v} n) I)
      (X i : MvPolynomial (Fin n) k) := by
  have hJ : initialIdeal (order.{v} n) I = Ideal.span ((fun s ↦ monomial s (1 : k)) ''
      ((order.{v} n).degree '' {f | f ∈ I ∧ f ≠ 0})) := by
    rw [Set.image_image]
    rfl
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, hJ]
  intro g hg
  rw [mem_ideal_span_monomial_image] at hg ⊢
  intro e he
  have he' : Finsupp.single i 1 + e ∈ ((X i : MvPolynomial (Fin n) k) • g).support := by
    rw [smul_eq_mul, mem_support_iff, coeff_X_mul]
    exact mem_support_iff.mp he
  obtain ⟨_, ⟨f, ⟨hf, h0⟩, rfl⟩, hle⟩ := hg _ he'
  by_cases hfi : (order.{v} n).degree f i = 0
  · refine ⟨_, ⟨f, ⟨hf, h0⟩, rfl⟩, fun r ↦ ?_⟩
    rcases eq_or_ne r i with rfl | hr
    · exact hfi.trans_le (Nat.zero_le _)
    · simpa [Finsupp.single_eq_of_ne hr] using hle r
  · obtain ⟨hc, hd⟩ := degree_homogeneousComponent (order.{v} n) h0
    have hX : X i ∣ homogeneousComponent ((order.{v} n).degree f).degree f := by
      rw [← support_sum_monomial_coeff (homogeneousComponent _ f)]
      refine Finset.dvd_sum ((X_dvd_leadingMonomial_iff.{v} hi
        (homogeneousComponent_isHomogeneous _ f) hc).mp ?_)
      rw [hd, X_dvd_monomial]
      exact .inr hfi
    obtain ⟨p, hp⟩ := hX
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hc (hp.trans (mul_zero _))
    have hpI : p ∈ I := mem_of_isSMulRegular_quotient_of_smul_mem h <| by
      rw [smul_eq_mul, ← hp]
      exact homogeneousComponent_mem_of_mem hI hf _
    refine ⟨_, ⟨p, ⟨hpI, hp0⟩, rfl⟩, ?_⟩
    rw [← hd, hp, MonomialOrder.degree_mul (X_ne_zero i) hp0, MonomialOrder.degree_X] at hle
    exact le_of_add_le_add_left hle

end LastVariable

/-- **Graded reverse lexicographic monomial order.** Let `k` be a field and `n ≥ 1`, and order the
variables of `k[x_1, …, x_n]` as `x_1 > x_2 > ⋯ > x_n`; here they are indexed by `Fin n`, so
`X i` is `x_{i+1}` and the last variable `x_n` is `X ⟨n - 1, _⟩`. For exponent vectors
`α, β ∈ ℕ^n` (`Fin n →₀ ℕ`) with total degrees `|α| = ∑ α_i` and `|β|` (`Finsupp.degree`), the
graded reverse lexicographic order puts `α ≺ β` when `|α| < |β|`, or `|α| = |β|` and there is an
index `j` with `α_j > β_j` and `α_r = β_r` for all `r > j`, that is, the rightmost nonzero entry of
`β - α` is negative. It compares total degree first, so it is degree-compatible.

The definition gives a monomial order `m` on `ℕ^n`, a well-order extending the componentwise order
and compatible with addition (Mathlib's `MonomialOrder`), whose strict order `α ≺[m] β` is this
relation, and asserts two properties.
* For every nonzero homogeneous `f ∈ k[x_1, …, x_n]`, the leading monomial `x^{deg_m f}` of `f`
  (`m.degree f`) is divisible by `x_n` if and only if every term of `f` is divisible by `x_n`. The
  leading monomial is defined only for nonzero `f`: Mathlib's `MonomialOrder.degree` takes the
  value `0` at `f = 0`, where the left side fails and the right side holds vacuously.
* For every homogeneous ideal `I` of `k[x_1, …, x_n]`, homogeneous for the standard grading, if
  `x_n` is a non-zerodivisor on `k[x_1, …, x_n]/I` (`IsSMulRegular`), then `x_n` is a
  non-zerodivisor on `k[x_1, …, x_n]/in_m(I)`, where the initial ideal `in_m(I)` is generated by
  the leading monomials of the nonzero elements of `I` (`initialIdeal`).

Sources: P. A. Parrilo, *Algebraic Techniques and Semidefinite Optimization*, MIT OpenCourseWare
6.972 (Spring 2006), Lecture 14, §1, p. 1, for the degree-first order; D. Bayer and M. Stillman,
*A criterion for detecting m-regularity*, Invent. Math. 87 (1987), 1–11,
<https://doi.org/10.1007/BF01389151>, §2, Definition (2.1)(a) and p. 7 for the equal-degree
comparison and last-variable divisibility, and Lemma (2.2)(b) with `i = n` for the last-variable
criterion. The paper assumes an infinite coefficient field. That paper does not prove the
arbitrary-field formulation of the criterion stated here. For the order,
[D. A. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
2015 (Chapter 2, §2, Definition 6)][cox2015ideals] (not read; unverified); for the order and the
last-variable properties of homogeneous polynomials and ideals, [D. Eisenbud, *Commutative
Algebra with a View Toward Algebraic Geometry*, Graduate Texts in Mathematics 150, Springer, 1995
(§15.2 and Proposition 15.12)][eisenbud1995commutative] (not read; unverified). -/
public def grevlex (k : Type*) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    let xn : Fin n := ⟨n - 1, Nat.sub_one_lt (by omega)⟩
    { m : MonomialOrder (Fin n) //
      (∀ α β : Fin n →₀ ℕ, α ≺[m] β ↔
        α.degree < β.degree ∨
          (α.degree = β.degree ∧ ∃ j : Fin n, β j < α j ∧ ∀ r, j < r → α r = β r)) ∧
      (∀ (f : MvPolynomial (Fin n) k) (d : ℕ), f.IsHomogeneous d → f ≠ 0 →
        ((X xn : MvPolynomial (Fin n) k) ∣ monomial (m.degree f) 1 ↔
          ∀ e ∈ f.support, (X xn : MvPolynomial (Fin n) k) ∣ monomial e (f.coeff e))) ∧
      ∀ I : Ideal (MvPolynomial (Fin n) k), I.IsHomogeneous (homogeneousSubmodule (Fin n) k) →
        IsSMulRegular (MvPolynomial (Fin n) k ⧸ I) (X xn : MvPolynomial (Fin n) k) →
          IsSMulRegular (MvPolynomial (Fin n) k ⧸ initialIdeal m I)
            (X xn : MvPolynomial (Fin n) k) } := by
  have hi (r : Fin n) : r ≤ ⟨n - 1, Nat.sub_one_lt (by omega)⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt)
  refine ⟨order n, fun α β ↦ ?_, fun _ _ ↦ X_dvd_leadingMonomial_iff hi,
    fun _ ↦ isSMulRegular_initialIdeal hi⟩
  rw [order_lt_iff]

end MathlibExt.RingTheory.MvPolynomial.Grevlex
