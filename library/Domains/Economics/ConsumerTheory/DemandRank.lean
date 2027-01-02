/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-! # Engel-curve rank and common income factors

At each price the coordinate functions of income span a space of dimension at most the
number of goods. The functions spanning these spaces need not be the same at all prices.
-/

@[expose] public section

noncomputable section

namespace Economics.DemandRank

open Set

/-- Prices of `n` goods with every coordinate strictly positive. -/
abbrev Price (n : ℕ) := {p : Fin n → ℝ // ∀ i, 0 < p i}

/-- A demand system for at least two goods, defined at every positive price vector on a
common nonempty open interval of positive incomes. Budget exhaustion is not assumed. -/
structure System (n : ℕ) where
  /-- There are at least two goods. -/
  goods : 2 ≤ n
  /-- The domain of household incomes. -/
  income : Set ℝ
  /-- Some income is admissible. -/
  nonempty : income.Nonempty
  /-- Every admissible income is positive. -/
  pos : income ⊆ Ioi 0
  /-- The income domain is an interval. -/
  interval : income.OrdConnected
  /-- The income interval is open. -/
  isOpen : IsOpen income
  /-- Quantities demanded at the given prices and income. -/
  demand : Price n → income → Fin n → ℝ

namespace System

variable {n : ℕ} (D : System n)

/-- The Engel curve of good `i` at prices `p`, as a function of income. -/
def engel (p : Price n) (i : Fin n) : D.income → ℝ := fun m => D.demand p m i

/-- Dimension of the real span of the `n` Engel curves at one price vector. -/
def atPrice (p : Price n) : ℕ := (range (D.engel p)).finrank ℝ

/-- Supremum of the fixed-price dimensions over `P`. Restricting prices does not restrict
the income interval. For a nonempty `P` the supremum is attained; for the empty set it is zero. -/
def rankOn (P : Set (Price n)) : ℕ := sSup (D.atPrice '' P)

/-- The rank of a demand system is the maximum, over all strictly positive price vectors,
of the dimension of the span of its coordinate functions of income at those prices.

Source: Gorman (1981), *Some Engel curves*, in Essays in the Theory and Measurement of
Consumer Behaviour, Cambridge University Press,
<https://doi.org/10.1017/cbo9780511984082.003> (not read; unverified) -/
def rank : ℕ := D.rankOn univ

/-- On any nonempty price domain, some price attains the rank there, every fixed-price
dimension there is at most that rank, and the rank is at most the number of goods. -/
theorem rankOn_spec {P : Set (Price n)} (hP : P.Nonempty) :
    (∃ p ∈ P, D.atPrice p = D.rankOn P) ∧ (∀ p ∈ P, D.atPrice p ≤ D.rankOn P) ∧
      D.rankOn P ≤ n := by
  have bound : D.atPrice '' P ⊆ Iic n := by
    rintro _ ⟨p, _, rfl⟩
    simpa only [mem_Iic, atPrice, Fintype.card_fin] using
      (finrank_range_le_card (R := ℝ) (D.engel p))
  have h := (hP.image D.atPrice).isGreatest_csSup ((finite_Iic n).subset bound)
  exact ⟨h.1, fun p hp => h.2 (mem_image_of_mem _ hp), bound h.1⟩

/-- The rank is attained at a positive price vector, bounds every fixed-price dimension
and is at most the number of goods. This is `rankOn_spec` for the full price domain. -/
theorem rank_spec :
    (∃ p, D.atPrice p = D.rank) ∧ (∀ p, D.atPrice p ≤ D.rank) ∧ D.rank ≤ n := by
  obtain ⟨⟨p, _, hp⟩, h, hn⟩ := D.rankOn_spec
    (show (univ : Set (Price n)).Nonempty from ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, mem_univ _⟩)
  exact ⟨⟨p, hp⟩, fun q => h q (mem_univ _), hn⟩

/-- Rank at most `r` is equivalent to a representation of the demand vector by `r` vectors
and `r` real functions of income at each price. Both families may depend on the price.
This includes `r = 0`, when the sum is empty. -/
theorem rank_le_iff (r : ℕ) :
    D.rank ≤ r ↔ ∀ p : Price n, ∃ (a : Fin r → Fin n → ℝ) (g : Fin r → D.income → ℝ),
      ∀ m, D.demand p m = ∑ k, g k m • a k := by
  constructor
  · intro h p
    have le := (D.rank_spec.2.1 p).trans h
    have := Module.Finite.span_of_finite ℝ (finite_range (D.engel p))
    obtain ⟨b, _, hb, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range (D.engel p))
    -- Pad this price's basis with zeros. Different prices may need different bases.
    let e := Fin.castLEEmb le
    let g : Fin r → D.income → ℝ := Function.extend e b 0
    have incl : Submodule.span ℝ (range (D.engel p)) ≤ Submodule.span ℝ (range g) := by
      rw [← hb]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, e.injective.extend_apply b 0 j⟩
    have coord (i : Fin n) : ∃ c : Fin r → ℝ, ∑ k, c k • g k = D.engel p i :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp
        (incl (Submodule.subset_span (mem_range_self i)))
    choose c hc using coord
    refine ⟨fun k i => c i k, g, fun m => ?_⟩
    funext i
    simpa only [engel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      (congrFun (hc i) m).symm
  · intro h
    obtain ⟨p, hp⟩ := D.rank_spec.1
    obtain ⟨a, g, hg⟩ := h p
    have := Module.Finite.span_of_finite ℝ (finite_range g)
    have incl : Submodule.span ℝ (range (D.engel p)) ≤ Submodule.span ℝ (range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun k => a k i, ?_⟩
      funext m
      simpa only [engel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
        (congrFun (hg m) i).symm
    rw [← hp]
    exact (Submodule.finrank_mono incl).trans
      ((finrank_range_le_card (R := ℝ) g).trans_eq (Fintype.card_fin r))

/-- A Gorman representation with `K` income functions uses the same `φ` at every price.
The coefficients depend on prices and the represented quantities are expenditures `pᵢ xᵢ`.

Source: Gorman (1981), *Some Engel curves*, in Essays in the Theory and Measurement of
Consumer Behaviour, Cambridge University Press,
<https://doi.org/10.1017/cbo9780511984082.003> (not read; unverified) -/
def Gorman (K : ℕ) : Prop :=
  ∃ (φ : Fin K → D.income → ℝ) (a : Price n → Fin n → Fin K → ℝ),
    ∀ p m i, p.val i * D.demand p m i = ∑ k, a p i k * φ k m

/-- The number of price-independent income functions in any Gorman representation of the
system bounds its rank from above. -/
theorem gorman_rank_le {K : ℕ} (h : D.Gorman K) : D.rank ≤ K := by
  obtain ⟨φ, a, ha⟩ := h
  apply (D.rank_le_iff K).mpr
  intro p
  refine ⟨fun k i => (p.val i)⁻¹ * a p i k, φ, fun m => ?_⟩
  funext i
  calc
    D.demand p m i = (p.val i)⁻¹ * (p.val i * D.demand p m i) :=
      (inv_mul_cancel_left₀ (p.property i).ne' _).symm
    _ = _ := by
      rw [ha, Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- For a Gorman representation and any finite list of household incomes at common prices,
aggregate demand for good `i` depends on incomes only through the `K` sums of the functions
`φ k`. The same statistics work for all goods and prices, including for no households.

Source: Muellbauer (1975), *Aggregation, income distribution and consumer demand*, Review of
Economic Studies 42, <https://doi.org/10.2307/2296792> (not read; unverified) -/
theorem aggregate {K : ℕ} (φ : Fin K → D.income → ℝ) (a : Price n → Fin n → Fin K → ℝ)
    (h : ∀ p m i, p.val i * D.demand p m i = ∑ k, a p i k * φ k m)
    {H : ℕ} (m : Fin H → D.income) (p : Price n) (i : Fin n) :
    (∑ l, D.demand p (m l) i) = (p.val i)⁻¹ * ∑ k, a p i k * ∑ l, φ k (m l) := by
  apply mul_left_cancel₀ (p.property i).ne'
  rw [mul_inv_cancel_left₀ (p.property i).ne', Finset.mul_sum]
  simp_rw [h p _ i]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- In Gorman form there are `K` income statistics that work simultaneously at all prices:
two lists of household incomes with matching statistics give identical aggregate demand vectors.
This follows from `aggregate` applied to the two lists. -/
theorem common_statistics {K : ℕ} (h : D.Gorman K) :
    ∃ φ : Fin K → D.income → ℝ, ∀ {H H' : ℕ} (m : Fin H → D.income) (m' : Fin H' → D.income),
      (∀ k, ∑ l, φ k (m l) = ∑ l, φ k (m' l)) →
      ∀ p, ∑ l, D.demand p (m l) = ∑ l, D.demand p (m' l) := by
  obtain ⟨φ, a, ha⟩ := h
  refine ⟨φ, ?_⟩
  intro H H' m m' he p
  funext i
  rw [Finset.sum_apply, Finset.sum_apply, D.aggregate φ a ha, D.aggregate φ a ha]
  simp_rw [he]

/-- If demand exhausts the budget at all prices and incomes and has rank one, it is
proportional to income. The proportional bundle depends only on prices and costs one. -/
theorem rank_one_walras (walras : ∀ p m, p.val ⬝ᵥ D.demand p m = m.val) (hr : D.rank = 1) :
    ∃ b : Price n → Fin n → ℝ, (∀ p m, D.demand p m = m.val • b p) ∧
      ∀ p, p.val ⬝ᵥ b p = 1 := by
  obtain ⟨m₀, hm₀⟩ := D.nonempty
  have line (p : Price n) : ∃ v : Fin n → ℝ, (∀ m, D.demand p m = m.val • v) ∧
      p.val ⬝ᵥ v = 1 := by
    obtain ⟨a, g, hg⟩ := (D.rank_le_iff 1).mp hr.le p
    have hx (m : D.income) : D.demand p m = g 0 m • a 0 := by
      rw [hg m, Fin.sum_univ_one]
    let d := p.val ⬝ᵥ a 0
    have budget (m : D.income) : g 0 m * d = m.val := by
      simpa only [hx, dotProduct_smul, smul_eq_mul] using walras p m
    have hd : d ≠ 0 := by
      intro he
      have hz := budget ⟨m₀, hm₀⟩
      rw [he, mul_zero] at hz
      exact (show 0 < m₀ from D.pos hm₀).ne hz
    refine ⟨d⁻¹ • a 0, fun m => ?_, ?_⟩
    · rw [hx, smul_smul, ← budget m, mul_inv_cancel_right₀ hd]
    · rw [dotProduct_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hd
  choose b hb using line
  exact ⟨b, fun p => (hb p).1, fun p => (hb p).2⟩

/-- With two goods, the rank can be one while the least number of common income functions
in a Gorman representation is two. No budget condition is imposed on this example. -/
theorem exists_rank_one_least_gorman_two :
    ∃ D : System 2, D.rank = 1 ∧ IsLeast {K | D.Gorman K} 2 := by
  let D : System 2 := {
    goods := le_rfl
    income := Ioi 0
    nonempty := ⟨1, zero_lt_one⟩
    pos := Subset.rfl
    interval := ordConnected_Ioi
    isOpen := isOpen_Ioi
    demand := fun p m _ => 1 + p.val 0 * m.val }
  let s : D.income := ⟨1, zero_lt_one⟩
  let t : D.income := ⟨2, zero_lt_two⟩
  have hr : D.rank = 1 := by
    obtain ⟨p, hp⟩ := D.rank_spec.1
    rw [← hp]
    let f : D.income → ℝ := fun m => 1 + p.val 0 * m.val
    have hf : f ≠ 0 := by
      intro h
      have he : 1 + p.val 0 * 1 = 0 := congrFun h s
      exact (add_pos zero_lt_one (mul_pos (p.property 0) zero_lt_one)).ne' he
    change Module.finrank ℝ (Submodule.span ℝ (range fun _ : Fin 2 => f)) = 1
    rw [range_const]
    exact finrank_span_singleton hf
  refine ⟨D, hr, ?_, ?_⟩
  · refine ⟨![fun _ => 1, fun m => m.val], fun p i => ![p.val i, p.val i * p.val 0], ?_⟩
    intro p m i
    rw [Fin.sum_univ_two]
    change p.val i * (1 + p.val 0 * m.val) = p.val i * 1 + p.val i * p.val 0 * m.val
    ring
  · intro K hK
    have le := D.gorman_rank_le hK
    by_contra h
    have : K = 1 := by omega
    subst K
    obtain ⟨φ, a, ha⟩ := hK
    let p : Price 2 := ⟨fun _ => 1, fun _ => zero_lt_one⟩
    let q : Price 2 := ⟨fun _ => 2, fun _ => zero_lt_two⟩
    have entry (r : Price 2) (m : D.income) :
        r.val 0 * (1 + r.val 0 * m.val) = a r 0 0 * φ 0 m := by
      simpa only [Fin.sum_univ_one] using ha r m 0
    -- A common factor forces this two-price, two-income minor to vanish.
    have cross : (a p 0 0 * φ 0 s) * (a q 0 0 * φ 0 t) =
        (a p 0 0 * φ 0 t) * (a q 0 0 * φ 0 s) := by ring
    rw [← entry, ← entry, ← entry, ← entry] at cross
    norm_num [p, q, s, t] at cross

end System

end Economics.DemandRank

end
