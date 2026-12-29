/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.KrullDimension
public import MathlibExt.Order.IncidenceAlgebra.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Preorder.Finite

/-!
# Rota's sign theorem for upper semimodular lattices

Comparing coheights across a diamond shows that coheight drops by one along every cover.
Since height plus coheight is constant, height rises by one. In a nontrivial interval,
the dual of Weisner's theorem at an atom expresses the Möbius number as a negative sum
over certain coatoms. The rank sign thus turns this recurrence into a sum of nonnegative
terms.
-/

open Finset IncidenceAlgebra Order OrderDual

namespace MathlibExt.Order.IncidenceAlgebra.Lattice

private lemma height_ne_top {α : Type*} [PartialOrder α] [Finite α] (x : α) : height x ≠ ⊤ := by
  let := Fintype.ofFinite α
  intro h
  obtain ⟨p, _, hp⟩ := height_eq_top_iff.mp h (Fintype.card α)
  have hcard := Fintype.card_le_of_injective _ p.strictMono.injective
  rw [Fintype.card_fin, hp] at hcard
  exact Nat.not_succ_le_self _ hcard

variable {L : Type*} [Lattice L] [Finite L]

section Rank

variable [IsUpperModularLattice L]

-- Distinct covers of x are both covered by their join, so the induction hypothesis
-- gives them the same coheight.
private lemma coheight_step {x y : L} (hxy : x ⋖ y) : coheight x = coheight y + 1 := by
  induction x using WellFoundedGT.induction generalizing y with
  | ind x ih =>
    refine le_antisymm ?_ (coheight_add_one_le hxy.lt)
    rw [coheight_eq_iSup_gt_coheight x]
    refine iSup₂_le fun z hz => ?_
    obtain ⟨w, hxw, hwz⟩ := exists_covBy_le_of_lt hz
    suffices coheight w = coheight y from add_le_add_left ((coheight_anti hwz).trans_eq this) _
    by_cases he : w = y
    · rw [he]
    have hmeet := hxw.wcovBy.inf_eq hxy.wcovBy he
    have hw : w ⊓ y ⋖ w := by rwa [hmeet]
    have hy : w ⊓ y ⋖ y := by rwa [hmeet]
    rw [ih w hxw.lt (covBy_sup_of_inf_covBy_right hy),
      ih y hxy.lt (covBy_sup_of_inf_covBy_left hw)]

private lemma coheight_step_nat {x y : L} (hxy : x ⋖ y) :
    (coheight x).toNat = (coheight y).toNat + 1 := by
  have hy : coheight y ≠ ⊤ := height_ne_top (toDual y)
  rw [coheight_step hxy, ENat.toNat_add hy (by simp), ENat.toNat_one]

private lemma height_add_coheight [OrderBot L] (y : L) :
    (height y).toNat + (coheight y).toNat = (coheight (⊥ : L)).toNat := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases eq_or_ne y ⊥ with rfl | hy
    · simp
    obtain ⟨x, _, hxy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hy)
    have hx := ih x hxy.lt
    rw [coheight_step_nat hxy] at hx
    have hstep : height y = height x + 1 := by
      refine le_antisymm ?_ (height_add_one_le hxy.lt)
      rw [height_eq_iSup_lt_height y]
      refine iSup₂_le fun z hz => ?_
      obtain ⟨w, hzw, hwy⟩ := exists_le_covBy_of_lt hz
      have hw := ih w hwy.lt
      rw [coheight_step_nat hwy] at hw
      have he : (height w).toNat = (height x).toNat := Nat.add_right_cancel (hw.trans hx.symm)
      have he' : height w = height x := by
        rw [← ENat.natCast_toNat (height_ne_top w), he,
          ENat.natCast_toNat (height_ne_top x)]
      exact add_le_add_left ((height_mono hzw).trans_eq he') _
    rw [hstep, ENat.toNat_add (height_ne_top x) (by simp), ENat.toNat_one]
    omega

private lemma height_step {x y : L} (hxy : x ⋖ y) :
    (height y).toNat = (height x).toNat + 1 := by
  let := Fintype.ofFinite L
  let : Nonempty L := ⟨x⟩
  let := Fintype.toOrderBot L
  have hx := height_add_coheight x
  rw [coheight_step_nat hxy] at hx
  have hy := height_add_coheight y
  omega

end Rank

variable [LocallyFiniteOrder L] [DecidableEq L]

-- Restricting to a closed interval leaves every sum in the Möbius recursion unchanged.
private lemma mu_Icc [DecidableLE L] {x y : L} (u v : Set.Icc x y) :
    mu ℤ u v = mu ℤ (u : L) (v : L) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases huv : u = v
    · simp [huv]
    rw [mu_eq_neg_sum_Ico_of_ne huv, mu_eq_neg_sum_Ico_of_ne (Subtype.val_injective.ne huv),
      ← map_subtype_embedding_Ico _ u v (fun _ _ _ h₁ h₂ hu hv =>
        ⟨hu.1.trans h₁, h₂.trans hv.2⟩), sum_map]
    exact congrArg Neg.neg (sum_congr rfl fun z hz => ih z (mem_Ico.mp hz).2)

private lemma sum_mu_bot_of_sup_eq_top {α : Type*} [Lattice α] [BoundedOrder α] [Fintype α]
    [LocallyFiniteOrder α] [DecidableEq α] {a : α} (ha : a ≠ ⊥) :
    ∑ z ∈ univ.filter (fun z => z ⊔ a = ⊤), mu ℤ (⊥ : α) z = 0 := by
  have hw := sum_mu_top_of_inf_eq_bot (L := αᵒᵈ) ℤ (a := toDual a) ha
  change ∑ z ∈ univ.filter (fun z => z ⊔ a = ⊤), mu ℤ (toDual z) (toDual (⊥ : α)) = 0 at hw
  simpa only [mu_toDual] using hw

/-- **Rota's sign theorem for upper semimodular lattices.** Let $L$ be a finite upper
semimodular lattice. This means that whenever $u$ covers $u \wedge v$, the join $u \vee v$
covers $v$. Here $b$ covers $a$ if $a<b$ and no element lies strictly between them.

Let $\rho(t)$ be the maximum number of strict steps in a chain ending at $t$, and
let $\mu$ be the integer Möbius function of $L$. For all $x \le y$ in $L$,

$$
(-1)^{\rho(y)-\rho(x)}\mu(x,y) \ge 0.
$$

When $x=y$, the product is $1$.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3); G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*, Zeitschrift für
Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368. -/
public theorem mu_sign_of_upper_semimodular_lattice [IsUpperModularLattice L] {x y : L}
    (hxy : x ≤ y) : 0 ≤ (-1 : ℤ) ^ ((height y).toNat - (height x).toNat) * mu ℤ x y := by
  classical
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨a, hxa, hay⟩ := exists_covBy_le_of_lt hlt
    let : Fact (x ≤ y) := ⟨hlt.le⟩
    let b : Set.Icc x y := ⟨a, hxa.le, hay⟩
    have hb : b ≠ ⊥ := fun h => hxa.lt.ne' (congrArg Subtype.val h)
    let s := univ.filter (fun z : Set.Icc x y => z ⊔ b = ⊤)
    have ht : ⊤ ∈ s := by simp [s]
    have hrec : mu ℤ x y = -∑ z ∈ s.erase ⊤, mu ℤ x (z : L) := by
      have hw := sum_mu_bot_of_sup_eq_top hb
      rw [← add_sum_erase s _ ht] at hw
      simp only [mu_Icc, Set.Icc.coe_bot, Set.Icc.coe_top] at hw
      exact eq_neg_of_add_eq_zero_left hw
    rw [hrec, mul_neg, ← neg_mul, mul_sum]
    refine sum_nonneg fun z hz => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp hz
    have hz' : (z : L) ≠ y := fun e => hne (Subtype.ext e)
    have hjoin : (z : L) ⊔ a = y := congrArg Subtype.val (mem_filter.mp hmem).2
    -- The meet lies between x and its cover a. It cannot be a, since z is not y.
    have hmeet : (z : L) ⊓ a = x := by
      refine (hxa.eq_or_eq (le_inf z.2.1 hxa.le) inf_le_right).resolve_right fun h => ?_
      exact hz' ((sup_eq_left.mpr (inf_eq_right.mp h)).symm.trans hjoin)
    have hc : (z : L) ⋖ y := by
      have ha : (z : L) ⊓ a ⋖ a := by rwa [hmeet]
      simpa only [hjoin] using covBy_sup_of_inf_covBy_right ha
    have hr : (height y).toNat - (height x).toNat =
        (height (z : L)).toNat - (height x).toNat + 1 := by
      have := ENat.toNat_le_toNat (height_mono z.2.1) (height_ne_top (z : L))
      rw [height_step hc]
      omega
    rw [hr, pow_succ, mul_neg_one, neg_neg]
    exact ih _ hc.lt z.2.1

end MathlibExt.Order.IncidenceAlgebra.Lattice
