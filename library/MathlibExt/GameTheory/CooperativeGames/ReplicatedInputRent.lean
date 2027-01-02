/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Trading accounts for a complementary input -/

@[expose] public section
namespace MathlibExt.GameTheory.ReplicatedInputRent
open Finset

/-- **Coalition stability when an abundant supplier account enters as a whole lot.**
There are $k$ individually mobile scarce owners of $a$ units each, and $n$ accounts
of sizes $b_i$ on the other side. One unit of each input produces one unit of surplus.
A proposed uniform contract pays $p$ per abundant unit and $a-p$ per scarce owner.
A deviating coalition can take any number of scarce owners but only whole accounts
of the other input. Compare its contractual payment to its own feasible output.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares payments
with coalition alternatives. The restrictions on trading lots are specified here. -/
def holds (k n : ℕ) (a p : ℝ) (b : Fin n → ℕ) := ∀ m ≤ k, ∀ S : Finset (Fin n),
  let B := ∑ i ∈ S, b i
  min ((m : ℝ) * a) (B : ℝ) ≤ m * (a - p) + B * p

/-- **The smallest trading lot decides which consolidations sustain a positive supplier rent.**
Let $k=nq+s$ with $q>0$ and $0≤s<n$ (so $n>0$). Divide the $k$ abundant units among $n$
nonempty accounts. Let $p>0$, and assume $p≤a$ or $a<1$. Then the promised per-unit rent
$p$ is stable exactly when $(k-b_i+1)(1-a)≤1-p$ for every account $i$. In particular some
partition works exactly when $(k-q+1)(1-a)≤1-p$. If the smallest account violates the bound,
all other accounts together with one more scarce owner than their total size can block.
If the bound holds, no subset can block. Balancing lot sizes suffices but is not
required: any division respecting the minimum works. Partial account exits are excluded.
The source's setting $0<p≤a<1$ is the special case in which both alternatives hold. When
$a≥1$ (and hence $p≤a$) every contract is stable and every lot size meets the bound; when
$a<1$ the bound itself forces $p≤a$. At least one of $p≤a$ and $a<1$ is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, uses coalitional
comparisons. The lot-size criterion and feasibility across partitions are derived here. -/
theorem lots (n q s : ℕ) (hq : 0 < q) (tailSize : s < n) (a p : ℝ)
    (rent : 0 < p) (scarce : p ≤ a ∨ a < 1) :
    let k := n * q + s
    let partition := fun b : Fin n → ℕ => (∀ i, 0<b i) ∧ (∑ i, b i)=k
    let limit := fun z : ℕ => ((k : ℝ) - z + 1) * (1 - a)≤1 - p
    (∀ b, partition b → (holds k n a p b ↔ ∀ i, limit (b i))) ∧
      ((∃ b, partition b ∧ holds k n a p b) ↔ limit q) := by
  classical
  have hn : 0 < n := by omega
  intro k partition limit
  -- a partition into lots of size at least `q`
  have exists_part : ∃ b, partition b ∧ ∀ i, q ≤ b i := by
    let j : Fin n := ⟨0, hn⟩; let b := fun i : Fin n => q + (if i=j then s else 0)
    have lower i : q≤b i := Nat.le_add_right ..
    refine ⟨b, ⟨fun i => hq.trans_le (lower i), ?_⟩, lower⟩
    dsimp [b, k]; simp [sum_add_distrib]
  rcases le_or_gt 1 a with big | scarce'
  · -- `1 ≤ a`: then `p ≤ a`, every lot size satisfies the bound and every payment is stable
    have pa : p ≤ a := scarce.resolve_right (not_lt.mpr big)
    have limAll (z : ℕ) (hz : z ≤ k) : limit z := by
      dsimp [limit]; have : (z:ℝ) ≤ k := by exact_mod_cast hz
      nlinarith
    have holdsAll (b : Fin n → ℕ) : holds k n a p b := by
      intro m _ S; dsimp only
      have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
      have B0 : (0:ℝ) ≤ ((∑ i ∈ S, b i : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases le_or_gt ((m:ℝ) * a) ((∑ i ∈ S, b i : ℕ) : ℝ) with h | h
      · rw [min_eq_left h]
        have mB : (m : ℝ) ≤ ((∑ i ∈ S, b i : ℕ) : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left big m0]
        nlinarith [mul_nonneg (sub_nonneg.mpr mB) rent.le]
      · rw [min_eq_right h.le]
        rcases le_or_gt p 1 with hp1 | hp1
        · nlinarith [mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hp1),
            mul_nonneg (mul_nonneg (sub_nonneg.mpr big) rent.le) m0]
        · nlinarith [mul_nonneg B0 (sub_nonneg.mpr hp1.le), mul_nonneg m0 (sub_nonneg.mpr pa)]
    have le_k (b : Fin n → ℕ) (hb : partition b) (i : Fin n) : b i ≤ k :=
      hb.2 ▸ single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
    obtain ⟨b, hb, -⟩ := exists_part
    refine ⟨fun b hb => ⟨fun _ i => limAll _ (le_k b hb i), fun _ => holdsAll b⟩,
      fun _ => limAll q (by dsimp [k]; nlinarith), fun _ => ⟨b, hb, holdsAll b⟩⟩
  · -- `a < 1`: the original argument; `p ≤ a` is recovered from the bound where needed
    have delta := sub_pos.mpr scarce'
    have rule b (valid : partition b) : holds k n a p b ↔ ∀ i, limit (b i) := by
      obtain ⟨nonzero, tot⟩ := valid
      have rem i : (∑ j ∈ univ.erase i, b j) + b i=k := (sum_erase_add _ b (mem_univ i)).trans tot
      constructor
      · intro agreement i; let S := univ.erase i; let z := ∑ j ∈ S, b j
        have eq : z + b i=k := rem i; have pos := nonzero i
        have h := agreement (z + 1) (by omega) S
        change min (((z + 1 : ℕ) : ℝ) * a) (z : ℝ)≤((z + 1 : ℕ) : ℝ) * (a - p) + z * p at h
        rw [min_le_iff] at h; push_cast at h
        have mass : (z : ℝ) + b i=k := by exact_mod_cast eq
        rcases h with l|r
        · nlinarith only [l, rent]
        · dsimp [limit]; nlinarith only [r, congrArg (fun y : ℝ => y * (1 - a)) mass]
      · intro lim m mk S; let z := ∑ j ∈ S, b j
        change min ((m : ℝ) * a) (z : ℝ)≤m * (a - p) + z * p
        rcases le_or_gt m z with le|gt
        · have mr : (m : ℝ)≤z := by exact_mod_cast le
          apply (min_le_left ..).trans; nlinarith only [mul_nonneg (sub_nonneg.mpr mr) rent.le]
        · have notfull : S≠univ := by intro full; dsimp [z] at gt; rw [full, tot] at gt; omega
          obtain ⟨i, miss⟩ : ∃ i, i ∉ S := by
            by_contra! no; exact notfull (eq_univ_iff_forall.mpr no)
          have sub : S ⊆ univ.erase i := fun j h => mem_erase.mpr
            ⟨fun eq => miss (eq ▸ h), mem_univ _⟩
          have below : z≤∑ j ∈ univ.erase i, b j := sum_le_sum_of_subset sub
          have bnd : z + b i≤k := by have e := rem i; omega
          have realB : (z : ℝ) + b i≤k := by exact_mod_cast bnd
          have step : (z : ℝ) + 1≤m := by exact_mod_cast gt
          have quote := lim i; dsimp [limit] at quote
          have z0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
          have pa : p ≤ a := by
            nlinarith only [quote, mul_nonneg (show 0≤(k : ℝ) - b i by linarith) delta.le]
          apply (min_le_right ..).trans
          nlinarith only [quote, mul_nonneg (show 0≤(k : ℝ) - b i - z by linarith) delta.le,
            mul_nonneg (show 0≤(m : ℝ) - (z + 1) by linarith) (sub_nonneg.mpr pa)]
    refine ⟨rule, ?_, ?_⟩
    · rintro ⟨b, legal, ok⟩; have witness : ∃ i, b i≤q := by
        by_contra! no
        have all := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => Nat.succ_le_of_lt (no i))
        rw [legal.2] at all; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
        dsimp [k] at all; rw [Nat.mul_add] at all; omega
      obtain ⟨i, le⟩ := witness; have quot := (rule b legal).1 ok i; dsimp [limit] at quot ⊢
      have realLe : (b i : ℝ)≤q := by exact_mod_cast le
      nlinarith only [quot, mul_nonneg (sub_nonneg.mpr realLe) delta.le]
    · intro bound; obtain ⟨b, legal, lower⟩ := exists_part
      refine ⟨b, legal, (rule b legal).2 ?_⟩; intro i; dsimp [limit] at bound ⊢
      have lb : (q : ℝ)≤b i := by exact_mod_cast lower i
      nlinarith only [bound, mul_nonneg (sub_nonneg.mpr lb) delta.le]

end MathlibExt.GameTheory.ReplicatedInputRent
