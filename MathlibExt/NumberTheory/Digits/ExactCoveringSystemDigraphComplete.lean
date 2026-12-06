/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdSingleComponentZeroCyclicIff
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeOneRelIso
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTypeThreeRelIso
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegTwoCyclicResidues
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphTypeTwo

/-!
# Remaining degree-2 exact covering system digraph theorems

Proves the remaining five results from Dana Neidmann, *Exact Covering System Digraphs of
Degree 2 and Non-Standard Binary Representations of Integers*, INTEGERS 26 (2026), Article A107:
* `ecsd_two_two_sub_cycles` (Theorem 6): cycles and cyclic vertices of `G(2n, 2n - a)`;
* `ecsd_neg_two_descendant_modEq` (Theorem 8): `k`-descendants in `G(-2n + a₁, -2n + a₂)` modulo
  `|a₁ - a₂|`;
* `ecsd_type_three_three_cyclic` (Theorem 13): cyclic vertices and extremal 2-cycle of
  `G(-2n + 1, -2n + a)` when `a ≡ 2 (mod 3)`;
* `negabinary_two_digits_complete_iff` (Corollary 2): completeness of two-digit negabinary
  representations when `|a₁ - a₂| ≠ 1`;
* `ecsd_single_component_relIso` (Proposition 2): classification of single-component degree-2
  ECSDs up to digraph isomorphism.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Theorem 6: Cycles of `G(2n, 2n - a)` -/

private theorem two_order_pos (a : ℕ) (ha : Odd a) : 0 < orderOf (2 : ZMod a) := by
  have : NeZero a := ⟨ne_of_gt ha.pos⟩
  have hunit : IsUnit (2 : ZMod a) :=
    (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr ha)
  exact hunit.isOfFinOrder.orderOf_pos

private theorem two_sub_mod_edge (a : ℕ) (ha : Odd a) (b : ℤ) (k : ℕ) :
    ecsdAdj ![2, 2] ![0, -(a : ℤ)] ((b * 2 ^ k) % a) ((b * 2 ^ (k + 1)) % a) := by
  have hap : 0 < (a : ℤ) := by exact_mod_cast ha.pos
  set x : ℤ := (b * 2 ^ k) % a
  set y : ℤ := (b * 2 ^ (k + 1)) % a
  have hx0 : 0 ≤ x := Int.emod_nonneg _ (ne_of_gt hap)
  have hxa : x < a := Int.emod_lt_of_pos _ hap
  have hy0 : 0 ≤ y := Int.emod_nonneg _ (ne_of_gt hap)
  have hya : y < a := Int.emod_lt_of_pos _ hap
  have hmod : y ≡ 2 * x [ZMOD a] := by
    have h1 : x ≡ b * 2 ^ k [ZMOD a] := Int.mod_modEq _ _
    have h2 : y ≡ b * 2 ^ (k + 1) [ZMOD a] := Int.mod_modEq _ _
    have h3 : 2 * (b * 2 ^ k) = b * 2 ^ (k + 1) := by ring
    exact h2.trans (h3 ▸ (h1.mul_left 2).symm)
  rw [ecsdAdj_two]
  by_cases h2x : 2 * x < a
  · left
    have hEq : (2 * x) % a = 2 * x := Int.emod_eq_of_lt (by omega) h2x
    have hyEq : y % a = y := Int.emod_eq_of_lt hy0 hya
    have hm : y % a = (2 * x) % a := hmod
    omega
  · right
    have hsub : y ≡ 2 * x - a [ZMOD a] := by
      have h0 : (a : ℤ) ≡ 0 [ZMOD a] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
      simpa using hmod.sub h0
    have hEq : (2 * x - a) % a = 2 * x - a := Int.emod_eq_of_lt (by omega) (by omega)
    have hyEq : y % a = y := Int.emod_eq_of_lt hy0 hya
    have hm : y % a = (2 * x - a) % a := hsub
    omega

private theorem two_sub_orbit_period (a : ℕ) (b : ℤ) :
    (b * 2 ^ orderOf (2 : ZMod (a / Int.gcd a b))) % a = b % a := by
  have hp : (2 : ℤ) ^ orderOf (2 : ZMod (a / Int.gcd a b)) ≡
      1 [ZMOD (a / Int.gcd a b : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp
  have h := (hp.mul_left (b / (Int.gcd a b : ℤ))).mul_left' (c := (Int.gcd a b : ℤ))
  rw [Int.natCast_ediv, Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)] at h
  simpa only [Int.ModEq, ← mul_assoc,
    Int.mul_ediv_cancel' (Int.gcd_dvd_right a b), mul_one] using h

private theorem two_sub_orbit_inj (a : ℕ) (ha : 0 < a) (b : ℤ) :
    Set.InjOn (fun k : ℕ => (b * 2 ^ k) % a)
      (Set.Iio (orderOf (2 : ZMod (a / Int.gcd a b)))) := by
  intro i hi j hj hij
  dsimp only at hij
  have hc : b * 2 ^ i ≡ b * 2 ^ j [ZMOD a] := hij
  have hp := hc.cancel_left_div_gcd (by exact_mod_cast ha)
  rw [← Int.natCast_ediv] at hp
  apply pow_injOn_Iio_orderOf hi hj (x := (2 : ZMod (a / Int.gcd a b)))
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hp
  simpa using he

private theorem two_sub_cycle_of_orbit (R : ℤ → ℤ → Prop) (f : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hp : f n = f 0) (hi : Set.InjOn f (Set.Iio n))
    (he : ∀ k, R (f k) (f (k + 1))) : IsDigraphCycle R ((List.range n).map f) := by
  have hinj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, f i = f j → i = j := by
    intro i hi' j hj' hij
    exact hi (List.mem_range.mp hi') (List.mem_range.mp hj') hij
  refine (isDigraphCycle_map_iff R f _ hinj).mpr
    ⟨by simpa using ne_of_gt hn, List.nodup_range, ?_⟩
  rw [← List.isChain_map, List.map_append, List.map_take]
  have hchain : ((List.range (n + 1)).map f).IsChain R := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro k _
    exact he k
  have htake : ((List.range n).map f).take 1 = [f 0] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    simp [List.range_succ_eq_map]
  simpa only [List.range_succ, List.map_append, List.map_singleton, hp, htake] using hchain

private theorem two_sub_orbit_cycle (a : ℕ) (ha : Odd a) (b : ℤ) :
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a) := by
  have hg : Int.gcd a b ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
  have hq : Odd (a / Int.gcd a b) := ha.of_dvd_nat (Nat.div_dvd_of_dvd hg)
  apply two_sub_cycle_of_orbit _ _ _ (two_order_pos _ hq)
  · simpa using two_sub_orbit_period a b
  · exact two_sub_orbit_inj a ha.pos b
  · exact two_sub_mod_edge a ha b

private theorem two_sub_cyclic_iff (a : ℕ) (ha : Odd a) (m : ℤ) :
    Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m ↔ 0 ≤ m ∧ m ≤ a := by
  have hap : 0 < (a : ℤ) := by exact_mod_cast ha.pos
  constructor
  · intro hm
    constructor
    · by_contra hneg
      have hlt : ∀ {x y : ℤ}, Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) x y →
          x < 0 → y < x := by
        intro x y hxy
        induction hxy with
        | single he =>
          rw [ecsdAdj_two] at he
          intro hx; omega
        | tail _ he ih =>
          intro hx
          have h1 := ih hx
          rw [ecsdAdj_two] at he
          omega
      exact lt_irrefl m (hlt hm (by omega))
    · by_contra hgt
      have hlt : ∀ {x y : ℤ}, Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) x y →
          (a : ℤ) < x → x < y := by
        intro x y hxy
        induction hxy with
        | single he =>
          rw [ecsdAdj_two] at he
          intro hx; omega
        | tail _ he ih =>
          intro hx
          have h1 := ih hx
          rw [ecsdAdj_two] at he
          omega
      exact lt_irrefl m (hlt hm (by omega))
  · rintro ⟨h0, hle⟩
    by_cases hm0 : m = 0
    · subst hm0
      exact .single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega)))
    by_cases hma : m = a
    · subst hma
      exact .single ((ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega)))
    set d := orderOf (2 : ZMod (a / Int.gcd a m))
    have hg : Int.gcd a m ∣ a := by exact_mod_cast Int.gcd_dvd_left a m
    have hq : Odd (a / Int.gcd a m) := ha.of_dvd_nat (Nat.div_dvd_of_dvd hg)
    have hd : 0 < d := two_order_pos _ hq
    have hwalk : ∀ k, Relation.ReflTransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
        ((m * 2 ^ 0) % a) ((m * 2 ^ k) % a) := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih => exact ih.tail (two_sub_mod_edge a ha m k)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd)
    have htg : Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
        ((m * 2 ^ 0) % a) ((m * 2 ^ d) % a) := by
      rw [hk]
      exact Relation.TransGen.tail' (hwalk k) (two_sub_mod_edge a ha m k)
    have hper : (m * 2 ^ d) % a = m % a := two_sub_orbit_period a m
    have hmEq : m % a = m := Int.emod_eq_of_lt h0 (by omega)
    simpa [hper, hmEq] using htg

private theorem isDigraphCycle_mem_transGen {R : ℤ → ℤ → Prop} {c : List ℤ}
    (hc : IsDigraphCycle R c) (i : ℕ) (hi : i < c.length) :
    Relation.TransGen R c[i] c[i] := by
  obtain ⟨hne, _, hchain⟩ := hc
  have hlen : 0 < c.length := List.length_pos_of_ne_nil hne
  have hget : ∀ j (hj : j < c.length),
      R c[j] (c[(j + 1) % c.length]'(Nat.mod_lt _ hlen)) := by
    intro j hj
    have htake : c.take 1 = [c[0]] := by
      cases c with
      | nil => exact absurd rfl hne
      | cons x xs => simp
    have hcl : (c ++ c.take 1).length = c.length + 1 := by simp [htake]
    have hstep := List.isChain_iff_getElem.mp hchain j (by omega)
    have h1 : (c ++ c.take 1)[j]'(by omega) = c[j] := List.getElem_append_left hj
    rw [h1] at hstep
    by_cases hlt : j + 1 < c.length
    · have h2 : (c ++ c.take 1)[j + 1]'(by omega) = c[j + 1] := List.getElem_append_left hlt
      rw [h2] at hstep
      simpa [Nat.mod_eq_of_lt hlt] using hstep
    · have hjeq : j + 1 = c.length := by omega
      have h2 : (c ++ c.take 1)[j + 1]'(by omega) = c[0] := by
        rw [List.getElem_append_right (by omega)]
        simp [htake, hjeq]
      rw [h2] at hstep
      simpa [hjeq] using hstep
  have hwalk : ∀ k, Relation.ReflTransGen R c[i] (c[(i + k) % c.length]'(Nat.mod_lt _ hlen)) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, Nat.mod_eq_of_lt hi]
      exact .refl
    | succ k ih =>
      have hnext := hget ((i + k) % c.length) (Nat.mod_lt _ hlen)
      have hmod : ((i + k) % c.length + 1) % c.length = (i + (k + 1)) % c.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      simp only [hmod] at hnext
      exact ih.tail hnext
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hlen)
  have hlast := hget ((i + k) % c.length) (Nat.mod_lt _ hlen)
  have hmod : ((i + k) % c.length + 1) % c.length = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hkeq : k + 1 = c.length := by omega
    rw [hkeq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp only [hmod] at hlast
  exact Relation.TransGen.tail' (hwalk k) hlast

private theorem two_sub_cycle_classify (a : ℕ) (ha : Odd a) (c : List ℤ)
    (hc : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) c) (hlen : 1 < c.length) :
    ∃ b : ℤ, 1 ≤ b ∧ b < a ∧ c ~r
      (List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a := by
  have hap : 0 < (a : ℤ) := by exact_mod_cast ha.pos
  have hlen0 : 0 < c.length := by omega
  obtain ⟨hne, hnodup, hchain⟩ := hc
  have hgetEdge : ∀ j (hj : j < c.length),
      ecsdAdj ![2, 2] ![0, -(a : ℤ)] c[j] (c[(j + 1) % c.length]'(Nat.mod_lt _ hlen0)) := by
    intro j hj
    have htake : c.take 1 = [c[0]] := by
      cases c with
      | nil => exact absurd rfl hne
      | cons x xs => simp
    have hcl : (c ++ c.take 1).length = c.length + 1 := by simp [htake]
    have hstep := List.isChain_iff_getElem.mp hchain j (by omega)
    rw [List.getElem_append_left hj] at hstep
    by_cases hlt : j + 1 < c.length
    · rw [List.getElem_append_left hlt] at hstep
      simpa [Nat.mod_eq_of_lt hlt] using hstep
    · have hjeq : j + 1 = c.length := by omega
      rw [List.getElem_append_right (by omega)] at hstep
      simp only [htake, hjeq, Nat.sub_self, List.getElem_singleton] at hstep
      simpa [hjeq] using hstep
  have hrange : ∀ j (hj : j < c.length), 1 ≤ c[j] ∧ c[j] < a := by
    intro j hj
    have hcyc := (two_sub_cyclic_iff a ha c[j]).mp
      (isDigraphCycle_mem_transGen ⟨hne, hnodup, hchain⟩ j hj)
    have hnext_cyc := (two_sub_cyclic_iff a ha (c[(j + 1) % c.length]'(Nat.mod_lt _ hlen0))).mp
      (isDigraphCycle_mem_transGen ⟨hne, hnodup, hchain⟩ ((j + 1) % c.length)
        (Nat.mod_lt _ hlen0))
    have hne_next : c[j] ≠ c[(j + 1) % c.length]'(Nat.mod_lt _ hlen0) := by
      intro heq
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨j, hj⟩) (a₂ := ⟨(j + 1) % c.length, Nat.mod_lt _ hlen0⟩) heq
      have hmod : j ≠ (j + 1) % c.length := by
        by_cases hlt : j + 1 < c.length
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : j + 1 = c.length := by omega
          rw [this, Nat.mod_self]; omega
      exact hmod (congrArg Fin.val hidx)
    have hedge := (ecsdAdj_two _ _ _ _ _ _).mp (hgetEdge j hj)
    omega
  set b : ℤ := c[0]'(by omega)
  have hb : 1 ≤ b ∧ b < a := hrange 0 (by omega)
  have hstep_val : ∀ j (hj : j < c.length),
      c[(j + 1) % c.length]'(Nat.mod_lt _ hlen0) = (2 * c[j]) % a := by
    intro j hj
    have hcur := hrange j hj
    have hnxt := hrange ((j + 1) % c.length) (Nat.mod_lt _ hlen0)
    have hedge := (ecsdAdj_two _ _ _ _ _ _).mp (hgetEdge j hj)
    rcases hedge with h1 | h2
    · rw [h1, add_zero]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    · rw [h2]
      have hmod : (2 * c[j] + -(a : ℤ)) % a = (2 * c[j]) % a := by
        simp
      have hlt := Int.emod_eq_of_lt (a := 2 * c[j] + -(a : ℤ)) (b := a) (by omega) (by omega)
      omega
  have hformula : ∀ k (hk : k < c.length), c[k] = (b * 2 ^ k) % a := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
    | succ k ih =>
      have hk' : k < c.length := by omega
      have hst := hstep_val k hk'
      simp only [Nat.mod_eq_of_lt hk] at hst
      rw [hst, ih hk']
      have hmul : (2 * ((b * 2 ^ k) % a)) % a = (2 * (b * 2 ^ k)) % a := by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [hmul]
      congr 1
      ring
  have hwrap : (b * 2 ^ c.length) % a = b := by
    have hst := hstep_val (c.length - 1) (by omega)
    have hmod0 : (c.length - 1 + 1) % c.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod0, hformula (c.length - 1) (by omega)] at hst
    have hmul : (2 * ((b * 2 ^ (c.length - 1)) % a)) % a =
        (2 * (b * 2 ^ (c.length - 1))) % a := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hmul] at hst
    have hpow : 2 * (b * (2 : ℤ) ^ (c.length - 1)) = b * 2 ^ c.length := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ c.length by omega), pow_succ]
      ring
    rw [hpow] at hst
    exact hst.symm
  set d := orderOf (2 : ZMod (a / Int.gcd a b))
  have hd_dvd : d ∣ c.length := by
    have hcmod : b * 2 ^ c.length ≡ b * 1 [ZMOD a] := by
      change (b * 2 ^ c.length) % a = (b * 1) % a
      rw [hwrap, mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
    have hp := hcmod.cancel_left_div_gcd hap
    rw [← Int.natCast_ediv] at hp
    have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hp
    have he' : (2 : ZMod (a / Int.gcd a b)) ^ c.length = 1 := by simpa using he
    exact orderOf_dvd_of_pow_eq_one he'
  have hd_le : d ≤ c.length := Nat.le_of_dvd (by omega) hd_dvd
  have hlen_le : c.length ≤ d := by
    by_contra hlt
    have hdlt : d < c.length := by omega
    have hcd : c[d]'hdlt = c[0]'(by omega) := by
      rw [hformula d hdlt, two_sub_orbit_period a b, Int.emod_eq_of_lt (by omega) (by omega)]
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨d, hdlt⟩) (a₂ := ⟨0, hlen0⟩) hcd
    have hdpos : 0 < d := by
      have hg : Int.gcd a b ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
      exact two_order_pos _ (ha.of_dvd_nat (Nat.div_dvd_of_dvd hg))
    have : d = 0 := congrArg Fin.val hidx
    omega
  have hclen : c.length = d := le_antisymm hlen_le hd_le
  refine ⟨b, hb.1, hb.2, ?_⟩
  have hEq : c = (List.range d).map (fun k => (b * 2 ^ k) % a) := by
    apply List.ext_getElem
    · simp [hclen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      exact hformula i hi1
  rw [hEq]

/-- **Cycles of the digraph $G(2n, 2n - a)$.** For an integer $b$ write $G_b$ for the digraph
$G(2n, 2n - b)$ on $\mathbb{Z}$, with an edge $m \to 2m$ and an edge $m \to 2m - b$ for every
integer $m$. Let $a$ be an odd natural number, write $x \bmod a$ for the residue of $x$ in
$\{0, \dots, a - 1\}$, and write $\operatorname{ord}(2, q)$ for the multiplicative order of $2$
modulo $q$. Then (i) $G_a$ has a loop at $m$ if and only if $m = 0$ or $m = a$; (ii) $G_a$ has a
directed walk of positive length from $m$ back to $m$ if and only if $0 \le m \le a$; (iii) the
list $(2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a)}$ is a cycle of $G_a$; for every integer
$b$ with $1 \le b < a$ the list $(b 2^k \bmod a)_{0 \le k < \operatorname{ord}(2, a/\gcd(a, b))}$
is a cycle of $G_a$; and every cycle of $G_a$ with more than one vertex is a rotation of one of
these lists for some integer $b$ with $1 \le b < a$; (iv) for all natural numbers $t$ and $a'$
with $a = t a'$, a list $(c_1, \dots, c_s)$ of integers is a cycle of $G_{a'}$ if and only if
$(t c_1, \dots, t c_s)$ is a cycle of $G_a$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 6
(`integers-2026-A107-thm-6`). -/
public theorem ecsd_two_two_sub_cycles (a : ℕ) (ha : Odd a) :
    (∀ m : ℤ, ecsdAdj ![2, 2] ![0, -(a : ℤ)] m m ↔ m = 0 ∨ m = a) ∧
    (∀ m : ℤ,
      Relation.TransGen (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) m m ↔ 0 ≤ m ∧ m ≤ a) ∧
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod a))).map fun k => (2 : ℤ) ^ k % a) ∧
    (∀ b : ℤ, 1 ≤ b → b < a → IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)])
      ((List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a)) ∧
    (∀ c : List ℤ, IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) c → 1 < c.length →
      ∃ b : ℤ, 1 ≤ b ∧ b < a ∧ c ~r
        (List.range (orderOf (2 : ZMod (a / Int.gcd a b)))).map fun k => (b * 2 ^ k) % a) ∧
    ∀ a' t : ℕ, a = t * a' → ∀ c : List ℤ,
      (IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a' : ℤ)]) c ↔
        IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(a : ℤ)]) (c.map ((t : ℤ) * ·))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [ecsdAdj_two]
    omega
  · exact two_sub_cyclic_iff a ha
  · have h := two_sub_orbit_cycle a ha 1
    rw [Int.gcd_one_right, Nat.div_one] at h
    simpa only [one_mul] using h
  · intro b _ _
    exact two_sub_orbit_cycle a ha b
  · exact two_sub_cycle_classify a ha
  · intro a' t hat c
    have ht : t ≠ 0 := fun h => ha.pos.ne' (by simpa [h] using hat)
    have hmul : (t : ℤ) * -(a' : ℤ) = -(a : ℤ) := by
      rw [hat, Nat.cast_mul]
      ring
    simpa only [hmul] using
      ecsd_cycle_map_mul_iff 2 2 (-(a' : ℤ)) t (by exact_mod_cast ht) c

/-! ### Theorem 8: Descendants modulo `|a₁ - a₂|` -/

private theorem three_dvd_one_sub_neg_two_pow (k : ℕ) : (3 : ℤ) ∣ 1 - (-2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨1 - 2 * q, ?_⟩
    rw [pow_succ]
    omega

/-- **Descendants modulo the difference of offsets.** Let $a_1, a_2, x, y$ be integers and
$k \in \mathbb{N}$. If $y$ is a $k$-descendant of $x$ in $G(-2n + a_1, -2n + a_2)$, that is,
the end of a directed walk of exactly $k$ edges from $x$, then
$$y \equiv (-2)^k x + a_1 \cdot \frac{1 - (-2)^k}{3} \pmod{|a_1 - a_2|}.$$
The quotient is an integer because $3$ divides $1 - (-2)^k$.

The exact-covering condition on $a_1, a_2$ is not needed.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 8
(`integers-2026-A107-thm-8`). -/
public theorem ecsd_neg_two_descendant_modEq (a₁ a₂ m n : ℤ) (k : ℕ)
    (h : IsKDescendant (ecsdAdj ![-2, -2] ![a₁, a₂]) k m n) :
    n ≡ (-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3) [ZMOD |a₁ - a₂|] := by
  induction k generalizing n with
  | zero =>
    rw [isKDescendant_zero] at h
    subst h
    simp [Int.ModEq.refl]
  | succ k ih =>
    obtain ⟨x, hkx, hxn⟩ := h
    have hx := ih x hkx
    have ha : a₂ ≡ a₁ [ZMOD |a₁ - a₂|] := by
      rw [Int.modEq_iff_dvd]
      exact abs_dvd_self (a₁ - a₂)
    have hstep : n ≡ -2 * x + a₁ [ZMOD |a₁ - a₂|] := by
      rcases (ecsdAdj_two _ _ _ _ _ _).mp hxn with rfl | rfl
      · rfl
      · exact (Int.ModEq.refl (-2 * x)).add ha
    have hmul : -2 * x + a₁ ≡
        -2 * ((-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3)) + a₁ [ZMOD |a₁ - a₂|] :=
      (hx.mul_left (-2)).add_right a₁
    have hd1 : 3 * ((1 - (-2 : ℤ) ^ k) / 3) = 1 - (-2) ^ k :=
      Int.mul_ediv_cancel' (three_dvd_one_sub_neg_two_pow k)
    have hd2 : 3 * ((1 - (-2 : ℤ) ^ (k + 1)) / 3) = 1 - (-2) ^ (k + 1) :=
      Int.mul_ediv_cancel' (three_dvd_one_sub_neg_two_pow (k + 1))
    have hquot : -2 * ((1 - (-2 : ℤ) ^ k) / 3) + 1 = (1 - (-2) ^ (k + 1)) / 3 := by
      have hpow : (-2 : ℤ) ^ (k + 1) = (-2) ^ k * (-2) := pow_succ _ _
      omega
    have hEq : -2 * ((-2) ^ k * m + a₁ * ((1 - (-2) ^ k) / 3)) + a₁ =
        (-2) ^ (k + 1) * m + a₁ * ((1 - (-2) ^ (k + 1)) / 3) := by
      rw [← hquot, pow_succ]
      ring
    exact hstep.trans (hEq ▸ hmul)

/-! ### Theorem 13: Cyclic vertices of `G(-2n + 1, -2n + a)` when `a ≡ 2 (mod 3)` -/

private theorem lift_type_three_three_walk (a : ℤ) (b : ℤ) (d : ℕ)
    (hb : b = min 1 a) (hd : (d : ℤ) = |a - 1|) {p y : ℤ}
    (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * (d : ℤ)]) (3 * p - b) y) :
    ∃ n : ℤ, y = 3 * n - b ∧ Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) p n := by
  have liftEdge : ∀ {u v : ℤ} (w : ℤ), u = 3 * w - b →
      ecsdAdj ![-2, -2] ![0, 3 * (d : ℤ)] u v →
      ∃ q : ℤ, v = 3 * q - b ∧ ecsdAdj ![-2, -2] ![1, a] w q := by
    intro u v w hw he
    rw [ecsdAdj_two] at he
    rw [hw] at he
    rcases le_total 1 a with hle | hle
    · have hb1 : b = 1 := hb.trans (min_eq_left hle)
      have hd1 : (d : ℤ) = a - 1 := hd.trans (abs_of_nonneg (sub_nonneg.mpr hle))
      rcases he with he | he
      · exact ⟨-2 * w + 1, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨-2 * w + a, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)⟩
    · have hba : b = a := hb.trans (min_eq_right hle)
      have hda : (d : ℤ) = 1 - a := hd.trans (by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; omega)
      rcases he with he | he
      · exact ⟨-2 * w + a, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)⟩
      · exact ⟨-2 * w + 1, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
  induction h with
  | single he =>
    obtain ⟨n, hn, he'⟩ := liftEdge p rfl he
    exact ⟨n, hn, .single he'⟩
  | tail _ he ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨n, hn, he'⟩ := liftEdge w hw he
    exact ⟨n, hn, hw'.tail he'⟩

/-- **Cyclic vertices of $G(-2n + 1, -2n + a)$ and their residues when $a \equiv 2 \pmod 3$.** Let
$a$ be an even integer with $a \equiv 2 \pmod 3$, and call an integer $m$ cyclic if the digraph
$G(-2n + 1, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to -2x + 1$ and an edge $x \to -2x + a$
for every integer $x$, has a directed walk of positive length from $m$ back to $m$. Then: if
$a \ge 2$, every integer $m$ with $-(a - 1)/3 < m < 2a/3$ is cyclic; if $a \le -2$, every integer
$m$ with $-2(|a| + 1)/3 < m < (|a| + 3)/3$ is cyclic; every residue class modulo $|a - 1|$
contains a cyclic integer; and there are a least cyclic integer $\ell$ and a greatest cyclic
integer $h$ such that $\ell \equiv h \pmod{|a - 1|}$, the list $(\ell, h)$ is a cycle, and any
two distinct cyclic integers that are congruent modulo $|a - 1|$ are $\ell$ and $h$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 13
(`integers-2026-A107-thm-13`). -/
public theorem ecsd_type_three_three_cyclic (a : ℤ) (ha : Even a) (ha3 : a % 3 = 2) :
    (∀ m : ℤ, ((2 ≤ a ∧ -(a - 1) < 3 * m ∧ 3 * m < 2 * a) ∨
        (a ≤ -2 ∧ -2 * (|a| + 1) < 3 * m ∧ 3 * m < |a| + 3)) →
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m) ∧
    (∀ c : ℤ, ∃ m : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m ∧ m ≡ c [ZMOD |a - 1|]) ∧
    ∃ lo hi : ℤ,
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo ∧
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi ∧
      (∀ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m → lo ≤ m ∧ m ≤ hi) ∧
      lo ≡ hi [ZMOD |a - 1|] ∧
      IsDigraphCycle (ecsdAdj ![-2, -2] ![1, a]) [lo, hi] ∧
      ∀ m m' : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m →
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m' m' → m ≡ m' [ZMOD |a - 1|] →
        m ≠ m' → ({m, m'} : Set ℤ) = {lo, hi} := by
  have ha2 : a % 2 = 0 := Int.even_iff.mp ha
  have hodd1a : Odd (1 - a) := by
    rw [Int.odd_iff]
    omega
  set b := min 1 a
  set d := (a - 1).natAbs
  have hd : (d : ℤ) = |a - 1| := Int.natCast_natAbs _
  have hoddd : Odd d := Int.natAbs_odd.mpr (ha.sub_odd odd_one)
  have hodd3d : Odd (3 * d) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).mul hoddd
  have hcyclic_of_bounds : ∀ m : ℤ,
      ((2 ≤ a ∧ -(a - 1) < 3 * m ∧ 3 * m < 2 * a) ∨
        (a ≤ -2 ∧ -2 * (|a| + 1) < 3 * m ∧ 3 * m < |a| + 3)) →
      Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m := by
    intro m hm
    have hnorm := (ecsd_neg_two_neg_two_cycles (3 * d) hodd3d).2.1 (3 * m - b)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hnorm
    have hbounds :
        -(3 * (d : ℤ)) ≤ 3 * (3 * m - b) ∧ 3 * (3 * m - b) ≤ 2 * (3 * (d : ℤ)) := by
      rcases hm with ⟨ha_ge, h1, h2⟩ | ⟨ha_le, h1, h2⟩
      · have hb1 : b = 1 := min_eq_left (by omega)
        have hd1 : (d : ℤ) = a - 1 := hd.trans (abs_of_nonneg (by omega))
        omega
      · have hba : b = a := min_eq_right (by omega)
        have hda : (d : ℤ) = 1 - a := hd.trans (by rw [abs_of_nonpos (by omega)]; omega)
        have habs : |a| = -a := abs_of_neg (by omega)
        omega
    obtain ⟨n, hn, hmn⟩ := lift_type_three_three_walk a b d rfl hd (hnorm.mpr hbounds)
    have hnm : n = m := by omega
    exact hnm ▸ hmn
  refine ⟨hcyclic_of_bounds, ?_, ?_⟩
  · intro c
    obtain ⟨m, hm, hmod⟩ := ecsd_neg_two_cyclic_residues 1 a hodd1a c
    rw [abs_sub_comm] at hmod
    exact ⟨m, hm, hmod⟩
  · set k : ℤ := (a - 2) / 3
    have hak : a = 3 * k + 2 := by omega
    have hsign : 2 ≤ a ∨ a ≤ -2 := by omega
    let lo : ℤ := if 2 ≤ a then -k else 2 * k + 1
    let hi : ℤ := if 2 ≤ a then 2 * k + 1 else -k
    have hdiff : hi - lo = |a - 1| := by
      dsimp [lo, hi]
      rcases hsign with h | h
      · simp only [h, ↓reduceIte, abs_of_nonneg (show 0 ≤ a - 1 by omega)]
        omega
      · simp only [show ¬ 2 ≤ a by omega, ↓reduceIte,
          abs_of_nonpos (show a - 1 ≤ 0 by omega)]
        omega
    have hpair : IsDigraphCycle (ecsdAdj ![-2, -2] ![1, a]) [lo, hi] := by
      rw [isDigraphCycle_pair, ecsdAdj_two, ecsdAdj_two]
      dsimp [lo, hi]
      rcases hsign with h | h
      · simp only [h, ↓reduceIte]
        exact ⟨by omega, Or.inl (by omega), Or.inr (by omega)⟩
      · simp only [show ¬ 2 ≤ a by omega, ↓reduceIte]
        exact ⟨by omega, Or.inr (by omega), Or.inl (by omega)⟩
    have hlo_cyc : Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) lo lo := by
      rw [isDigraphCycle_pair] at hpair
      exact (Relation.TransGen.single hpair.2.1).tail hpair.2.2
    have hhi_cyc : Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) hi hi := by
      rw [isDigraphCycle_pair] at hpair
      exact (Relation.TransGen.single hpair.2.2).tail hpair.2.1
    have hmem_bounds : ∀ m : ℤ,
        Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m → lo ≤ m ∧ m ≤ hi := by
      intro m hm
      have hbnd := ecsd_type_three_three_cyclic_bounds a ha ha3 m hm
      dsimp [lo, hi]
      rcases hsign with h | h
      · simp only [h, ↓reduceIte]
        have ⟨h1, h2⟩ := hbnd.1 h
        omega
      · simp only [show ¬ 2 ≤ a by omega, ↓reduceIte]
        have ⟨h1, h2⟩ := hbnd.2 h
        have habs : |a| = -a := abs_of_neg (by omega)
        omega
    refine ⟨lo, hi, hlo_cyc, hhi_cyc, hmem_bounds, ?_, hpair, ?_⟩
    · rw [Int.modEq_iff_dvd, hdiff]
    · intro m m' hm hm' hmod hne
      have ⟨hlo1, hhi1⟩ := hmem_bounds m hm
      have ⟨hlo2, hhi2⟩ := hmem_bounds m' hm'
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      rw [← hdiff] at hq
      have hpos : 0 < hi - lo := by
        rw [hdiff]
        exact abs_pos.mpr (by omega)
      have hq_cases : q = 1 ∨ q = -1 := by
        by_cases hq0 : q = 0
        · rw [hq0, mul_zero] at hq
          exact absurd (by omega) hne
        · by_cases hqp : 0 < q
          · left
            by_contra hq1
            have hq2 : 2 ≤ q := by omega
            have hmul : (hi - lo) * 2 ≤ (hi - lo) * q :=
              mul_le_mul_of_nonneg_left hq2 (le_of_lt hpos)
            omega
          · right
            by_contra hq1
            have hq2 : q ≤ -2 := by omega
            have hmul : (hi - lo) * q ≤ (hi - lo) * (-2) :=
              mul_le_mul_of_nonneg_left hq2 (le_of_lt hpos)
            omega
      rcases hq_cases with rfl | rfl
      · have hm_eq : m = lo := by omega
        have hm'_eq : m' = hi := by omega
        rw [hm_eq, hm'_eq]
      · have hm_eq : m = hi := by omega
        have hm'_eq : m' = lo := by omega
        rw [hm_eq, hm'_eq, Set.pair_comm]

/-! ### Corollary 2: Negabinary representations with two digits -/

private theorem negabinary_two_digits_odd_diff (a₁ a₂ : ℤ)
    (h : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) :
    Odd (a₁ - a₂) := by
  by_contra hnot
  have heven : Even (a₁ - a₂) := Int.not_odd_iff_even.mp hnot
  have hmod_a : a₂ % 2 = a₁ % 2 := by
    rw [Int.even_iff] at heven
    omega
  obtain ⟨k, b, hb, hz⟩ := h (a₁ + 1)
  have hsum_mod : (∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) % 2 = b 0 % 2 := by
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hdvd : (2 : ℤ) ∣ ∑ j ∈ Finset.range k, b (j + 1) * (-2) ^ (j + 1) := by
      apply Finset.dvd_sum
      intro j _
      rw [pow_succ]
      exact ⟨-(b (j + 1) * (-2) ^ j), by ring⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    omega
  have hb0 := hb 0 (Nat.zero_le k)
  rw [← hz] at hsum_mod
  rcases hb0 with h1 | h2 <;> omega

/-- **Negabinary representations with two digits.** Let $a_1, a_2 \in \mathbb{Z}$ with
$|a_1 - a_2| \ne 1$. Every integer $z$ can be written as $z = \sum_{j=0}^{k} b_j (-2)^j$ for some
$k \in \mathbb{N}$ and digits $b_0, \dots, b_k \in \{a_1, a_2\}$ if and only if
$|a_1 - a_2| = 3^m$ for some integer $m \ge 0$, neither $a_1$ nor $a_2$ is divisible by $3$, and
$\max\{|a_1|, |a_2|\} \le 2|a_1 - a_2| - 1$.

The hypothesis $|a_1 - a_2| \ne 1$ restricts the printed statement, which fails when
$|a_1 - a_2| = 1$: the digits $\{1, 2\}$ represent every integer, yet $\max\{1, 2\} = 2 > 1$.
The paper's alternative $\{a_1, a_2\} = \{0, \pm 1\}$ lies in the excluded case and is dropped.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Corollary 2
(`integers-2026-A107-cor-2`). -/
public theorem negabinary_two_digits_complete_iff (a₁ a₂ : ℤ) (h : |a₁ - a₂| ≠ 1) :
    (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
        z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ↔
      (∃ m : ℕ, |a₁ - a₂| = 3 ^ m) ∧ ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ ∧
        max |a₁| |a₂| ≤ 2 * |a₁ - a₂| - 1 := by
  have haux : ∀ (hOdd : Odd (a₁ - a₂)),
      (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
          z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ↔
        (∃ m : ℕ, |a₁ - a₂| = 3 ^ m) ∧ ¬ 3 ∣ a₁ ∧ ¬ 3 ∣ a₂ ∧
          max |a₁| |a₂| ≤ 2 * |a₁ - a₂| - 1 := by
    intro hOdd
    have hS : ∀ n : ℤ, ∃! i : Fin 2, (-2 : ℤ) ∣ n - ![a₁, a₂] i := by
      intro n
      have hodd' : (a₁ - a₂) % 2 = 1 := Int.odd_iff.mp hOdd
      by_cases hn : (n - a₁) % 2 = 0
      · refine ⟨0, ⟨-(n - a₁) / 2, by simp; omega⟩, ?_⟩
        intro i hi
        fin_cases i
        · rfl
        · obtain ⟨q, hq⟩ := hi
          simp at hq
          omega
      · refine ⟨1, ⟨-(n - a₂) / 2, by simp; omega⟩, ?_⟩
        intro i hi
        fin_cases i
        · obtain ⟨q, hq⟩ := hi
          simp at hq
          omega
        · rfl
    have hrep := ecsd_digit_representation_iff 2 (le_refl 2) (-2) (by norm_num) ![a₁, a₂] hS
    have hfun : (fun _ : Fin 2 => (-2 : ℤ)) = ![-2, -2] := by
      ext i; fin_cases i <;> rfl
    rw [hfun] at hrep
    have hdig :
        (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = a₁ ∨ b j = a₂) ∧
          z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ↔
        (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ),
          (∀ j ≤ k, ∃ i : Fin 2, b j = ![a₁, a₂] i) ∧
          z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) := by
      constructor <;> intro hz z <;>
        obtain ⟨k, b, hb, rfl⟩ := hz z <;> refine ⟨k, b, ?_, rfl⟩
      · intro j hj
        rcases hb j hj with h1 | h2
        · exact ⟨0, h1⟩
        · exact ⟨1, h2⟩
      · intro j hj
        obtain ⟨i, hi⟩ := hb j hj
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
    rw [hdig, hrep]
    have hsc := ecsd_single_component_zero_cyclic_iff (-2) (-2) a₁ a₂
      (Or.inr rfl) (Or.inr rfl) hOdd (by simp [h])
    simpa using hsc
  constructor
  · intro hlhs
    exact (haux (negabinary_two_digits_odd_diff a₁ a₂ hlhs)).mp hlhs
  · intro hrhs
    have ⟨⟨m, hm⟩, _, _, _⟩ := hrhs
    have hOddAbs : Odd |a₁ - a₂| := hm ▸ (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow
    have hOdd : Odd (a₁ - a₂) := by
      rcases le_total 0 (a₁ - a₂) with h0 | h0
      · rwa [abs_of_nonneg h0] at hOddAbs
      · rw [abs_of_nonpos h0] at hOddAbs
        simpa using hOddAbs.neg
    exact (haux hOdd).mpr hrhs

/-! ### Proposition 2: Single-component degree-2 ECSDs up to isomorphism -/

private theorem eqvGen_of_relIso {R S : ℤ → ℤ → Prop} (e : R ≃r S)
    (h : ∀ m n : ℤ, Relation.EqvGen R m n) : ∀ m n : ℤ, Relation.EqvGen S m n := by
  have hmap : ∀ x y : ℤ, Relation.EqvGen R x y → Relation.EqvGen S (e x) (e y) := by
    intro x y hxy
    induction hxy with
    | rel _ _ hr => exact .rel _ _ (e.map_rel_iff.mpr hr)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  intro m n
  simpa using hmap (e.symm m) (e.symm n) (h _ _)

private theorem normalized_connected_unit (d₁ d₂ : ℤ) (a : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd a)
    (hc : ∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![0, a]) m n) :
    a = 1 ∨ a = -1 := by
  have hstep : ∀ x y : ℤ, ecsdAdj ![d₁, d₂] ![0, a] x y → (a ∣ x ↔ a ∣ y) := by
    have hm : ∀ d : ℤ, (d = 2 ∨ d = -2) → ∀ x : ℤ, (a ∣ d * x ↔ a ∣ x) := by
      intro d hd x
      rcases hd with rfl | rfl
      · exact ha.isCoprime_two.dvd_mul_left_iff
      · simpa only [neg_mul, dvd_neg] using ha.isCoprime_two.dvd_mul_left_iff (z := x)
    intro x y hxy
    rcases (ecsdAdj_two _ _ _ _ _ _).mp hxy with rfl | rfl
    · rw [add_zero]
      exact (hm d₁ hd₁ x).symm
    · have hadd : a ∣ d₂ * x + a ↔ a ∣ d₂ * x :=
        ⟨fun h => by simpa using dvd_sub h (dvd_refl a), fun h => dvd_add h (dvd_refl a)⟩
      exact (hm d₂ hd₂ x).symm.trans hadd.symm
  have hinv : ∀ x y : ℤ,
      Relation.EqvGen (ecsdAdj ![d₁, d₂] ![0, a]) x y → (a ∣ x ↔ a ∣ y) := by
    intro x y hxy
    induction hxy with
    | rel _ _ hr => exact hstep _ _ hr
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨k, hk⟩ := (hinv 0 1 (hc 0 1)).mp (dvd_zero a)
  exact Int.eq_one_or_neg_one_of_mul_eq_one hk.symm

private def swap_relIso (d₁ d₂ a₁ a₂ : ℤ) :
    ecsdAdj ![d₁, d₂] ![a₁, a₂] ≃r ecsdAdj ![d₂, d₁] ![a₂, a₁] :=
  ⟨Equiv.refl _, by
    intro m n
    rw [ecsdAdj_two, ecsdAdj_two]
    exact or_comm⟩

/-- **Single-component degree-2 ECSDs up to isomorphism.** Let $d_1, d_2 \in \{2, -2\}$ and let
$a_1, a_2$ be integers with $a_1 - a_2$ odd. If the exact covering system digraph
$G(d_1 n + a_1, d_2 n + a_2)$, with an edge $m \to d_i m + a_i$ for every integer $m$ and
$i = 1, 2$, has a single component, that is, any two integers are joined by a path in its
underlying undirected graph, then it is isomorphic as a digraph to $G(2n, -2n + 1)$ or to
$G(-2n + 1, -2n + a)$ for some integer $a$ with $a = 0$, $a = 2$ or $a \equiv 1 \pmod 3$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Proposition 2
(`integers-2026-A107-prop-2`). -/
public theorem ecsd_single_component_relIso (d₁ d₂ a₁ a₂ : ℤ)
    (hd₁ : d₁ = 2 ∨ d₁ = -2) (hd₂ : d₂ = 2 ∨ d₂ = -2) (ha : Odd (a₁ - a₂))
    (h : ∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![d₁, d₂] ![a₁, a₂]) m n) :
    Nonempty (ecsdAdj ![d₁, d₂] ![a₁, a₂] ≃r ecsdAdj ![2, -2] ![0, 1]) ∨
      ∃ a : ℤ, (a = 0 ∨ a = 2 ∨ a % 3 = 1) ∧
        Nonempty (ecsdAdj ![d₁, d₂] ![a₁, a₂] ≃r ecsdAdj ![-2, -2] ![1, a]) := by
  rcases hd₁ with rfl | rfl
  · rcases hd₂ with rfl | rfl
    · exfalso
      obtain ⟨a, haOdd, ⟨e⟩⟩ := ecsd_type_one_relIso a₁ a₂ ha
      have hc := eqvGen_of_relIso e h
      have hu := normalized_connected_unit 2 2 (-(a : ℤ)) (Or.inl rfl) (Or.inl rfl)
        ((by exact_mod_cast haOdd : Odd (a : ℤ)).neg) hc
      have ha1 : a = 1 := by omega
      subst ha1
      have hinv : ∀ x y : ℤ,
          Relation.EqvGen (ecsdAdj ![2, 2] ![0, -(1 : ℤ)]) x y → (x ≤ 0 ↔ y ≤ 0) := by
        intro x y hxy
        induction hxy with
        | rel _ _ hr => rw [ecsdAdj_two] at hr; omega
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have h01 := (hinv 0 1 (hc 0 1)).mp (by omega)
      omega
    · left
      obtain ⟨a, haOdd, ⟨e⟩⟩ := ecsd_type_two_relIso a₁ a₂ ha
      have hc := eqvGen_of_relIso e h
      have hu := normalized_connected_unit 2 (-2) (a : ℤ) (Or.inl rfl) (Or.inr rfl)
        (by exact_mod_cast haOdd) hc
      have ha1 : a = 1 := by omega
      subst ha1
      exact ⟨e⟩
  · rcases hd₂ with rfl | rfl
    · left
      have ha' : Odd (a₂ - a₁) := by simpa only [neg_sub] using ha.neg
      have esw := swap_relIso (-2) 2 a₁ a₂
      have hc' := eqvGen_of_relIso esw h
      obtain ⟨a, haOdd, ⟨e⟩⟩ := ecsd_type_two_relIso a₂ a₁ ha'
      have hc := eqvGen_of_relIso e hc'
      have hu := normalized_connected_unit 2 (-2) (a : ℤ) (Or.inl rfl) (Or.inr rfl)
        (by exact_mod_cast haOdd) hc
      have ha1 : a = 1 := by omega
      subst ha1
      exact ⟨esw.trans e⟩
    · right
      rcases ecsd_type_three_relIso a₁ a₂ ha with
        ⟨a, haOdd, ⟨e⟩⟩ | ⟨a, _, ha3, ⟨e⟩⟩ | ⟨a, haEven, ha3, ⟨e⟩⟩
      · have hc := eqvGen_of_relIso e h
        have hu := normalized_connected_unit (-2) (-2) (a : ℤ) (Or.inr rfl) (Or.inr rfl)
          (by exact_mod_cast haOdd) hc
        have ha1 : a = 1 := by omega
        subst ha1
        exact ⟨0, Or.inl rfl, ⟨e.trans (swap_relIso (-2) (-2) 0 1)⟩⟩
      · refine ⟨(a : ℤ), Or.inr (Or.inr ?_), ⟨e⟩⟩
        exact_mod_cast ha3
      · have hc := eqvGen_of_relIso e h
        obtain ⟨m, hm⟩ := (ecsd_one_component_iff a haEven).mp hc
        cases m with
        | zero =>
          rcases hm with rfl | rfl
          · exact ⟨2, Or.inr (Or.inl rfl), ⟨e⟩⟩
          · norm_num at ha3
        | succ m =>
          have hdvd : (3 : ℤ) ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [pow_succ]; ring⟩
          obtain ⟨q, hq⟩ := hdvd
          rcases hm with rfl | rfl <;> omega

end

end MetaMathlibExt
