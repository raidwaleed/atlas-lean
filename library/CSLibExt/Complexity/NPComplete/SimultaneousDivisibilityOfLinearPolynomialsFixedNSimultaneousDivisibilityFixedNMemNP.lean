/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedNDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Simultaneous divisibility with a fixed number of rows

`simultaneousDivisibilityFixedN_mem_NP` uses a certificate of positive variable values and
one quotient per row. Rounding fractions of a minimal solution bounds the certificate size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN

section Helpers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private abbrev Row := List ℕ × List ℕ
private abbrev Inst := SimultaneousDivisibilityInstance

variable {m B : ℕ}

private def Good (m B : ℕ) (v : List ℕ) : Prop :=
  v.length = m + 1 ∧ ∀ a ∈ v, 0 < a ∧ a ≤ B

private lemma coeff {v : List ℕ} (h : Good m B v) {j : ℕ} (hj : j ≤ m) :
    0 < v.getD j 0 ∧ v.getD j 0 ≤ B := by
  have hj' : j < v.length := by rw [h.1]; omega
  simpa [List.getD, hj'] using h.2 _ (List.getElem_mem hj')

private def quot (x : Fin m → ℕ) (p : Row) := linearValue p.2 x / linearValue p.1 x

private lemma quot_le (x : Fin m → ℕ) {p : Row} (ha : Good m B p.1)
    (hb : Good m B p.2) : quot x p ≤ B := by
  have h (j : ℕ) (hj : j ≤ m) : p.2.getD j 0 ≤ p.1.getD j 0 * B :=
    (coeff hb hj).2.trans (Nat.le_mul_of_pos_left _ (coeff ha hj).1)
  have hp : 0 < linearValue p.1 x := Nat.add_pos_left (coeff ha (Nat.zero_le _)).1 _
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (Nat.mul_div_le _ _).trans ?_
  unfold linearValue
  rw [Nat.add_mul, Finset.sum_mul]
  refine Nat.add_le_add (h 0 (Nat.zero_le _)) (Finset.sum_le_sum fun j _ => ?_)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (h _ j.isLt)

private def part (x : Fin m → ℕ) (D k : ℕ) (j : Fin m) := k * x j / D

private lemma approx (x : Fin m → ℕ) {D k : ℕ} (hk : k < D)
    {v : List ℕ} (hv : Good m B v) :
    D * linearValue v (part x D k) ≤ k * linearValue v x + D * B ∧
    k * linearValue v x ≤ D * linearValue v (part x D k) + D * (m * B) := by
  unfold linearValue
  simp only [Nat.mul_add, Finset.mul_sum]
  constructor
  · rw [Nat.add_right_comm]
    refine Nat.add_le_add ((Nat.mul_le_mul_left D (coeff hv (Nat.zero_le _)).2).trans
      (Nat.le_add_left _ _)) (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.mul_left_comm, Nat.mul_left_comm k]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  · rw [Nat.add_assoc, Nat.mul_left_comm D m B,
      ← show (∑ _ : Fin m, D * B) = m * (D * B) by simp, ← Finset.sum_add_distrib]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ hk.le) (Finset.sum_le_sum fun j _ => ?_)
    let a := v.getD (j.val + 1) 0
    have ht : k * x j ≤ D * part x D k j + D := by
      unfold part
      have := Nat.mod_add_div (k * x j) D
      have := Nat.mod_lt (k * x j) (by omega : 0 < D)
      omega
    rw [Nat.mul_left_comm, Nat.mul_left_comm D]
    refine (Nat.mul_le_mul_left a ht).trans ?_
    rw [Nat.mul_add, Nat.mul_comm a D]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (coeff hv j.isLt).2) _

private def residue (x y : Fin m → ℕ) (p : Row) :=
  (linearValue p.1 y * quot x p - linearValue p.2 y,
   linearValue p.2 y - linearValue p.1 y * quot x p)

private lemma residue_bound (x : Fin m → ℕ) {D k : ℕ} (hk : k < D)
    {p : Row} (ha : Good m B p.1) (hb : Good m B p.2)
    (he : linearValue p.1 x * quot x p = linearValue p.2 x) :
    let r := residue x (part x D k) p
    r.1 ≤ (B + m * B) * (B + 1) ∧ r.2 ≤ (B + m * B) * (B + 1) := by
  have hq := quot_le x ha hb
  obtain ⟨a, b⟩ := approx x hk ha
  obtain ⟨c, d⟩ := approx x hk hb
  have u := Nat.mul_le_mul_right (quot x p) a
  have v := Nat.mul_le_mul_right (quot x p) b
  simp only [Nat.add_mul, Nat.mul_assoc, he] at u v
  have l := Nat.mul_le_mul_left D (Nat.mul_le_mul_left B hq)
  have t := Nat.mul_le_mul_left D (Nat.mul_le_mul_left (m * B) hq)
  have hd : 0 < D := by omega
  simp only [residue, Nat.sub_le_iff_le_add]
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hd <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at * <;> omega

private lemma shift (v : List ℕ) (x a b y : Fin m → ℕ)
    (h : ∀ j, y j + b j = x j + a j) :
    linearValue v y + linearValue v b = linearValue v x + linearValue v a := by
  unfold linearValue
  rw [add_add_add_comm, add_add_add_comm (v.getD 0 0) (∑ j : Fin m, _ * x j),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← Nat.mul_add, h, Nat.mul_add])

private lemma preserve (x a b y : Fin m → ℕ) (p : Row)
    (h : ∀ j, y j + b j = x j + a j)
    (he : linearValue p.1 x * quot x p = linearValue p.2 x)
    (hr : residue x a p = residue x b p) :
    linearValue p.1 y ∣ linearValue p.2 y := by
  refine ⟨quot x p, ?_⟩
  have h₁ := congrArg (· * quot x p) (shift p.1 x a b y h)
  rw [Nat.add_mul, Nat.add_mul, he] at h₁
  have h₂ := shift p.2 x a b y h
  simp only [residue, Prod.mk.injEq] at hr
  omega

-- For each coordinate use its value as denominator. That coordinate then records
-- the numerator exactly, so two distinct numerators give a strict improvement.
private lemma small {ps : List Row}
    (hg : ∀ p ∈ ps, Good m B p.1 ∧ Good m B p.2)
    (hf : SimultaneousDivisibilityFeasible (m, ps)) :
    ∃ x : Fin m → ℕ, (∀ j, 0 < x j) ∧ (∀ p ∈ ps, linearValue p.1 x ∣ linearValue p.2 x) ∧
      ∀ j, x j ≤ (((B + m * B) * (B + 1) + 1) ^ 2) ^ ps.length := by
  classical
  let ok (x : Fin m → ℕ) := (∀ j, 0 < x j) ∧ ∀ p ∈ ps, linearValue p.1 x ∣ linearValue p.2 x
  have hex : ∃ s, ∃ x, ok x ∧ (∑ j, x j) = s := by
    obtain ⟨x, hx⟩ := hf
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, ⟨hx, hd⟩, hs⟩ := Nat.find_spec hex
  refine ⟨x, hx, hd, fun j => ?_⟩
  let D := x j
  let R := (B + m * B) * (B + 1) + 1
  have he (p) (hp : p ∈ ps) : linearValue p.1 x * quot x p = linearValue p.2 x :=
    Nat.mul_div_cancel' (hd p hp)
  let sig (k : Fin D) (i : Fin ps.length) : Fin R × Fin R :=
    let g := hg _ (ps.get_mem i)
    let h := residue_bound x k.isLt g.1 g.2 (he _ (ps.get_mem i))
    (⟨_, Nat.lt_succ_of_le h.1⟩, ⟨_, Nat.lt_succ_of_le h.2⟩)
  have ne (k l : Fin D) (hlt : k < l) (eq : sig k = sig l) : False := by
    let a := part x D k
    let b := part x D l
    let y := fun i => x i + a i - b i
    have hb (i) : b i < x i := by
      apply (Nat.div_lt_iff_lt_mul (hx j)).mpr
      rw [Nat.mul_comm (x i)]
      exact Nat.mul_lt_mul_of_pos_right l.isLt (hx i)
    have hy : ok y := by
      refine ⟨fun i => by have := hb i; unfold y; omega, fun p hp =>
        preserve x a b y p (fun i => Nat.sub_add_cancel (by have := hb i; omega)) (he p hp) ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact congrArg (fun z : Fin R × Fin R => (z.1.val, z.2.val)) (congrFun eq i)
    have lt : (∑ i, y i) < ∑ i, x i := by
      apply Finset.sum_lt_sum
      · intro i _
        have hab : a i ≤ b i := Nat.div_le_div_right (Nat.mul_le_mul_right _ hlt.le)
        unfold y
        omega
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        have ha : a j = k.val := Nat.mul_div_cancel _ (hx j)
        have hc : b j = l.val := Nat.mul_div_cancel _ (hx j)
        unfold y
        omega
    exact Nat.find_min hex (lt.trans_eq hs) ⟨y, hy, rfl⟩
  have inj : Function.Injective sig := by
    intro k l eq
    rcases lt_trichotomy k l with h | h | h
    · exact (ne k l h eq).elim
    · exact h
    · exact (ne l k h eq.symm).elim
  simpa [D, R, Fintype.card_fun, pow_two] using Fintype.card_le_of_injective sig inj

/-! ### The verifier -/

private def vec (m : ℕ) (xs : List ℕ) (j : Fin m) := xs.getD j.val 0

-- Iterate over the supplied values, not over the binary variable count.
private def value (v xs : List ℕ) :=
  v.getD 0 0 + ((List.range xs.length).map fun j => v.getD (j + 1) 0 * xs.getD j 0).sum

private lemma value_eq (v : List ℕ) {xs : List ℕ} (hx : xs.length = m) :
    value v xs = linearValue v (vec m xs) := by
  rw [value, hx, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  rfl

private def check (n : ℕ) (z : Inst × (List ℕ × List ℕ)) : Bool :=
  let i := z.1
  let xs := z.2.1
  let qs := z.2.2
  let wf : Decidable (WellFormed n i) := by unfold WellFormed; infer_instance
  decide (WellFormed n i ∧ xs.length = i.1 ∧ (∀ a ∈ xs, 0 < a) ∧
    i.2.length = qs.length ∧ ∀ r ∈ i.2.zip qs, value r.1.1 xs * r.2 = value r.1.2 xs)

attribute [local fun_prop] PolyRaw.zip PolyRaw.listSum in
private lemma polyCheck (n : ℕ) : PolyRaw (check n) := by
  unfold check WellFormed value
  simp only [Bool.decide_and, List.decide_forall_mem]
  fun_prop

private lemma sound {n : ℕ} {ps : List Row} {xs qs : List ℕ}
    (h : check n ((m, ps), (xs, qs))) :
    WellFormed n (m, ps) ∧ SimultaneousDivisibilityFeasible (m, ps) := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hl, hpos, he, hall⟩ := h
  refine ⟨hw, vec m xs, fun j => ?_, fun p hp => ?_⟩
  · have hj : j.val < xs.length := hl.symm ▸ j.isLt
    simpa [vec, List.getD, hj] using hpos _ (List.getElem_mem hj)
  · rw [← List.map_fst_zip he.le] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rw [← value_eq _ hl, ← value_eq _ hl]
    exact ⟨r.2, (hall r hr).symm⟩

/-! ### A short certificate for each yes-instance with `n ≥ 5` rows -/

private lemma range_bound (hm : m + 1 ≤ B) (hb : 2 ≤ B) :
    (B + m * B) * (B + 1) + 1 ≤ B ^ 4 := by
  have ht : B + m * B ≤ B ^ 2 := by
    simpa [Nat.add_mul, pow_two, Nat.add_comm] using Nat.mul_le_mul_right B hm
  have hu : B + 2 ≤ B ^ 2 := by
    rw [pow_two]
    exact (show B + 2 ≤ 2 * B by omega).trans (Nat.mul_le_mul_right B hb)
  calc
    _ ≤ B ^ 2 * (B + 1) + B ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ht) (by omega)
    _ = B ^ 2 * (B + 2) := by ring
    _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ hu
    _ = B ^ 4 := (pow_add B 2 2).symm

private noncomputable def budget (n : ℕ) : Polynomial ℕ :=
  let L := Polynomial.X
  let bits := L * Polynomial.C 4 * Polynomial.C 2 * Polynomial.C n + 1
  Polynomial.C 2 * (L * (Polynomial.C 2 * bits + 1)) + 1 +
    Polynomial.C n * (Polynomial.C 2 * (L + 1) + 1)

private lemma complete {ps : List Row} {n : ℕ} (hn : 5 ≤ n)
    (hw : WellFormed n (m, ps)) (hf : SimultaneousDivisibilityFeasible (m, ps)) :
    ∃ w : List ℕ × List ℕ, check n ((m, ps), w) ∧
      (bitEncode w).length ≤ (budget n).eval (bitEncode (m, ps)).length := by
  let L := (bitEncode (m, ps)).length
  let B := 2 ^ L
  have hlen : ps.length = n := hw.1
  have good (v : List ℕ) (hl : (bitEncode v).length ≤ L)
      (hv : v.length = m + 1) (hp : ∀ a ∈ v, 0 < a) : Good m B v := by
    refine ⟨hv, fun a ha => ⟨hp a ha, Nat.le_of_lt (Nat.size_le.mp ?_)⟩⟩
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_mem_le ha).trans hl
  have row (p) (hp : p ∈ ps) : m + 1 ≤ L ∧ Good m B p.1 ∧ Good m B p.2 := by
    have hl := (PolyRaw.length_encode_mem_le hp).trans (PolyRaw.length_encode_snd_le (m, ps))
    have ha := (PolyRaw.length_encode_fst_le p).trans hl
    obtain ⟨ea, eb, pa, pb⟩ := hw.2 p hp
    exact ⟨ea ▸ (PolyRaw.length_le_encode_list p.1).trans ha, good _ ha ea pa,
      good _ ((PolyRaw.length_encode_snd_le p).trans hl) eb pb⟩
  have hm : m + 1 ≤ L := (row _ (List.getElem_mem (l := ps) (n := 0) (by omega))).1
  have hb : L < B := Nat.lt_two_pow_self
  have hg := fun p hp => (row p hp).2
  obtain ⟨y, hy, hd, hs⟩ := small hg hf
  let xs := List.ofFn y
  let qs := ps.map (quot y)
  have hxs : xs.length = m := List.length_ofFn
  refine ⟨(xs, qs), ?_, ?_⟩
  · simp only [check, decide_eq_true_eq]
    refine ⟨hw, hxs, ?_, by simp [qs], ?_⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hy j
    · have hz : ps.zip qs = ps.map (fun p => (p, quot y p)) := by
        simpa [qs] using (List.zip_map' (f := id) (g := quot y) (l := ps))
      rw [hz]
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have e : vec m xs = y := by funext j; simp [vec, xs, List.getD, j.isLt]
      rw [value_eq _ hxs, value_eq _ hxs, e]
      exact Nat.mul_div_cancel' (hd p hp)
  · have hx := list_nat_encode_length_le xs (L * 4 * 2 * n + 1) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hh := (hs j).trans (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (range_bound (m := m) (B := B) (by omega) (by omega)) 2) ps.length)
      rw [hlen] at hh
      unfold B at hh
      rw [← pow_mul, ← pow_mul, ← pow_mul] at hh
      exact (Nat.size_le_size hh).trans (by simp only [Nat.size_pow, Nat.mul_assoc, le_refl]))
    have hq := list_nat_encode_length_le qs (L + 1) (by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le_size (quot_le y (hg p hp).1 (hg p hp).2)).trans (by
        unfold B
        rw [Nat.size_pow]))
    rw [PolyRaw.length_encode_prod]
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [show qs.length = n by simp [qs, hlen]] at hq
    have hxl := hx.trans (Nat.mul_le_mul_right _ (show xs.length ≤ L by omega))
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hxl) 1) hq

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- **SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5`
of divisibilities.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem simultaneousDivisibilityFixedN_mem_NP (n : ℕ) (hn : 5 ≤ n) :
    simultaneousDivisibilityFixedNDec n ∈ Cslib.Complexity.NP
    := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hc' := polyCanonical_prod hc hc
  have hd' := polyDecodable_prod hd hd
  refine mem_NP_of_polyRaw (P := fun i => WellFormed n i ∧ SimultaneousDivisibilityFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc'))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd')) hc' hd' ?_ (polyCheck n)
    (fun _ _ h => sound h) (budget n) (fun _ h => complete hn h.1 h.2)
  intro x
  cases hi : bitDecode (α := Inst) x <;> simp [simultaneousDivisibilityFixedNDec, hi]

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN
