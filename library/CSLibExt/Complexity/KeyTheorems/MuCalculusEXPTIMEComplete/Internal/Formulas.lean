/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
public import CSLibExt.Logics.Modal.MuCalculusEncoding
import Mathlib.Data.Nat.Bitwise

/-!
# Formulas about binary numbers

Finite conjunctions and disjunctions, literals, and formulas that compare the numbers whose binary
digits are given by atoms (`isNum`, `isNotNum`, `ltNum`), pass a digit on to marked successors
(`copyTo`), or hold at all reachable worlds (`always`), with their meaning in a Kripke model.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus SuccinctCircuitValueEXPComplete

/-! ### Numbers with given digits -/

-- The number below `2 ^ n` with the binary digits `f 0, …, f (n - 1)`.
@[nolint docBlame]
def num (n : ℕ) (f : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin n => f i

theorem scvBitsToNum_map_range (n : ℕ) (f : ℕ → Bool) :
    scvBitsToNum ((List.range n).map f) = num n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := ih (f ∘ Nat.succ)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, scvBitsToNum, h, num, num,
      Nat.ofBits_succ, Nat.add_comm]
    cases h : f 0 <;> simp [h, Function.comp_def]

theorem num_lt (n : ℕ) (f : ℕ → Bool) : num n f < 2 ^ n := Nat.ofBits_lt_two_pow _

theorem testBit_num (n : ℕ) (f : ℕ → Bool) (b : ℕ) :
    (num n f).testBit b = (decide (b < n) && f b) := by
  by_cases hb : b < n <;> simp [num, Nat.testBit_ofBits, hb]

theorem num_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ b < n, f b = g b) : num n f = num n g :=
  congrArg Nat.ofBits (funext fun b => h b b.isLt)

theorem num_eq_iff {n : ℕ} {f : ℕ → Bool} {k : ℕ} (hk : k < 2 ^ n) :
    num n f = k ↔ ∀ b < n, f b = k.testBit b := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl b hb
    simp [testBit_num, hb]
  · rw [num_congr h, num, Nat.ofBits_testBit, Nat.mod_eq_of_lt hk]

private theorem num_lt_num {n k : ℕ} {f g : ℕ → Bool} (hk : k < n) (hf : f k = false)
    (hg : g k = true) (h : ∀ k' < n, k < k' → f k' = g k') : num n f < num n g := by
  refine Nat.lt_of_testBit k (by simp [testBit_num, hf]) (by simp [testBit_num, hk, hg])
    fun k' hk' => ?_
  rw [testBit_num, testBit_num]
  by_cases hn : k' < n
  · rw [h k' hn hk']
  · simp [hn]

private theorem num_lt_num_iff {n : ℕ} {f g : ℕ → Bool} : num n f < num n g ↔
    ∃ k < n, f k = false ∧ g k = true ∧ ∀ k' < n, k < k' → f k' = g k' := by
  refine ⟨fun h => ?_, fun ⟨k, hk, hf, hg, h⟩ => num_lt_num hk hf hg h⟩
  -- The last digit in which the two numbers differ decides.
  obtain ⟨k, hk, hmax⟩ : ∃ k ∈ {k ∈ Finset.range n | f k ≠ g k},
      ∀ k' ∈ {k ∈ Finset.range n | f k ≠ g k}, k' ≤ k := by
    refine Finset.exists_max_image _ id (Finset.nonempty_iff_ne_empty.mpr fun hc => ?_)
    refine h.ne (num_congr fun b hb => ?_)
    simpa [hb] using Finset.filter_eq_empty_iff.mp hc (Finset.mem_range.mpr hb)
  simp only [Finset.mem_filter, Finset.mem_range, and_imp] at hk hmax
  have hmax (k' : ℕ) (hk' : k' < n) (hkk' : k < k') : f k' = g k' :=
    not_not.mp fun hc => (hmax k' hk' hc).not_gt hkk'
  cases hf : f k with
  | false => exact ⟨k, hk.1, hf, by simpa [hf] using hk.2, hmax⟩
  | true => exact absurd h (num_lt_num hk.1 (by simpa [hf] using hk.2) hf
      fun k' hk' hkk' => (hmax k' hk' hkk').symm).not_gt

/-! ### Formulas and their meaning -/

-- Formulas over the atoms `0, 1, …`.
@[nolint docBlame]
abbrev Fm := MuFormula ℕ

-- The conjunction of the formulas `F k` for the entries `k` of a list.
@[nolint docBlame]
def allOf {κ : Type} (l : List κ) (F : κ → Fm) : Fm := l.foldr (fun k φ => .and (F k) φ) .top

-- The disjunction of the formulas `F k` for the entries `k` of a list.
@[nolint docBlame]
def anyOf {κ : Type} (l : List κ) (F : κ → Fm) : Fm := l.foldr (fun k φ => .or (F k) φ) .bot

-- The atom `a` if `s` is true, and its negation otherwise.
@[nolint docBlame]
def lit (a : ℕ) (s : Bool) : Fm := if s then .atom a else .natom a

-- The digits given by the atoms `a 0, …, a (n - 1)` are those of `k`.
@[nolint docBlame]
def isNum (n : ℕ) (a : ℕ → ℕ) (k : ℕ) : Fm := allOf (List.range n) fun b => lit (a b) (k.testBit b)

-- The digits given by the atoms `a 0, …, a (n - 1)` are not those of `k`.
@[nolint docBlame]
def isNotNum (n : ℕ) (a : ℕ → ℕ) (k : ℕ) : Fm :=
  anyOf (List.range n) fun b => lit (a b) (!k.testBit b)

-- The atom `a` is equivalent to `φ`, where `ψ` is equivalent to the negation of `φ`.
@[nolint docBlame]
def defines (a : ℕ) (φ ψ : Fm) : Fm := .or (.and (lit a true) φ) (.and (lit a false) ψ)

-- The atoms `a` and `b` are equivalent.
@[nolint docBlame]
def iffOf (a b : ℕ) : Fm := defines a (lit b true) (lit b false)

-- The number with the digits `a 0, …, a (n - 1)` is smaller than the one with the digits
-- `b 0, …, b (n - 1)`.
@[nolint docBlame]
def ltNum (n : ℕ) (a b : ℕ → ℕ) : Fm :=
  anyOf (List.range n) fun k => .and (lit (a k) false) (.and (lit (b k) true)
    (allOf (List.range n) fun k' => if k < k' then iffOf (a k') (b k') else .top))

-- At every successor with the mark `m`, the atom `q` has the value `s`.
@[nolint docBlame]
def atMarked (m q : ℕ) (s : Bool) : Fm := .box (.or (lit m false) (lit q s))

-- At every successor with the mark `m`, the atom `q` holds if and only if the literal of the atom
-- `a` with the sign `s` holds here.
@[nolint docBlame]
def copyTo (m a : ℕ) (s : Bool) (q : ℕ) : Fm :=
  .or (.and (lit a s) (atMarked m q true)) (.and (lit a (!s)) (atMarked m q false))

-- For closed `φ`, the formula `φ` holds at all reachable worlds.
@[nolint docBlame]
def always (φ : Fm) : Fm := .nu (.and φ (.box (.var 0)))

section Meaning

variable {W : Type} (M : KripkeModel W ℕ)

open Classical in
-- The truth value of the atom `a` at the world `w`.
@[nolint docBlame]
noncomputable def value (w : W) (a : ℕ) : Bool := decide (M.valuation w a)

variable {M} {env : ℕ → W → Prop} {w : W}

theorem sat_allOf {κ : Type} {l : List κ} {F : κ → Fm} :
    sat M env (allOf l F) w ↔ ∀ k ∈ l, sat M env (F k) w := by
  induction l with
  | nil => simp [allOf]
  | cons k l ih => simpa [allOf] using fun _ => ih

theorem sat_anyOf {κ : Type} {l : List κ} {F : κ → Fm} :
    sat M env (anyOf l F) w ↔ ∃ k ∈ l, sat M env (F k) w := by
  induction l with
  | nil => simp [anyOf]
  | cons k l ih =>
    have : sat M env (anyOf (k :: l) F) w ↔ sat M env (F k) w ∨ sat M env (anyOf l F) w := Iff.rfl
    simp [this, ih]

@[simp] theorem sat_lit {a : ℕ} {s : Bool} : sat M env (lit a s) w ↔ value M w a = s := by
  cases s <;> simp [lit, value]

theorem sat_isNum {n k : ℕ} {a : ℕ → ℕ} (hk : k < 2 ^ n) :
    sat M env (isNum n a k) w ↔ num n (fun b => value M w (a b)) = k := by
  simp [isNum, sat_allOf, num_eq_iff hk]

theorem sat_isNotNum {n k : ℕ} {a : ℕ → ℕ} (hk : k < 2 ^ n) :
    sat M env (isNotNum n a k) w ↔ num n (fun b => value M w (a b)) ≠ k := by
  rw [ne_eq, num_eq_iff hk]
  simp [isNotNum, sat_anyOf, Bool.eq_not]

theorem sat_defines {a : ℕ} {φ ψ : Fm} {s : Bool} (h₁ : sat M env φ w ↔ s = true)
    (h₂ : sat M env ψ w ↔ s = false) : sat M env (defines a φ ψ) w ↔ value M w a = s := by
  simp only [defines, sat_or, sat_and, sat_lit, h₁, h₂]
  cases value M w a <;> cases s <;> simp

theorem sat_iffOf {a b : ℕ} : sat M env (iffOf a b) w ↔ value M w a = value M w b :=
  sat_defines sat_lit sat_lit

theorem sat_ltNum {n : ℕ} {a b : ℕ → ℕ} : sat M env (ltNum n a b) w ↔
    num n (fun k => value M w (a k)) < num n (fun k => value M w (b k)) := by
  rw [num_lt_num_iff]
  simp only [ltNum, sat_anyOf, sat_and, sat_lit, sat_allOf, List.mem_range]
  refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun k' _ => ?_
  by_cases h : k < k' <;> simp [h, sat_iffOf]

theorem sat_atMarked {m q : ℕ} {s : Bool} : sat M env (atMarked m q s) w ↔
    ∀ v, M.rel w v → value M v m = true → value M v q = s := by
  simp [atMarked, imp_iff_not_or]

theorem sat_copyTo {m a q : ℕ} {s : Bool} : sat M env (copyTo m a s q) w ↔
    ∀ v, M.rel w v → value M v m = true → value M v q = (value M w a == s) := by
  simp only [copyTo, sat_or, sat_and, sat_atMarked, sat_lit]
  cases value M w a <;> cases s <;> simp

theorem sat_always {φ : Fm} (hφ : φ.Closed) :
    sat M env (always φ) w ↔ ∀ v, Relation.ReflTransGen M.rel w v → sat M env φ v := by
  have he (e e' : ℕ → W → Prop) : sat M e φ = sat M e' φ := sat_closed_env M φ 0 hφ (by simp)
  constructor
  · rintro ⟨T, hT, hw⟩ v hv
    suffices T v from he _ _ ▸ (hT v this).1
    induction hv with
    | refl => exact hw
    | tail _ hr ih => exact (hT _ ih).2 _ hr
  · intro h
    refine ⟨fun v => Relation.ReflTransGen M.rel w v, fun v hv => ⟨he _ _ ▸ h v hv, fun u hu =>
      hv.tail hu⟩, .refl⟩

end Meaning

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
