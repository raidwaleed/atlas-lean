/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS with B = 128 and C = 127

The reduction composes SAT → 3SAT → MONOTONE 3-SAT, using a reduction to MONOTONE 3-SAT whose
decodable outputs are well formed, so every clause has exactly three literals. For a formula with
`m` clauses let `w = 3m + 43`. The program has `2w + 6m` instructions and the memory bound exceeds
this count by `w + 2m`.

* *Variable regions.* For `j < w`, instruction `2j` refers to itself and instruction `2j + 1`
  refers to `I_{2j} + 128`. The latter is short only if a gap follows instruction `2j`, so every
  region contains a gap. A variable is true when its region has the gap after its first
  instruction. The variable `v` uses the region of its first occurrence in the formula.
* *Clause blocks.* Clause `k` gets six instructions. The first three test its literals against
  the second instruction of a variable region. The fourth and fifth refer to `I_p + 131` and
  `I_p + 132`, where `p` is the first instruction of the block. These force gaps of total size at
  least two after the block's first five instructions. The sixth refers to `I_{p+3} - 125`. It is
  short only if no gap follows the fourth or the fifth instruction.

Since the region and block lower bounds use up the whole memory, every feasible layout is exact:
each region has gaps of total size one, the gaps after each block's literal tests have total size
two, and no other instruction is followed by a gap. One literal test then has no gap after it, at
a known address. Its span decides its literal, at the boundary of the window `(-127, 128)`.
Conversely, a satisfying assignment gives the layout that leaves out the gap after one true literal
per clause.

Polynomial time: the program is a list map over a range whose length is linear in the input
length, with fixed arithmetic per index (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open CodeGenerationWithAddressExpressions (IsAddressExpr addressValue
  CodeGenerationWithAddressExpressionsFeasible)
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

/-! ### Layouts as address maps on all of `ℕ` -/

/-- The value of an address expression when instruction `j` sits at address `F j`. -/
private def val (F : ℕ → ℕ) (e : ℕ × ℕ × ℕ) : ℤ :=
  if e.1 = 0 then F e.2.1 else if e.1 = 1 then (F e.2.1 : ℤ) + e.2.2
  else if e.1 = 2 then (F e.2.1 : ℤ) - e.2.2 else e.2.2

/-- Instruction `i` with expression `e` can be short: its span lies in `(-127, 128)`. -/
private def Near (F : ℕ → ℕ) (i : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  -127 < (F i : ℤ) - val F e ∧ (F i : ℤ) - val F e < 128

/-- `F` lays out the `N` instructions `I 0, …, I (N - 1)` in `{1, …, M}`, with `F N = M + 1`. -/
private def Fits (N M : ℕ) (I : ℕ → ℕ × ℕ × ℕ) (F : ℕ → ℕ) : Prop :=
  1 ≤ F 0 ∧ F N = M + 1 ∧
    ∀ i < N, F i + 1 ≤ F (i + 1) ∧ (Near F i (I i) ∨ F i + 2 ≤ F (i + 1))

private theorem val_label (F : ℕ → ℕ) (a : ℕ) : val F (0, a, 0) = F a := rfl

private theorem val_add (F : ℕ → ℕ) (a k : ℕ) : val F (1, a, k) = (F a : ℤ) + k := rfl

private theorem val_sub (F : ℕ → ℕ) (a k : ℕ) : val F (2, a, k) = (F a : ℤ) - k := rfl

private theorem gap {N M : ℕ} {I : ℕ → ℕ × ℕ × ℕ} {F : ℕ → ℕ} (h : Fits N M I F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ N) : F a + (b - a) ≤ F b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := ih (by omega) (by omega)
    have h₂ := (h.2.2 (a + d) (by omega)).1
    rw [← Nat.add_assoc]
    omega

private theorem value_eq {N : ℕ} {I : ℕ → ℕ × ℕ × ℕ} (hI : ∀ i < N, (I i).2.1 < N) (F : ℕ → ℕ)
    (x : Fin ((List.range N).map I).length) :
    addressValue ((List.range N).map I) (fun j => F j.val) x = val F (I x.val) := by
  have hx : x.val < N := by simpa using x.isLt
  have he : ((List.range N).map I)[x] = I x.val := by simp
  have hj : (I x.val).2.1 < ((List.range N).map I).length := by simpa using hI _ hx
  unfold addressValue val
  simp only [he, hj, dite_true]

private theorem feasible_iff {N M : ℕ} {I : ℕ → ℕ × ℕ × ℕ} (hI : ∀ i < N, (I i).2.1 < N) :
    CodeGenerationWithAddressExpressionsFeasible ((List.range N).map I, 128, 127, M) ↔
      ∃ F, Fits N M I F := by
  simp only [CodeGenerationWithAddressExpressionsFeasible]
  have hlen : ((List.range N).map I).length = N := by simp
  constructor
  · rintro ⟨f, hrange, -, hmono, h⟩
    let F (i : ℕ) : ℕ := if hi : i < ((List.range N).map I).length then f ⟨i, hi⟩ else M + 1
    have hf (i : Fin ((List.range N).map I).length) : F i.val = f i := by
      simp only [F, dite_eq_left i.isLt, Fin.eta]
    have hF : (fun j : Fin ((List.range N).map I).length => F j.val) = f := funext hf
    refine ⟨F, ?_, by simp [F, hlen], fun i hi => ?_⟩
    · by_cases h0 : 0 < ((List.range N).map I).length
      · rw [hf ⟨0, h0⟩]
        exact (hrange _).1
      · simp only [F, dite_eq_right h0]
        omega
    · have hi' : i < ((List.range N).map I).length := by rw [hlen]; exact hi
      have hFi : F i = f ⟨i, hi'⟩ := hf ⟨i, hi'⟩
      have hstep : F i + 1 ≤ F (i + 1) := by
        by_cases hn : i + 1 < ((List.range N).map I).length
        · rw [hFi, hf ⟨i + 1, hn⟩]
          exact hmono ⟨i, hi'⟩ ⟨i + 1, hn⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        · have hlast : F (i + 1) = M + 1 := by simp only [F, dite_eq_right hn]
          rw [hlast, hFi]
          exact Nat.succ_le_succ (hrange _).2
      refine ⟨hstep, ?_⟩
      have hx := h ⟨i, hi'⟩
      rw [← hF, value_eq hI F ⟨i, hi'⟩] at hx
      simp only at hx
      rcases hx with ⟨h₁, h₂⟩ | ⟨hm, hn⟩
      · left
        exact ⟨by push_cast at h₁; exact h₁, by push_cast at h₂; exact h₂⟩
      · right
        by_contra! hlt
        have heq : F (i + 1) = F i + 1 := by omega
        by_cases hn' : i + 1 < ((List.range N).map I).length
        · exact hn ⟨⟨i + 1, hn'⟩, heq⟩
        · have hlast : F (i + 1) = M + 1 := by simp only [F, dite_eq_right hn']
          omega
  · rintro ⟨F, hF⟩
    let f (i : Fin ((List.range N).map I).length) : ℕ := F i.val
    have hm : StrictMono f := by
      intro i j hij
      have hj : j.val < N := by simpa using j.isLt
      have h' := gap hF (a := i.val) (b := j.val) hij.le hj.le
      have hij' : i.val < j.val := hij
      change F i.val < F j.val
      omega
    refine ⟨f, fun i => ?_, hm.injective, fun _ _ h => hm h, fun i => ?_⟩
    · have hi : i.val < N := by simpa using i.isLt
      have h₁ := gap hF (a := 0) (b := i.val) (Nat.zero_le _) hi.le
      have h₂ := gap hF (a := i.val) (b := N) hi.le le_rfl
      have h₃ := hF.1
      have h₄ := hF.2.1
      change 1 ≤ F i.val ∧ F i.val ≤ M
      omega
    · have hi : i.val < N := by simpa using i.isLt
      rw [value_eq hI F i]
      rcases (hF.2.2 i.val hi).2 with ⟨h₁, h₂⟩ | hl
      · left
        exact ⟨by push_cast; exact h₁, by push_cast; exact h₂⟩
      · right
        refine ⟨?_, ?_⟩
        · have h₂ := gap hF (a := i.val + 1) (b := N) (by omega) le_rfl
          have h₃ := hF.2.1
          change F i.val + 1 ≤ M
          omega
        · rintro ⟨j, hj⟩
          change F j.val = F i.val + 1 at hj
          have hjN : j.val < N := by simpa using j.isLt
          by_cases hji : j.val ≤ i.val
          · have := gap hF hji hi.le
            omega
          · have := gap hF (a := i.val + 1) (b := j.val) (by omega) hjN.le
            omega

/-! ### The construction -/

/-- The variables of `φ`, one entry per literal occurrence, in order. -/
private def occVars (φ : CNF) : List ℕ := φ.flatMap fun c => c.map Prod.fst

/-- The number of variable regions: three per clause, and 43 spare ones that keep every offset of
a literal test positive. -/
private def width (φ : CNF) : ℕ := 3 * φ.length + 43

/-- The region of the variable `v`: the position of its first occurrence in `occVars φ`. -/
private def slot (φ : CNF) (v : ℕ) : ℕ := (occVars φ).idxOf v

/-- Literal `t` of clause `k`. -/
private def lit (φ : CNF) (k t : ℕ) : ℕ × Bool := (φ.getD k []).getD t (0, false)

/-- In an exact layout, the span from the second instruction of the region of literal `t` of clause
`k` to the literal test `t` of block `k`, when no gap follows that test and the variable is true. -/
private def target (φ : CNF) (k t : ℕ) : ℕ :=
  3 * width φ + 8 * k + 2 * t - 3 * slot φ (lit φ k t).1 - 2

/-- The literal test `t` of clause `k`: short exactly when the literal is true, in an exact layout
where no gap follows it. -/
private def litCheck (φ : CNF) (k t : ℕ) : ℕ × ℕ × ℕ :=
  (1, 2 * slot φ (lit φ k t).1 + 1,
    if (lit φ k t).2 then target φ k t - 127 else target φ k t + 127)

/-- The clause block of instruction `x` (for `x ≥ 2 * width φ`). -/
private def blk (q : CNF × ℕ) : ℕ := (q.2 - 2 * width q.1) / 6

/-- The position of instruction `x` within its clause block. -/
private def pos (q : CNF × ℕ) : ℕ := q.2 - 2 * width q.1 - 6 * blk q

/-- The address expression of instruction `x`. -/
private def instr (φ : CNF) (x : ℕ) : ℕ × ℕ × ℕ :=
  if x < 2 * width φ then
    if x - 2 * (x / 2) = 0 then (0, x, 0) else (1, x - 1, 128)
  else if pos (φ, x) < 3 then litCheck φ (blk (φ, x)) (pos (φ, x))
  else if pos (φ, x) = 3 then (1, x - 3, 131)
  else if pos (φ, x) = 4 then (1, x - 4, 132) else (2, x - 2, 125)

/-- The number of instructions. -/
private def size (φ : CNF) : ℕ := 2 * width φ + 6 * φ.length

/-- The memory bound. -/
private def memory (φ : CNF) : ℕ := 3 * width φ + 8 * φ.length

/-- The reduction on decoded instances. -/
private def gadgetInstance (i : MonotoneThreeSatInstance) :
    CodeGenerationWithAddressExpressionsFixedBoundsInstance :=
  ((List.range (size i.2)).map (instr i.2), memory i.2)

private theorem instr_even (φ : CNF) {j : ℕ} (hj : j < width φ) :
    instr φ (2 * j) = (0, 2 * j, 0) := by
  have h₁ : 2 * j < 2 * width φ := by omega
  have h₂ : 2 * j - 2 * (2 * j / 2) = 0 := by omega
  rw [instr, ite_eq_left h₁, ite_eq_left h₂]

private theorem instr_odd (φ : CNF) {j : ℕ} (hj : j < width φ) :
    instr φ (2 * j + 1) = (1, 2 * j, 128) := by
  have h₁ : 2 * j + 1 < 2 * width φ := by omega
  have h₂ : ¬ (2 * j + 1 - 2 * ((2 * j + 1) / 2) = 0) := by omega
  rw [instr, ite_eq_left h₁, ite_eq_right h₂]
  simp

private theorem blk_pos (φ : CNF) (k : ℕ) {t : ℕ} (ht : t < 6) :
    blk (φ, 2 * width φ + 6 * k + t) = k ∧ pos (φ, 2 * width φ + 6 * k + t) = t := by
  have h : blk (φ, 2 * width φ + 6 * k + t) = k := by simp only [blk]; omega
  exact ⟨h, by simp only [pos, h]; omega⟩

private theorem instr_lit (φ : CNF) (k : ℕ) {t : ℕ} (ht : t < 3) :
    instr φ (2 * width φ + 6 * k + t) = litCheck φ k t := by
  obtain ⟨hb, hp⟩ := blk_pos φ k (show t < 6 by omega)
  have h₁ : ¬ (2 * width φ + 6 * k + t < 2 * width φ) := by omega
  rw [instr, ite_eq_right h₁, hb, hp, ite_eq_left ht]

private theorem instr_check (φ : CNF) (k : ℕ) :
    instr φ (2 * width φ + 6 * k + 3) = (1, 2 * width φ + 6 * k, 131) ∧
      instr φ (2 * width φ + 6 * k + 4) = (1, 2 * width φ + 6 * k, 132) ∧
      instr φ (2 * width φ + 6 * k + 5) = (2, 2 * width φ + 6 * k + 3, 125) := by
  obtain ⟨-, p₃⟩ := blk_pos φ k (show 3 < 6 by omega)
  obtain ⟨-, p₄⟩ := blk_pos φ k (show 4 < 6 by omega)
  obtain ⟨-, p₅⟩ := blk_pos φ k (show 5 < 6 by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [instr, ite_eq_right (show ¬ (2 * width φ + 6 * k + 3 < 2 * width φ) by omega), p₃]
    simp
  · rw [instr, ite_eq_right (show ¬ (2 * width φ + 6 * k + 4 < 2 * width φ) by omega), p₄]
    simp
  · rw [instr, ite_eq_right (show ¬ (2 * width φ + 6 * k + 5 < 2 * width φ) by omega), p₅]
    simp

private theorem cases_lt {φ : CNF} {x : ℕ} (hx : x < size φ) :
    (∃ j < width φ, x = 2 * j) ∨ (∃ j < width φ, x = 2 * j + 1) ∨
      ∃ k < φ.length, ∃ t < 6, x = 2 * width φ + 6 * k + t := by
  have hN : size φ = 2 * width φ + 6 * φ.length := rfl
  by_cases h : x < 2 * width φ
  · by_cases he : x % 2 = 0
    · exact Or.inl ⟨x / 2, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨x / 2, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨(x - 2 * width φ) / 6, by omega, (x - 2 * width φ) % 6, by omega,
      by omega⟩)

private theorem lit_mem {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) {k t : ℕ} (hk : k < φ.length)
    (ht : t < 3) : lit φ k t ∈ φ[k] := by
  have ht' : t < φ[k].length := by rw [h3 _ (List.getElem_mem hk)]; exact ht
  rw [lit, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ ht']
  exact List.getElem_mem ht'

private theorem slot_lt {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) {k t : ℕ} (hk : k < φ.length)
    (ht : t < 3) : slot φ (lit φ k t).1 < 3 * φ.length := by
  have hlen : ∀ ψ : CNF, (∀ c ∈ ψ, c.length = 3) → (occVars ψ).length = 3 * ψ.length := by
    intro ψ hψ
    induction ψ with
    | nil => rfl
    | cons c ψ ih =>
      have hc := hψ c (by simp)
      have ht := ih fun d hd => hψ d (by simp [hd])
      simp only [occVars, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons] at ht ⊢
      rw [ht, hc]
      ring
  have hv : (lit φ k t).1 ∈ occVars φ :=
    List.mem_flatMap.mpr ⟨φ[k], List.getElem_mem hk, List.mem_map.mpr ⟨_, lit_mem h3 hk ht, rfl⟩⟩
  exact hlen φ h3 ▸ List.idxOf_lt_length_of_mem hv

private theorem instr_good {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) {x : ℕ} (hx : x < size φ) :
    IsAddressExpr (size φ) (instr φ x) := by
  have hN : size φ = 2 * width φ + 6 * φ.length := rfl
  have hW : width φ = 3 * φ.length + 43 := rfl
  rcases cases_lt hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, t, ht, rfl⟩
  · rw [instr_even φ hj]
    exact Or.inl ⟨rfl, show 2 * j < size φ by omega, rfl⟩
  · rw [instr_odd φ hj]
    exact Or.inr (Or.inl ⟨rfl, show 2 * j < size φ by omega, show 0 < 128 by omega⟩)
  · by_cases h3' : t < 3
    · rw [instr_lit φ k h3']
      have hs := slot_lt h3 hk h3'
      have hT : target φ k t = 3 * width φ + 8 * k + 2 * t - 3 * slot φ (lit φ k t).1 - 2 := rfl
      refine Or.inr (Or.inl ⟨rfl, show 2 * slot φ (lit φ k t).1 + 1 < size φ by omega, ?_⟩)
      change 0 < if (lit φ k t).2 then target φ k t - 127 else target φ k t + 127
      split <;> omega
    · obtain ⟨c₃, c₄, c₅⟩ := instr_check φ k
      have : t = 3 ∨ t = 4 ∨ t = 5 := by omega
      rcases this with rfl | rfl | rfl
      · rw [c₃]
        exact Or.inr (Or.inl ⟨rfl, show 2 * width φ + 6 * k < size φ by omega,
          show 0 < 131 by omega⟩)
      · rw [c₄]
        exact Or.inr (Or.inl ⟨rfl, show 2 * width φ + 6 * k < size φ by omega,
          show 0 < 132 by omega⟩)
      · rw [c₅]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, show 2 * width φ + 6 * k + 3 < size φ by omega,
          show 0 < 125 by omega⟩))

private theorem refs_lt {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) :
    ∀ x < size φ, (instr φ x).2.1 < size φ := by
  intro x hx
  have hN : size φ = 2 * width φ + 6 * φ.length := rfl
  rcases instr_good h3 hx with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h
  · exact h
  · exact h
  · rw [h]
    omega

private theorem wellFormed_reduce {φ : CNF} (h3 : ∀ c ∈ φ, c.length = 3) :
    CodeGenerationWithAddressExpressions.WellFormed
      ((List.range (size φ)).map (instr φ), 128, 127, memory φ) := by
  refine ⟨?_, show 0 < 128 by omega, show 0 < 127 by omega,
    show 0 < memory φ by unfold memory width; omega⟩
  simp only [List.length_map, List.length_range, List.mem_map, List.mem_range]
  rintro e ⟨i, hi, rfl⟩
  exact instr_good h3 hi

/-! ### From a layout to a satisfying assignment -/

private theorem sound {n : ℕ} {φ : CNF} (hw : MonotoneThreeSat.WellFormed (n, φ)) {F : ℕ → ℕ}
    (hF : Fits (size φ) (memory φ) (instr φ) F) : MonotoneThreeSatFeasible (n, φ) := by
  obtain ⟨hF0, hFN, hstep⟩ := hF
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hw c hc).1
  have hW : width φ = 3 * φ.length + 43 := rfl
  have hN : size φ = 2 * width φ + 6 * φ.length := rfl
  have hM : memory φ = 3 * width φ + 8 * φ.length := rfl
  rw [hN, hM] at hFN
  have step (i j : ℕ) (hij : j = i + 1) (hi : i < size φ) :
      F i + 1 ≤ F j ∧ (Near F i (instr φ i) ∨ F i + 2 ≤ F j) := hij ▸ hstep i hi
  -- Every variable region contains a gap.
  have pair (j : ℕ) (hj : j < width φ) : F (2 * j) + 3 ≤ F (2 * j + 2) := by
    have h₁ := (step (2 * j) (2 * j + 1) rfl (by omega)).1
    obtain ⟨h₂, h₃⟩ := step (2 * j + 1) (2 * j + 2) (by omega) (by omega)
    rw [instr_odd φ hj] at h₃
    rcases h₃ with ⟨h₃, -⟩ | h₃
    · rw [val_add] at h₃
      omega
    · omega
  -- Every clause block contains two gaps among its first five instructions.
  have block (k : ℕ) (hk : k < φ.length) :
      F (2 * width φ + 6 * k) + 7 ≤ F (2 * width φ + 6 * k + 5) := by
    obtain ⟨c₃, c₄, -⟩ := instr_check φ k
    have s₀ := (step (2 * width φ + 6 * k) (2 * width φ + 6 * k + 1) rfl (by omega)).1
    have s₁ := (step (2 * width φ + 6 * k + 1) (2 * width φ + 6 * k + 2) (by omega)
      (by omega)).1
    have s₂ := (step (2 * width φ + 6 * k + 2) (2 * width φ + 6 * k + 3) (by omega)
      (by omega)).1
    obtain ⟨s₃, n₃⟩ := step (2 * width φ + 6 * k + 3) (2 * width φ + 6 * k + 4) (by omega)
      (by omega)
    obtain ⟨s₄, n₄⟩ := step (2 * width φ + 6 * k + 4) (2 * width φ + 6 * k + 5) (by omega)
      (by omega)
    rw [c₃, Near, val_add] at n₃
    rw [c₄, Near, val_add] at n₄
    omega
  have blk8 (k : ℕ) (hk : k < φ.length) :
      F (2 * width φ + 6 * k) + 8 ≤ F (2 * width φ + 6 * (k + 1)) := by
    have h₁ := block k hk
    have h₂ := (step (2 * width φ + 6 * k + 5) (2 * width φ + 6 * (k + 1)) (by omega)
      (by omega)).1
    omega
  -- The lower bounds use up the whole memory, so the layout is exact.
  have lowP : ∀ j ≤ width φ, F 0 + 3 * j ≤ F (2 * j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := pair j (by omega)
      have h₂ := ih (by omega)
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]
      omega
  have highP : ∀ d j, j + d = width φ → F (2 * j) + 3 * d ≤ F (2 * width φ) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = width φ := by omega
      simp
    | succ d ih =>
      intro j hj
      have h₁ := pair j (by omega)
      have h₂ := ih (j + 1) (by omega)
      rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h₂
      omega
  have lowB : ∀ k ≤ φ.length, F (2 * width φ) + 8 * k ≤ F (2 * width φ + 6 * k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := blk8 k (by omega)
      have h₂ := ih (by omega)
      omega
  have highB : ∀ d k, k + d = φ.length →
      F (2 * width φ + 6 * k) + 8 * d ≤ F (2 * width φ + 6 * φ.length) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      obtain rfl : k = φ.length := by omega
      simp
    | succ d ih =>
      intro k hk
      have h₁ := blk8 k (by omega)
      have h₂ := ih (k + 1) (by omega)
      omega
  have hP := lowP (width φ) le_rfl
  have hB := lowB φ.length le_rfl
  have exactP (j : ℕ) (hj : j ≤ width φ) : F (2 * j) = 1 + 3 * j := by
    have h₁ := lowP j hj
    have h₂ := highP (width φ - j) j (by omega)
    omega
  have exactB (k : ℕ) (hk : k ≤ φ.length) :
      F (2 * width φ + 6 * k) = 1 + 3 * width φ + 8 * k := by
    have h₁ := lowB k hk
    have h₂ := highB (φ.length - k) k (by omega)
    omega
  -- The truth value of a variable is read off its region.
  let σ : ℕ → Bool := fun v => decide (F (2 * slot φ v + 1) = 3 + 3 * slot φ v)
  have key (k : ℕ) (hk : k < φ.length) : ∃ t < 3, σ (lit φ k t).1 = (lit φ k t).2 := by
    have e₀ := exactB k hk.le
    have e₆ := exactB (k + 1) hk
    have h₅ := block k hk
    obtain ⟨-, -, c₅⟩ := instr_check φ k
    obtain ⟨s₅, n₅⟩ := step (2 * width φ + 6 * k + 5) (2 * width φ + 6 * (k + 1)) (by omega)
      (by omega)
    have s₀ := step (2 * width φ + 6 * k) (2 * width φ + 6 * k + 1) rfl (by omega)
    have s₁ := step (2 * width φ + 6 * k + 1) (2 * width φ + 6 * k + 2) (by omega) (by omega)
    have s₂ := step (2 * width φ + 6 * k + 2) (2 * width φ + 6 * k + 3) (by omega) (by omega)
    have s₃ := (step (2 * width φ + 6 * k + 3) (2 * width φ + 6 * k + 4) (by omega)
      (by omega)).1
    have s₄ := (step (2 * width φ + 6 * k + 4) (2 * width φ + 6 * k + 5) (by omega)
      (by omega)).1
    rw [c₅] at n₅
    have h₃ : F (2 * width φ + 6 * k + 3) = 1 + 3 * width φ + 8 * k + 5 := by
      rcases n₅ with ⟨-, n₅⟩ | n₅
      · rw [val_sub] at n₅
        omega
      · omega
    -- Some literal test has no gap after it and sits at its address in the exact layout.
    have magic : ∃ t < 3, F (2 * width φ + 6 * k + t) = 1 + 3 * width φ + 8 * k + 2 * t ∧
        Near F (2 * width φ + 6 * k + t) (instr φ (2 * width φ + 6 * k + t)) := by
      by_cases a₀ : F (2 * width φ + 6 * k + 1) = 1 + 3 * width φ + 8 * k + 1
      · refine ⟨0, by omega, by simpa using e₀, ?_⟩
        rcases s₀.2 with h | h
        · simpa using h
        · omega
      · by_cases a₁ : F (2 * width φ + 6 * k + 1) = 1 + 3 * width φ + 8 * k + 2 ∧
            F (2 * width φ + 6 * k + 2) = 1 + 3 * width φ + 8 * k + 3
        · refine ⟨1, by omega, by omega, ?_⟩
          rcases s₁.2 with h | h
          · exact h
          · omega
        · refine ⟨2, by omega, by omega, ?_⟩
          rcases s₂.2 with h | h
          · exact h
          · omega
    obtain ⟨t, ht, hpos, hnear⟩ := magic
    refine ⟨t, ht, ?_⟩
    have hs := slot_lt h3 hk ht
    rw [instr_lit φ k ht, litCheck, Near, val_add] at hnear
    have q₀ := exactP (slot φ (lit φ k t).1) (by omega)
    have q₂ := exactP (slot φ (lit φ k t).1 + 1) (by omega)
    rw [show 2 * (slot φ (lit φ k t).1 + 1) = 2 * slot φ (lit φ k t).1 + 2 by omega] at q₂
    have r₀ := (step (2 * slot φ (lit φ k t).1) (2 * slot φ (lit φ k t).1 + 1) rfl
      (by omega)).1
    have r₁ := (step (2 * slot φ (lit φ k t).1 + 1) (2 * slot φ (lit φ k t).1 + 2) (by omega)
      (by omega)).1
    have hT : target φ k t = 3 * width φ + 8 * k + 2 * t - 3 * slot φ (lit φ k t).1 - 2 := rfl
    change decide (F (2 * slot φ (lit φ k t).1 + 1) = 3 + 3 * slot φ (lit φ k t).1) =
      (lit φ k t).2
    rcases Bool.eq_false_or_eq_true (lit φ k t).2 with hb | hb
    · rw [hb, ite_eq_left rfl] at hnear
      have : F (2 * slot φ (lit φ k t).1 + 1) = 3 + 3 * slot φ (lit φ k t).1 := by omega
      rw [hb, decide_eq_true this]
    · rw [hb, ite_eq_right Bool.false_ne_true] at hnear
      have : F (2 * slot φ (lit φ k t).1 + 1) ≠ 3 + 3 * slot φ (lit φ k t).1 := by omega
      rw [hb, decide_eq_false this]
  refine ⟨(List.range n).map σ, by simp, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨t, ht, hσ⟩ := key k hk
  have hl := lit_mem h3 hk ht
  have hv : (lit φ k t).1 < n := (hw _ hc).2.1 _ hl
  refine ⟨lit φ k t, hl, ?_⟩
  change ((List.range n).map σ).getD (lit φ k t).1 false = (lit φ k t).2
  rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]
  exact hσ

/-! ### From a satisfying assignment to a layout -/

/-- Offset of position `t` of a clause block whose literal test `c` has no gap after it. -/
private def offs (c t : ℕ) : ℕ := if t ≤ 3 then 2 * t - (if c < t then 1 else 0) else t + 2

/-- The exact layout for the region values `x` and the chosen literals `pick`. -/
private def place (φ : CNF) (x : ℕ → Bool) (pick : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < 2 * width φ then
    if i - 2 * (i / 2) = 0 then 1 + 3 * (i / 2) else 2 + 3 * (i / 2) + (x (i / 2)).toNat
  else 1 + 3 * width φ + 8 * blk (φ, i) + offs (pick (blk (φ, i))) (pos (φ, i))

private theorem place_even (φ : CNF) (x : ℕ → Bool) (pick : ℕ → ℕ) {j : ℕ} (hj : j < width φ) :
    place φ x pick (2 * j) = 1 + 3 * j := by
  have h₁ : 2 * j < 2 * width φ := by omega
  have h₂ : 2 * j - 2 * (2 * j / 2) = 0 := by omega
  rw [place, ite_eq_left h₁, ite_eq_left h₂, show 2 * j / 2 = j by omega]

private theorem place_odd (φ : CNF) (x : ℕ → Bool) (pick : ℕ → ℕ) {j : ℕ} (hj : j < width φ) :
    place φ x pick (2 * j + 1) = 2 + 3 * j + (x j).toNat := by
  have h₁ : 2 * j + 1 < 2 * width φ := by omega
  have h₂ : ¬ (2 * j + 1 - 2 * ((2 * j + 1) / 2) = 0) := by omega
  rw [place, ite_eq_left h₁, ite_eq_right h₂, show (2 * j + 1) / 2 = j by omega]

private theorem place_block (φ : CNF) (x : ℕ → Bool) (pick : ℕ → ℕ) (k : ℕ) {t : ℕ}
    (ht : t < 6) :
    place φ x pick (2 * width φ + 6 * k + t) = 1 + 3 * width φ + 8 * k + offs (pick k) t := by
  obtain ⟨hb, hp⟩ := blk_pos φ k ht
  have h₁ : ¬ (2 * width φ + 6 * k + t < 2 * width φ) := by omega
  rw [place, ite_eq_right h₁, hb, hp]

private theorem complete {n : ℕ} {φ : CNF} (hw : MonotoneThreeSat.WellFormed (n, φ))
    (hs : MonotoneThreeSatFeasible (n, φ)) : ∃ F, Fits (size φ) (memory φ) (instr φ) F := by
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hw c hc).1
  have hW : width φ = 3 * φ.length + 43 := rfl
  have hN : size φ = 2 * width φ + 6 * φ.length := rfl
  have hM : memory φ = 3 * width φ + 8 * φ.length := rfl
  obtain ⟨as, -, hsat⟩ := hs
  have hpick : ∀ k, k < φ.length → ∃ t, t < 3 ∧ as.getD (lit φ k t).1 false = (lit φ k t).2 := by
    intro k hk
    obtain ⟨l, hl, hla⟩ := hsat _ (List.getElem_mem hk)
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hl
    have ht₃ : t < 3 := h3 _ (List.getElem_mem hk) ▸ ht
    refine ⟨t, ht₃, ?_⟩
    rw [lit, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ ht]
    exact hla
  choose! pick hpick using hpick
  let x : ℕ → Bool := fun j => as.getD ((occVars φ).getD j 0) false
  have pairs (j : ℕ) (hj : j ≤ width φ) : place φ x pick (2 * j) = 1 + 3 * j := by
    rcases hj.lt_or_eq with hj | rfl
    · exact place_even φ x pick hj
    · have h := place_block φ x pick 0 (t := 0) (by omega)
      simpa [offs] using h
  refine ⟨place φ x pick, ?_, ?_, fun i hi => ?_⟩
  · have h := place_even φ x pick (j := 0) (by omega)
    simp only [Nat.mul_zero] at h
    omega
  · have h := place_block φ x pick φ.length (t := 0) (by omega)
    have o : offs (pick φ.length) 0 = 0 := by simp [offs]
    rw [Nat.add_zero, o] at h
    rw [hN, hM, h]
    omega
  rcases cases_lt hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, t, ht, rfl⟩
  · have hb := Bool.toNat_le (x j)
    rw [place_even φ x pick hj, place_odd φ x pick hj, instr_even φ hj]
    refine ⟨by omega, Or.inl ?_⟩
    rw [Near, val_label]
    omega
  · have hb := Bool.toNat_le (x j)
    have h₂ := pairs (j + 1) (by omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] at h₂
    rw [place_odd φ x pick hj, h₂, instr_odd φ hj]
    refine ⟨by omega, ?_⟩
    cases hx : x j
    · right
      simp only [Bool.toNat_false]
      omega
    · left
      rw [Near, val_add, place_odd φ x pick hj, place_even φ x pick hj, hx, Bool.toNat_true]
      omega
  · have hc := (hpick k hk).1
    have e₀ := place_block φ x pick k (t := 0) (by omega)
    have o₀ : offs (pick k) 0 = 0 := by simp [offs]
    rw [Nat.add_zero, o₀, Nat.add_zero] at e₀
    have here := place_block φ x pick k ht
    have next : place φ x pick (2 * width φ + 6 * k + t + 1) =
        1 + 3 * width φ + 8 * k + offs (pick k) t + (if t < 3 ∧ pick k ≠ t then 2 else 1) := by
      by_cases h5 : t = 5
      · subst h5
        have h := place_block φ x pick (k + 1) (t := 0) (by omega)
        rw [show 2 * width φ + 6 * (k + 1) + 0 = 2 * width φ + 6 * k + 5 + 1 by omega] at h
        rw [h]
        simp only [offs]
        split_ifs <;> omega
      · have h := place_block φ x pick k (t := t + 1) (by omega)
        rw [show 2 * width φ + 6 * k + (t + 1) = 2 * width φ + 6 * k + t + 1 by omega] at h
        rw [h]
        simp only [offs]
        split_ifs <;> omega
    rw [here, next]
    by_cases hl : t < 3
    · rw [instr_lit φ k hl]
      by_cases hct : pick k = t
      · rw [ite_eq_right (show ¬ (t < 3 ∧ pick k ≠ t) by omega)]
        refine ⟨by omega, Or.inl ?_⟩
        have o : offs (pick k) t = 2 * t := by simp only [offs]; split_ifs <;> omega
        have hs := slot_lt h3 hk hl
        have hv : (lit φ k t).1 ∈ occVars φ :=
          List.mem_flatMap.mpr ⟨φ[k], List.getElem_mem hk,
            List.mem_map.mpr ⟨_, lit_mem h3 hk hl, rfl⟩⟩
        have hxs : x (slot φ (lit φ k t).1) = (lit φ k t).2 := by
          have h := (hpick k hk).2
          rw [hct] at h
          simp only [x, slot]
          rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]
          exact h
        have hq := place_odd φ x pick (j := slot φ (lit φ k t).1) (by omega)
        have hT : target φ k t =
            3 * width φ + 8 * k + 2 * t - 3 * slot φ (lit φ k t).1 - 2 := rfl
        rw [litCheck, Near, val_add, here, o, hq]
        rcases Bool.eq_false_or_eq_true (lit φ k t).2 with hb | hb
        · rw [hb] at hxs
          rw [hb, ite_eq_left rfl, hxs, Bool.toNat_true]
          omega
        · rw [hb] at hxs
          rw [hb, ite_eq_right Bool.false_ne_true, hxs, Bool.toNat_false]
          omega
      · rw [ite_eq_left (show t < 3 ∧ pick k ≠ t from ⟨hl, hct⟩)]
        exact ⟨by omega, Or.inr (by omega)⟩
    · rw [ite_eq_right (show ¬ (t < 3 ∧ pick k ≠ t) by omega)]
      refine ⟨by omega, Or.inl ?_⟩
      obtain ⟨c₃, c₄, c₅⟩ := instr_check φ k
      have : t = 3 ∨ t = 4 ∨ t = 5 := by omega
      rcases this with rfl | rfl | rfl
      · have o : offs (pick k) 3 = 5 := by simp only [offs]; split_ifs <;> omega
        rw [c₃, Near, val_add, here, e₀, o]
        omega
      · have o : offs (pick k) 4 = 6 := by simp [offs]
        rw [c₄, Near, val_add, here, e₀, o]
        omega
      · have h₃ := place_block φ x pick k (t := 3) (by omega)
        have o₃ : offs (pick k) 3 = 5 := by simp only [offs]; split_ifs <;> omega
        have o : offs (pick k) 5 = 7 := by simp [offs]
        rw [c₅, Near, val_sub, here, h₃, o, o₃]
        omega

/-! ### Correctness and polynomial time -/

private theorem correct {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i ↔
      WellFormed (gadgetInstance i) ∧
        CodeGenerationWithAddressExpressionsFixedBoundsFeasible (gadgetInstance i) := by
  obtain ⟨n, φ⟩ := i
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hw c hc).1
  simp only [WellFormed, CodeGenerationWithAddressExpressionsFixedBoundsFeasible, withBounds,
    gadgetInstance]
  rw [feasible_iff (refs_lt h3)]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨wellFormed_reduce h3, complete hw h⟩
  · rintro ⟨-, F, hF⟩
    exact ⟨hw, sound hw hF⟩

private theorem poly_occVars : PolyRaw occVars :=
  (PolyRaw.listFlatMap (h := fun φ : CNF => φ) (f := fun _ c => c.map Prod.fst) PolyRaw.id
    (PolyRaw.listMap (h := fun p : CNF × CNFClause => p.2) (f := fun _ l => l.1) PolyRaw.snd
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst))).congr fun _ => rfl

private theorem poly_litCheck : PolyRaw (fun r : CNF × ℕ × ℕ => litCheck r.1 r.2.1 r.2.2) := by
  have hφ : PolyRaw (fun r : CNF × ℕ × ℕ => r.1) := PolyRaw.fst
  have hk : PolyRaw (fun r : CNF × ℕ × ℕ => r.2.1) := PolyRaw.snd_fst
  have ht : PolyRaw (fun r : CNF × ℕ × ℕ => r.2.2) := PolyRaw.snd_snd
  have c (a : ℕ) : PolyRaw (fun _ : CNF × ℕ × ℕ => a) := PolyRaw.const a
  have hl : PolyRaw (fun r : CNF × ℕ × ℕ => lit r.1 r.2.1 r.2.2) :=
    PolyRaw.getD_comp (PolyRaw.getD_comp hφ hk []) ht (0, false)
  have hs : PolyRaw (fun r : CNF × ℕ × ℕ => slot r.1 (lit r.1 r.2.1 r.2.2).1) :=
    PolyRaw.idxOf_comp (PolyRaw.fst_comp hl) (hφ.comp poly_occVars)
  have hw : PolyRaw (fun r : CNF × ℕ × ℕ => width r.1) :=
    PolyRaw.natAdd (PolyRaw.natMul (c 3) (hφ.comp PolyRaw.length)) (c 43)
  have hT : PolyRaw (fun r : CNF × ℕ × ℕ => target r.1 r.2.1 r.2.2) :=
    PolyRaw.natSub (PolyRaw.natSub (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (c 3) hw)
      (PolyRaw.natMul (c 8) hk)) (PolyRaw.natMul (c 2) ht)) (PolyRaw.natMul (c 3) hs)) (c 2)
  exact PolyRaw.pair (c 1) (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul (c 2) hs) (c 1))
    (PolyRaw.ite (PolyRaw.snd_comp hl) (PolyRaw.natSub hT (c 127)) (PolyRaw.natAdd hT (c 127))))

private theorem poly_instr : PolyRaw (fun q : CNF × ℕ => instr q.1 q.2) := by
  have hφ : PolyRaw (fun q : CNF × ℕ => q.1) := PolyRaw.fst
  have hx : PolyRaw (fun q : CNF × ℕ => q.2) := PolyRaw.snd
  have c (a : ℕ) : PolyRaw (fun _ : CNF × ℕ => a) := PolyRaw.const a
  have hw : PolyRaw (fun q : CNF × ℕ => 2 * width q.1) :=
    PolyRaw.natMul (c 2) (PolyRaw.natAdd (PolyRaw.natMul (c 3) (hφ.comp PolyRaw.length)) (c 43))
  have hb : PolyRaw blk := PolyRaw.natDiv (PolyRaw.natSub hx hw) (c 6)
  have hp : PolyRaw pos := PolyRaw.natSub (PolyRaw.natSub hx hw) (PolyRaw.natMul (c 6) hb)
  have hc : PolyRaw (fun q : CNF × ℕ => litCheck q.1 (blk q) (pos q)) :=
    PolyRaw.comp (f := fun q : CNF × ℕ => (q.1, blk q, pos q))
      (g := fun r : CNF × ℕ × ℕ => litCheck r.1 r.2.1 r.2.2)
      (PolyRaw.pair hφ (PolyRaw.pair hb hp)) poly_litCheck
  have hpar : PolyRaw (fun q : CNF × ℕ => decide (q.2 - 2 * (q.2 / 2) = 0)) :=
    PolyRaw.decide_eq (PolyRaw.natSub hx (PolyRaw.natMul (c 2) (PolyRaw.natDiv hx (c 2)))) (c 0)
  have triple (a : ℕ) {f g : CNF × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun q => (a, f q, g q)) := PolyRaw.pair (c a) (PolyRaw.pair hf hg)
  exact (PolyRaw.ite_comp (PolyRaw.decide_lt hx hw)
    (PolyRaw.ite_comp hpar (triple 0 hx (c 0)) (triple 1 (PolyRaw.natSub hx (c 1)) (c 128)))
    (PolyRaw.ite_comp (PolyRaw.decide_lt hp (c 3)) hc
      (PolyRaw.ite_comp (PolyRaw.decide_eq hp (c 3)) (triple 1 (PolyRaw.natSub hx (c 3)) (c 131))
        (PolyRaw.ite_comp (PolyRaw.decide_eq hp (c 4))
          (triple 1 (PolyRaw.natSub hx (c 4)) (c 132))
          (triple 2 (PolyRaw.natSub hx (c 2)) (c 125)))))).congr fun _ => rfl

private theorem poly_gadgetInstance : PolyRaw gadgetInstance := by
  have hsz : PolyRaw (fun i : MonotoneThreeSatInstance => size i.2) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd (PolyRaw.natMul
      (PolyRaw.const 3) (PolyRaw.snd.comp PolyRaw.length)) (PolyRaw.const 43)))
      (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.snd.comp PolyRaw.length))
  have hmem : PolyRaw (fun i : MonotoneThreeSatInstance => memory i.2) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natAdd (PolyRaw.natMul
      (PolyRaw.const 3) (PolyRaw.snd.comp PolyRaw.length)) (PolyRaw.const 43)))
      (PolyRaw.natMul (PolyRaw.const 8) (PolyRaw.snd.comp PolyRaw.length))
  have hrange : PolyRaw (fun i : MonotoneThreeSatInstance => List.range (size i.2)) :=
    PolyRaw.range hsz (Polynomial.C 12 * Polynomial.X + Polynomial.C 86) fun i => by
      have h₁ := PolyRaw.length_le_encode_list i.2
      have h₂ := PolyRaw.length_encode_snd_le i
      simp only [size, width, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  have hcell : PolyRaw (fun p : MonotoneThreeSatInstance × ℕ => instr p.1.2 p.2) :=
    PolyRaw.comp (f := fun p : MonotoneThreeSatInstance × ℕ => (p.1.2, p.2))
      (g := fun q : CNF × ℕ => instr q.1 q.2)
      (PolyRaw.pair (PolyRaw.comp (f := fun p : MonotoneThreeSatInstance × ℕ => p.1)
        (g := fun i : MonotoneThreeSatInstance => i.2) PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
      poly_instr
  have hprog : PolyRaw (fun i : MonotoneThreeSatInstance => (List.range (size i.2)).map
      (instr i.2)) :=
    PolyRaw.listMap (h := fun i : MonotoneThreeSatInstance => List.range (size i.2))
      (f := fun i x => instr i.2 x) hrange hcell
  exact (PolyRaw.pair hprog hmem).congr fun _ => rfl

/-- Decode a MONOTONE 3-SAT instance and reduce it; undecodable strings go to a malformed
instance. -/
private def unpack (x : List Bool) : CodeGenerationWithAddressExpressionsFixedBoundsInstance :=
  (bitDecode (α := MonotoneThreeSatInstance) x).elim ([], 0) gadgetInstance

private theorem poly_unpack : ComplexityTheory.IsPolyTime unpack := by
  apply PolyRaw.decodeElim _ _ poly_gadgetInstance
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · open FrameLoop in
    exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

/-- **SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO7], comment; Szymanski (1978).
-/
public theorem satDec_polyManyOneRed_codeGenerationWithAddressExpressionsFixedBounds :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec codeGenerationWithAddressExpressionsFixedBoundsDec := by
  apply Karp.satDec_polyManyOneRed_sat3Dec.trans
  obtain ⟨f, hf, he, wf⟩ := MonotoneThreeSat.exists_sat3Dec_reduction_wellFormed
  refine ⟨fun x => bitEncode (unpack (f x)), (hf.comp poly_unpack).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [he x]
  unfold monotoneThreeSatDec codeGenerationWithAddressExpressionsFixedBoundsDec unpack
  rw [bitDecode_bitEncode]
  cases hd : bitDecode (α := MonotoneThreeSatInstance) (f x) with
  | none => simp [WellFormed, withBounds, CodeGenerationWithAddressExpressions.WellFormed]
  | some s => exact decide_eq_decide.mpr (correct (wf x s hd))

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
