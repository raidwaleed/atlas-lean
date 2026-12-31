/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# N-QUEENS COMPLETION belongs to NP

Source:
I. P. Gent, C. Jefferson and P. Nightingale, "Complexity of n-Queens Completion",
Journal of Artificial Intelligence Research 59 (2017), 815-848, doi:10.1613/jair.5512
(Problem 2; Theorem 37).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

/-!
# N-QUEENS COMPLETION belongs to NP

Following Gent, Jefferson and Nightingale (2017), a queen is a pair `(α, β)` of natural
numbers: `α` is its column and `β` its row. Two queens attack each other when they are not
equal and share a column, a row, a sum-diagonal `α + β`, or a difference-diagonal `α - β`
(an integer). A solution to `n`-Queens (for `n ≥ 1`) is a set of `n` queens that all fit on
board size `n` (both coordinates below `n`) and no two of which attack each other.

INSTANCE: an integer `n ≥ 1` and a set `P` of queens that all fit on board size `n`, no two of
which have the same column or the same row.
QUESTION: is there a solution `S` to `n`-Queens with `P ⊆ S`?

As in the source, the queens of `P` need not be mutually non-attacking along diagonals (if two
of them attack on a diagonal, the answer is no).

The instance is the `n × n` board, row by row: entry `α` of row `β` is `true` when the queen
`(α, β)` is in `P`. The source assumes that the encoding of an instance has size bounded below
by `n` and polynomial in `n`; the explicit board (`n²` cells) meets this, while a binary `n`
with a list of `P` would not (a solution lists `n` queens).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The certificate is a list of natural numbers, whose entry `r` is the column of the queen in row
`r` (`0` for a missing entry). For a board with `n` rows, the verifier checks that `n ≥ 1`, that
every row has `n` cells, that the listed column of each row is below `n`, and two conditions for
all `r`, `a` below `n`: if a queen is placed at `(a, r)`, then `a` is the listed column of row `r`;
and the listed queens of rows `r` and `a` do not attack each other. The difference-diagonal test
compares sums of natural numbers. A yes-instance whose canonical encoding has length `m` has an
accepted certificate of encoded length at most `m * (2 * m + 1)`.
-/

/-- An instance: the board row by row, `true` for a placed queen. -/
abbrev NQueensCompletionInstance := List (List Bool)

/-- The board size `n` (the number of rows). -/
def size (i : NQueensCompletionInstance) : ℕ := i.length

/-- The queen `(α, β)` (column `α`, row `β`) is placed: entry `α` of row `β` is `true`. -/
def Placed (i : NQueensCompletionInstance) (q : ℕ × ℕ) : Prop :=
  (i.getD q.2 []).getD q.1 false = true

/-- Queen `q` attacks queen `q'`: they are not equal and share a column, a row, a
sum-diagonal, or a difference-diagonal. -/
def Attacks (q q' : ℕ × ℕ) : Prop :=
  q ≠ q' ∧ (q.1 = q'.1 ∨ q.2 = q'.2 ∨ q.1 + q.2 = q'.1 + q'.2 ∨
    (q.1 : ℤ) - q.2 = (q'.1 : ℤ) - q'.2)

/-- Well-formedness: `n ≥ 1`, the board is `n × n`, and no two placed queens share a row or a
column. -/
def WellFormed (i : NQueensCompletionInstance) : Prop :=
  1 ≤ size i ∧ (∀ row ∈ i, row.length = size i) ∧
    (∀ β < size i, ∀ α < size i, ∀ α' < size i, Placed i (α, β) → Placed i (α', β) → α = α') ∧
    ∀ α < size i, ∀ β < size i, ∀ β' < size i, Placed i (α, β) → Placed i (α, β') → β = β'

/-- Some solution `S` to `n`-Queens (`n` queens on board size `n`, no two attacking) contains
every placed queen. -/
def NQueensCompletionFeasible (i : NQueensCompletionInstance) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ q ∈ S, q.1 < size i ∧ q.2 < size i) ∧ S.card = size i ∧
    (∀ q ∈ S, ∀ q' ∈ S, ¬ Attacks q q') ∧
    ∀ α < size i, ∀ β < size i, Placed i (α, β) → (α, β) ∈ S

open Classical in
/-- N-QUEENS COMPLETION as a decision problem over bitstrings. -/
noncomputable def nQueensCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NQueensCompletionInstance) x with
  | some i => decide (WellFormed i ∧ NQueensCompletionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_bool polyDecodable_list polyDecodable_nat)

/-! ### From sets of queens to column functions and back -/

private def Compatible (i : NQueensCompletionInstance) (f : ℕ → ℕ) (r a : ℕ) : Prop :=
  (Placed i (a, r) → a = f r) ∧ ¬ Attacks (f r, r) (f a, a)

private theorem solution_of_columns {i : NQueensCompletionInstance} {f : ℕ → ℕ}
    (hn : 1 ≤ size i) (hs : ∀ row ∈ i, row.length = size i)
    (hb : ∀ r < size i, f r < size i)
    (hc : ∀ r < size i, ∀ a < size i, Compatible i f r a) :
    WellFormed i ∧ NQueensCompletionFeasible i := by
  let q (r : ℕ) := (f r, r)
  refine ⟨⟨hn, hs, ?_, ?_⟩, (Finset.range (size i)).image q, ?_, ?_, ?_, ?_⟩
  · intro r hr a ha b h' h₁ h₂
    exact ((hc r hr a ha).1 h₁).trans ((hc r hr b h').1 h₂).symm
  · intro a ha r hr s hs' h₁ h₂
    by_contra h
    exact (hc r hr s hs').2 ⟨fun e => h (congrArg Prod.snd e),
      Or.inl (((hc r hr a ha).1 h₁).symm.trans ((hc s hs' a ha).1 h₂))⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hb r (Finset.mem_range.mp hr), Finset.mem_range.mp hr⟩
  · rw [Finset.card_image_of_injOn (fun _ _ _ _ e => congrArg Prod.snd e), Finset.card_range]
  · intro p hp p' hp'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hp'
    exact (hc r (Finset.mem_range.mp hr) s (Finset.mem_range.mp hs')).2
  · intro a ha r hr h
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, Prod.ext ((hc r hr a ha).1 h).symm rfl⟩

private theorem columns_of_solution {i : NQueensCompletionInstance}
    (hf : NQueensCompletionFeasible i) :
    ∃ f : ℕ → ℕ, (∀ r < size i, f r < size i) ∧
      ∀ r < size i, ∀ a < size i, Compatible i f r a := by
  obtain ⟨S, bound, card, safe, placed⟩ := hf
  have row : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro p hp q hq e
    by_contra ne
    exact safe p hp q hq ⟨ne, Or.inr (Or.inl e)⟩
  have rows : S.image Prod.snd = Finset.range (size i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (bound p hp).2
    · rw [Finset.card_image_of_injOn row, card, Finset.card_range]
  have existsCol : ∀ r : ℕ, ∃ a, r < size i → (a, r) ∈ S := by
    intro r
    by_cases hr : r < size i
    · obtain ⟨⟨a, b⟩, h, e⟩ := Finset.mem_image.mp (rows.symm ▸ Finset.mem_range.mpr hr :
        r ∈ S.image Prod.snd)
      change b = r at e
      exact ⟨a, fun _ => e ▸ h⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose f h using existsCol
  have uniq (a r : ℕ) (hr : r < size i) (ha : (a, r) ∈ S) : a = f r :=
    congrArg Prod.fst (row ha (h r hr) rfl)
  exact ⟨f, fun r hr => (bound _ (h r hr)).1, fun r hr a ha =>
    ⟨fun hp => uniq a r hr (placed a ha r hr hp), safe _ (h r hr) _ (h a ha)⟩⟩

/-! ### The verifier -/

-- `r` and `a` serve as two row indices, and `a` also serves as a column index in row `r`.
private def check (z : NQueensCompletionInstance × List ℕ) : Bool :=
  decide (0 < z.1.length) && z.1.all (fun row => decide (row.length = z.1.length)) &&
    (List.range z.1.length).all fun r => decide (z.2.getD r 0 < z.1.length) &&
      (List.range z.1.length).all fun a =>
        (!(z.1.getD r []).getD a false || decide (a = z.2.getD r 0)) &&
          (decide (r = a) || (!decide (z.2.getD r 0 = z.2.getD a 0) &&
            !decide (z.2.getD r 0 + r = z.2.getD a 0 + a) &&
            !decide (z.2.getD r 0 + a = z.2.getD a 0 + r)))

private theorem polyCheck : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff (i : NQueensCompletionInstance) (w : List ℕ) :
    check (i, w) = true ↔ (1 ≤ size i ∧ ∀ row ∈ i, row.length = size i) ∧
      ∀ r < size i, w.getD r 0 < size i ∧
        ∀ a < size i, Compatible i (fun j => w.getD j 0) r a := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, size]
  refine and_congr Iff.rfl (forall₂_congr fun r _ => and_congr Iff.rfl
    (forall₂_congr fun a _ => and_congr ?_ ?_))
  · change _ ↔ ((i.getD r []).getD a false = true → a = w.getD r 0)
    cases (i.getD r []).getD a false <;> simp
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, Attacks, ne_eq, Prod.mk.injEq]
    by_cases e : r = a
    · simp [e]
    · omega

private theorem complete {i : NQueensCompletionInstance} (hi : WellFormed i)
    (hf : NQueensCompletionFeasible i) : ∃ w : List ℕ, check (i, w) = true ∧
      (bitEncode w).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨f, bound, compat⟩ := columns_of_solution hf
  have col (j : ℕ) (hj : j < size i) : ((List.range (size i)).map f).getD j 0 = f j := by
    simp [List.getD_eq_getElem?_getD, hj]
  have hsize : size i ≤ (bitEncode i).length := PolyRaw.length_le_encode_list i
  refine ⟨(List.range (size i)).map f, (check_iff i _).mpr ⟨⟨hi.1, hi.2.1⟩, fun r hr =>
    ⟨(col r hr).symm ▸ bound r hr, fun a ha => ?_⟩⟩, ?_⟩
  · simpa only [Compatible, col r hr, col a ha] using compat r hr a ha
  · refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun c hc => ?_).trans ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [BinaryNatEncoding.length_bitEncode]
      have := bound j (List.mem_range.mp hj)
      have := Nat.size_le.mpr (f j).lt_two_pow_self
      omega
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hsize

/-- **N-QUEENS COMPLETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nQueensCompletion_mem_NP :
    nQueensCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ NQueensCompletionFeasible i)
    (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyCheck (fun i w h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun i h => ?_
  · cases hx : bitDecode (α := NQueensCompletionInstance) x <;> simp [nQueensCompletionDec, hx]
  · obtain ⟨⟨hn, hs⟩, hc⟩ := (check_iff i w).mp h
    exact solution_of_columns hn hs (fun r hr => (hc r hr).1) fun r hr => (hc r hr).2
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.NQueensCompletion
