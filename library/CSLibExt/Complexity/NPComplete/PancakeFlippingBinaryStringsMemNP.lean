/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.PancakeFlipping
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Induction

/-!
# PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP

A certificate for an instance `(s, t, B)` is a list of flip lengths. The check `check` asks that
every symbol of `s` is `0` or `1` and both occur, that `B` is positive, that the list has at most
`B` entries, each between `1` and the length of `s`, and that applying the flips in order to `s`
gives `t`. It does not test that `t` is a permutation of `s`: this follows from the last condition.

When `t` is a permutation of `s`, at most two flips per symbol of `s` turn `s` into `t`
(`short_run`). So a yes-instance has an accepted certificate of encoded length at most
`2 X (2 X + 1)`, where `X` is the length of the canonical encoding of the instance, even when `B` is
large (`check_complete`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings

/-- An instance: the strings `s` and `t` (lists of symbols) and the bound `B`. -/
abbrev PancakeFlippingBinaryStringsInstance := List ℕ × List ℕ × ℕ

/-- Well-formedness of an instance: `s` is a fully binary string (every symbol is `0` or `1`,
and both occur), `t` is compatible with `s` (a permutation of it), and `B` is positive. -/
def WellFormed (i : PancakeFlippingBinaryStringsInstance) : Prop :=
  (∀ a ∈ i.1, a < 2) ∧ 0 ∈ i.1 ∧ 1 ∈ i.1 ∧ i.1.Perm i.2.1 ∧ 0 < i.2.2

/-- Some sequence of at most `B` flips, each of a length `r` with `1 ≤ r ≤ n`, applied in order,
turns `s` into `t`. -/
def PancakeFlippingBinaryStringsFeasible (i : PancakeFlippingBinaryStringsInstance) : Prop :=
  ∃ rs : List ℕ, rs.length ≤ i.2.2 ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧
    rs.foldl (fun x r => PancakeFlipping.flip r x) i.1 = i.2.1

open Classical in
/-- PREFIX REVERSAL DISTANCE FOR BINARY STRINGS as a decision problem over bitstrings. -/
noncomputable def pancakeFlippingBinaryStringsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PancakeFlippingBinaryStringsInstance) x with
  | some i => decide (WellFormed i ∧ PancakeFlippingBinaryStringsFeasible i)
  | none => false

open PancakeFlipping (flip)

/-! ### At most two flips per symbol -/

private abbrev run (s rs : List ℕ) := rs.foldl (fun x r => flip r x) s

private theorem flip_perm (s : List ℕ) (r : ℕ) : (flip r s).Perm s := by
  simpa only [PancakeFlipping.flip, List.take_append_drop] using
    (s.take r).reverse_perm.append_right (s.drop r)

private theorem run_perm (s rs : List ℕ) : (run s rs).Perm s := by
  induction rs generalizing s with
  | nil => exact .refl _
  | cons r rs ih => exact (ih (flip r s)).trans (flip_perm s r)

private theorem run_append {s rs : List ℕ} (h : ∀ r ∈ rs, r ≤ s.length) (a : ℕ) :
    run (s ++ [a]) rs = run s rs ++ [a] := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have he : flip r (s ++ [a]) = flip r s ++ [a] := by
      simp only [PancakeFlipping.flip, List.take_append_of_le_length hr,
        List.drop_append_of_le_length hr, List.append_assoc]
    simp only [run, List.foldl_cons, he]
    apply ih
    intro k hk
    rw [(flip_perm s r).length_eq]
    exact h k (by simp [hk])

-- Move an occurrence of the target's final symbol to the front, then to the back.
private theorem short_run {s t : List ℕ} (hp : s.Perm t) :
    ∃ rs : List ℕ, rs.length ≤ 2 * s.length ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ s.length) ∧
      run s rs = t := by
  induction t using List.reverseRecOn generalizing s with
  | nil =>
    obtain rfl := List.perm_nil.mp hp
    exact ⟨[], by simp, by simp, rfl⟩
  | append_singleton t a ih =>
    obtain ⟨u, v, hs⟩ := List.mem_iff_append.mp (hp.symm.subset (show a ∈ t ++ [a] by simp))
    let r := (u ++ [a]).length
    have h₁ : flip r s = a :: (u.reverse ++ v) := by
      rw [show s = (u ++ [a]) ++ v by simp [hs], PancakeFlipping.flip, List.take_left,
        List.drop_left]
      simp
    let w := (u.reverse ++ v).reverse
    have h₂ : flip s.length (flip r s) = w ++ [a] := by
      rw [← (flip_perm s r).length_eq, PancakeFlipping.flip, List.take_length, List.drop_length,
        List.append_nil, h₁, List.reverse_cons]
    have hw : w.Perm t := by
      apply (List.perm_append_right_iff [a]).mp
      rw [← h₂]
      exact (flip_perm _ _).trans ((flip_perm s r).trans hp)
    obtain ⟨rs, hl, hv, he⟩ := ih hw
    have hn := hp.length_eq
    rw [List.length_append, List.length_singleton] at hn
    have hw' := hw.length_eq
    have hr : 1 ≤ r ∧ r ≤ s.length := by simp [r, hs]
    refine ⟨r :: s.length :: rs, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨hr, ⟨by omega, le_rfl⟩, fun k hk => ⟨(hv k hk).1, (hv k hk).2.trans (by omega)⟩⟩
    · change run (flip s.length (flip r s)) rs = _
      rw [h₂, run_append (fun k hk => (hv k hk).2), he]

/-! ### The check of a list of flips -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The check of a list of flip lengths against a decoded instance. -/
private def check (z : PancakeFlippingBinaryStringsInstance × List ℕ) : Bool :=
  z.1.1.all (fun a => decide (a < 2)) && decide (0 ∈ z.1.1) && decide (1 ∈ z.1.1) &&
    decide (0 < z.1.2.2) && decide (z.2.length ≤ z.1.2.2) &&
    z.2.all (fun r => decide (1 ≤ r) && decide (r ≤ z.1.1.length)) &&
    decide (run z.1.1 z.2 = z.1.2.1)

private theorem check_iff (i : PancakeFlippingBinaryStringsInstance) (rs : List ℕ) :
    check (i, rs) = true ↔ WellFormed i ∧ rs.length ≤ i.2.2 ∧
      (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧ run i.1 rs = i.2.1 := by
  have hp (h : run i.1 rs = i.2.1) : i.1.Perm i.2.1 := h ▸ (run_perm i.1 rs).symm
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  tauto

/-- **Completeness.** A well-formed feasible instance passes the check with a list of flip lengths
whose encoding has length at most `2 X (2 X + 1)`, where `X` is the length of the canonical encoding
of the instance. -/
private theorem check_complete {i : PancakeFlippingBinaryStringsInstance} (hw : WellFormed i)
    (hf : PancakeFlippingBinaryStringsFeasible i) : ∃ rs : List ℕ, check (i, rs) = true ∧
      (bitEncode rs).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨rs, hl, hn, hv, he⟩ : ∃ rs : List ℕ, rs.length ≤ i.2.2 ∧ rs.length ≤ 2 * i.1.length ∧
      (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧ run i.1 rs = i.2.1 := by
    rcases le_total i.2.2 (2 * i.1.length) with hk | hk
    · obtain ⟨rs, hl, h⟩ := hf
      exact ⟨rs, hl, hl.trans hk, h⟩
    · obtain ⟨rs, hl, h⟩ := short_run hw.2.2.2.1
      exact ⟨rs, hl.trans hk, hl, h⟩
  refine ⟨rs, (check_iff i rs).2 ⟨hw, hl, hv, he⟩, ?_⟩
  have hX := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le rs _ fun r hr => ?_).trans
    (Nat.mul_le_mul_right _ (hn.trans (Nat.mul_le_mul_left 2 hX)))
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact ((hv r hr).2.trans hX).trans_lt Nat.lt_two_pow_self

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

-- The flips permute the word, so no intermediate word has a longer encoding than the first.
private theorem polyRaw_run : PolyRaw fun p : List ℕ × List ℕ => run p.1 p.2 := by
  have hs : PolyRaw fun p : List ℕ × ℕ => flip p.2 p.1 :=
    ((show PolyRaw fun p : List ℕ × ℕ => p.1.take p.2 by fun_prop).comp PolyRaw.reverse).append
      (by fun_prop)
  refine PolyRaw.foldl_of_le (f := fun p : List ℕ × ℕ => flip p.2 p.1) PolyRaw.fst PolyRaw.snd hs
    Polynomial.X fun p j => ?_
  have h := ((run_perm p.1 (p.2.take j)).map bitEncode).map delimit
  rw [Polynomial.eval_X, PolyRaw.encode_list, h.flatten.length_eq, ← PolyRaw.encode_list]
  exact PolyRaw.length_encode_fst_le p

/-- The check is polynomial-time on canonical encodings. -/
private theorem polyRaw_check : PolyRaw check := by
  have hr : PolyRaw fun z : PancakeFlippingBinaryStringsInstance × List ℕ => run z.1.1 z.2 :=
    (show PolyRaw fun z : PancakeFlippingBinaryStringsInstance × List ℕ => (z.1.1, z.2) by
      fun_prop).comp polyRaw_run
  exact (show PolyRaw _ by fun_prop).and_comp (PolyRaw.decide_eq hr (by fun_prop))

/-- **PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pancakeFlippingBinaryStrings_mem_NP :
    pancakeFlippingBinaryStringsDec ∈ Cslib.Complexity.NP := by
  have cL := polyCanonical_list polyCanonical_nat
  have dL := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ PancakeFlippingBinaryStringsFeasible i)
    (polyCanonical_prod cL (polyCanonical_prod cL polyCanonical_nat))
    (polyDecodable_prod dL (polyDecodable_prod dL polyDecodable_nat)) cL dL
    (fun x => ?_) polyRaw_check
    (fun i rs h => ((check_iff i rs).1 h).imp_right fun h => ⟨rs, h⟩)
    (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := PancakeFlippingBinaryStringsInstance) x <;>
      simp [pancakeFlippingBinaryStringsDec, hx]
  · simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.PancakeFlippingBinaryStrings
