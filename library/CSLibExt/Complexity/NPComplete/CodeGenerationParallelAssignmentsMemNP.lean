/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP

A certificate is a triple `(pos, mark, s)` of two lists of natural numbers and a natural number.
The certificate of an order `π` of the variables (`certificateOf`) lists in `pos` the position
`π⁻¹(v)` at which the assignment of each variable `v` runs, lists in `mark` the weight `1` for
each variable whose position is counted and `0` for the others, and sets `s` to `K` minus the
number of counted positions (`0` if that number exceeds `K`).

The check `check i c` asks that the instance is well formed; that `pos` lists `n` distinct
numbers below `n`, so that it describes an order of the variables; that `mark` has `n` entries;
that each operand `v` of each assignment `u` has a nonzero weight or a position in `pos` not
below that of `u`; and that the weights and `s` sum to `K`. For the order that `pos` describes,
the variables with a nonzero weight then include the variable of every counted position, and
they are at most `K` in number.

For a well-formed instance `i` with canonical encoding `x`, an order `π` with at most `K`
counted positions gives an accepted certificate `certificateOf i π` of at most `9 (|x| + 1)²`
bits. The proof of `codeGenerationParallelAssignments_mem_NP` uses `mem_NP_of_polyRaw` to
handle decoding and canonicalization, and proves polynomial time directly for `check`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- A certificate `(pos, mark, s)`: positions `pos`, weights `mark` and a slack `s`. -/
private abbrev Certificate := List ℕ × List ℕ × ℕ

/-- An operand `v` of an assignment at position `pu`: its own assignment does not run before
position `pu`, or its weight is nonzero. -/
private def readOk (pos mark : List ℕ) (pu v : ℕ) : Bool :=
  !decide (pos.getD v 0 < pu) || !decide (mark.getD v 0 = 0)

/-- The check of a certificate against a decoded instance. -/
private def check (i : CodeGenerationParallelAssignmentsInstance) (c : Certificate) : Bool :=
  decide (i.2.1.length = i.1) &&
    i.2.1.all (fun b => decide b.Nodup && b.all fun v => decide (v < i.1)) &&
    decide (0 < i.2.2) &&
    decide (c.1.length = i.1) && c.1.all (fun p => decide (p < i.1)) && decide c.1.Nodup &&
    decide (c.2.1.length = i.1) &&
    (decide (i.2.1.length = c.1.length) &&
      (i.2.1.zip c.1).all fun p => p.1.all (readOk c.1 c.2.1 p.2)) &&
    decide ((c.2.1 ++ [c.2.2]).sum = i.2.2)

/-- The number of entries of a list of natural numbers that are nonzero is at most its sum. -/
private theorem card_ne_zero_le_sum {n : ℕ} (l : List ℕ) (hl : l.length = n) :
    (Finset.univ.filter fun v : Fin n => l.getD v 0 ≠ 0).card ≤ l.sum := by
  subst hl
  calc (Finset.univ.filter fun v : Fin l.length => l.getD v 0 ≠ 0).card
      ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin l.length => l.getD v 0 ≠ 0), l.getD v 0 := by
        simpa using Finset.card_nsmul_le_sum _ (fun v : Fin l.length => l.getD v 0) 1
          (fun v hv => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v : Fin l.length, l.getD v 0 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = l.sum := by
        rw [← Fin.sum_univ_getElem l]
        exact Finset.sum_congr rfl fun v _ => List.getD_eq_getElem _ _ v.2

/-- **Soundness.** A passing certificate gives a well-formed instance with an order of at most
`K` counted positions. -/
private theorem check_sound {i : CodeGenerationParallelAssignmentsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  obtain ⟨n, B, K⟩ := i
  obtain ⟨pos, mark, s⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hBn, hrows⟩, hK⟩, hpn⟩, hplt⟩, hnd⟩, hmn⟩, -, hreads⟩, hsum⟩ := h
  refine ⟨⟨hBn, hrows, hK⟩, ?_⟩
  -- `pos` sends each variable to its position; it is injective, so it is an order.
  let σ : Fin n → Fin n := fun v =>
    ⟨pos[(v : ℕ)]'(hpn ▸ v.2), hplt _ (List.getElem_mem _)⟩
  have hσ : Function.Injective σ := by
    intro a b hab
    simp only [σ, Fin.mk.injEq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  have hpos : ∀ p : Fin n, pos.getD (e.symm p : ℕ) 0 = p := by
    intro p
    have he : σ (e.symm p) = p := e.apply_symm_apply p
    rw [List.getD_eq_getElem _ _ (by rw [hpn]; exact (e.symm p).2)]
    exact congrArg Fin.val he
  refine ⟨e.symm, ?_⟩
  -- The variable of every counted position has a nonzero weight.
  have hsub : (fun p => e.symm p) ''
      {p : Fin n | ∃ q, p < q ∧ ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])} ⊆
        ↑(Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0) := by
    rintro _ ⟨p, ⟨q, hpq, hmem⟩, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    change mark.getD (e.symm p : ℕ) 0 ≠ 0
    have hu : ((e.symm q : Fin n) : ℕ) < (B.zip pos).length := by
      simp [hBn, hpn]
    have hz := hreads _ (List.getElem_mem hu)
    rw [List.getElem_zip] at hz
    rw [List.getD_eq_getElem _ _ (by rw [hBn]; exact (e.symm q).2)] at hmem
    have hr := hz _ hmem
    have hq : pos[((e.symm q : Fin n) : ℕ)]'(by rw [hpn]; exact (e.symm q).2) = q := by
      rw [← List.getD_eq_getElem _ 0]
      exact hpos q
    simp only [readOk, hq, hpos p, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at hr
    rcases hr with hr | hr
    · exact absurd hpq (not_lt.mpr (Fin.le_iff_val_le_val.mpr hr))
    · exact hr
  calc {p : Fin n | ∃ q, p < q ∧ ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])}.ncard
      = ((fun p => e.symm p) '' {p : Fin n | ∃ q, p < q ∧
          ((e.symm p : ℕ) ∈ B.getD (e.symm q) [])}).ncard :=
        (Set.ncard_image_of_injective _ e.symm.injective).symm
    _ ≤ (↑(Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0) : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub
    _ = (Finset.univ.filter fun v : Fin n => mark.getD v 0 ≠ 0).card := Set.ncard_coe_finset _
    _ ≤ mark.sum := card_ne_zero_le_sum mark hmn
    _ ≤ K := by
        rw [← hsum, List.sum_append]
        exact Nat.le_add_right _ _

open Classical in
/-- The certificate of an order `π`: the position `π⁻¹(v)` of each variable `v`, the weight `1`
for the variables of the counted positions and `0` for the others, and the bound minus the
number of counted positions. -/
private noncomputable def certificateOf (i : CodeGenerationParallelAssignmentsInstance)
    (π : Equiv.Perm (Fin i.1)) : Certificate :=
  (List.ofFn fun v => (π.symm v : ℕ),
    List.ofFn fun v => if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ i.2.1.getD (π q) []) then 1 else 0,
    i.2.2 - {p : Fin i.1 | ∃ q, p < q ∧ ((π p : ℕ) ∈ i.2.1.getD (π q) [])}.ncard)

/-- **Completeness.** An order with at most `K` counted positions of a well-formed instance passes
its certificate. -/
private theorem check_complete {i : CodeGenerationParallelAssignmentsInstance} (hw : WellFormed i)
    (π : Equiv.Perm (Fin i.1))
    (hπ : {p : Fin i.1 | ∃ q, p < q ∧ ((π p : ℕ) ∈ i.2.1.getD (π q) [])}.ncard ≤ i.2.2) :
    check i (certificateOf i π) = true := by
  classical
  obtain ⟨n, B, K⟩ := i
  obtain ⟨hBn, hrows, hK⟩ := hw
  dsimp only at hBn hrows hK π hπ ⊢
  set S := {p : Fin n | ∃ q, p < q ∧ ((π p : ℕ) ∈ B.getD (π q) [])}
  set pos := List.ofFn fun v : Fin n => (π.symm v : ℕ) with hpos
  set mark := List.ofFn fun v : Fin n =>
    if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ B.getD (π q) []) then 1 else 0 with hmark
  have hc : certificateOf (n, B, K) π = (pos, mark, K - S.ncard) := rfl
  -- The weights sum to the number of counted positions.
  have hcount : mark.sum = S.ncard := by
    rw [hmark, List.sum_ofFn, Set.ncard_eq_toFinset_card', ← Equiv.sum_comp π]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp [S]
  have hposn : pos.length = n := List.length_ofFn
  have hmarkn : mark.length = n := List.length_ofFn
  have hposv : ∀ v (hv : v < n), pos.getD v 0 = (π.symm ⟨v, hv⟩ : ℕ) := by
    intro v hv
    simp [pos, List.getD_eq_getElem?_getD, hv]
  rw [hc]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hBn, hrows⟩, hK⟩, hposn⟩, ?_⟩, ?_⟩, hmarkn⟩, ⟨by rw [hBn, hposn], ?_⟩⟩, ?_⟩
  · intro p hp
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact (π.symm v).2
  · rw [hpos, List.nodup_ofFn]
    exact fun a b hab => π.symm.injective (Fin.ext hab)
  · intro pr hpr v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpr
    have hkn : k < n := by simpa [hBn, hposn] using hk
    rw [List.getElem_zip] at hv ⊢
    have hvn : v < n := (hrows _ (List.getElem_mem _)).2 v hv
    have hpk : pos[k] = (π.symm ⟨k, hkn⟩ : ℕ) := by
      rw [← List.getD_eq_getElem _ 0]
      exact hposv k hkn
    simp only [readOk, hpk, hposv v hvn, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    by_cases hle : (π.symm ⟨k, hkn⟩ : ℕ) ≤ (π.symm ⟨v, hvn⟩ : ℕ)
    · exact Or.inl hle
    · right
      have hex : ∃ q, π.symm ⟨v, hvn⟩ < q ∧ (v ∈ B.getD (π q) []) := by
        refine ⟨π.symm ⟨k, hkn⟩, lt_of_not_ge (fun h => hle (Fin.le_iff_val_le_val.mp h)), ?_⟩
        rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ (by rw [hBn]; exact hkn)]
        exact hv
      simpa [mark, List.getD_eq_getElem?_getD, hvn] using hex
  · rw [List.sum_append, hcount, List.sum_singleton]
    omega

/-! ### Membership in NP -/

/-- For any order `π` of a well-formed instance `i` with canonical encoding `x`, the certificate
`certificateOf i π` has at most `9 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {i : CodeGenerationParallelAssignmentsInstance}
    (hw : WellFormed i) (π : Equiv.Perm (Fin i.1)) :
    (bitEncode (certificateOf i π)).length ≤ 9 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨n, B, K⟩ := i
  set N := (bitEncode (n, B, K)).length
  have hn : n ≤ N := by
    rw [← show B.length = n from hw.1]
    exact (PolyRaw.length_le_encode_list B).trans
      ((PolyRaw.length_encode_fst_le (B, K)).trans (PolyRaw.length_encode_snd_le (n, B, K)))
  have hK : K.size ≤ N := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_snd_le (B, K)).trans (PolyRaw.length_encode_snd_le (n, B, K))
  dsimp only at π
  have hpos : (bitEncode (List.ofFn fun v : Fin n => (π.symm v : ℕ))).length ≤ n * (2 * n + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simp) (by
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact (π.symm v).2)
  have hmark : (bitEncode (List.ofFn fun v : Fin n =>
      if ∃ q, π.symm v < q ∧ ((v : ℕ) ∈ B.getD (π q) []) then 1 else 0)).length ≤
        n * (2 * 1 + 1) := by
    refine (list_nat_encode_length_le _ 1 ?_).trans (by simp)
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    split <;> simp
  simp only [certificateOf, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  generalize Set.ncard _ = k
  have hslack := Nat.size_le_size (Nat.sub_le K k)
  nlinarith [Nat.pow_le_pow_left hn 2]

attribute [local fun_prop] PolyRaw.zip PolyRaw.listSum

/-- **CODE GENERATION FOR PARALLEL ASSIGNMENTS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationParallelAssignments_mem_NP :
    codeGenerationParallelAssignmentsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat))
    (polyCanonical_prod hc (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_nat))
    ?_ ?_ (fun _ _ => check_sound) (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := CodeGenerationParallelAssignmentsInstance) x <;>
      simp [codeGenerationParallelAssignmentsDec, hx]
  · unfold check readOk
    simp only [← List.dedup_eq_self]
    fun_prop
  · rintro i ⟨hw, π, hπ⟩
    exact ⟨certificateOf i π, check_complete hw π hπ, by simpa using length_certificateOf_le hw π⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignments
