/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat

/-!
# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with B = 31 belongs to NP

Both the number of variables and the memory bound are binary. Instead of listing all
variables or all bytes, give a table of locations for the instructions and their targets,
plus a list of reserved second bytes. A count guarantees that the unmentioned variables
fit: first inject *all* objects into the nonreserved bytes, then permute those bytes to
agree with the table. The table needs no sorting: starting at index zero, every instruction
except the last must have a successor in the table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open CodeGenerationUnfixedVariableLocations (targetLocation)

private abbrev Input := CodeGenerationUnfixedVariableLocationsFixedBoundInstance
private abbrev Object (i : Input) := Fin i.2.1.length ⊕ Fin i.1
private abbrev Key := ℕ × ℕ
-- A key and its address.
private abbrev Row := Key × ℕ
-- The location table and the reserved bytes.
private abbrev Cert := List Row × List ℕ

private def key {i : Input} : Object i → Key
  | .inl x => (0, x.val)
  | .inr v => (1, v.val)

private theorem key_inj {i : Input} : Function.Injective (key (i := i)) := by
  rintro (x | v) (y | w) <;> simp [key, Fin.val_inj]

private abbrev Compatible (r s : Row) : Prop :=
  (r.1 = s.1 ↔ r.2 = s.2) ∧ (r.1.1 = 0 → s.1.1 = 0 → r.1.2 < s.1.2 → r.2 < s.2)

private abbrev Step (i : Input) (c : Cert) (r : Row) : Prop :=
  (r.1.2 + 1 = i.2.1.length ∨ ∃ s ∈ c.1, s.1 = (0, r.1.2 + 1)) ∧
  ∃ s ∈ c.1, s.1 = i.2.1.getD r.1.2 (0, 0) ∧
    ((r.2 < s.2 + 31 ∧ s.2 < r.2 + 31) ∨ r.2 + 1 ∈ c.2)

private abbrev Check (i : Input) (c : Cert) : Prop :=
  i.2.1.length + i.1 + c.2.length ≤ i.2.2 ∧ 0 < i.2.2 ∧
  (∀ e ∈ i.2.1, (e.1 = 0 ∧ e.2 < i.2.1.length) ∨ (e.1 = 1 ∧ e.2 < i.1)) ∧
  (i.2.1.length = 0 ∨ ∃ r ∈ c.1, r.1 = (0, 0)) ∧ (∀ b ∈ c.2, b ≤ i.2.2) ∧
  ∀ r ∈ c.1, (1 ≤ r.2 ∧ r.2 ≤ i.2.2) ∧ r.2 ∉ c.2 ∧ (∀ s ∈ c.1, Compatible r s) ∧
    (r.1.1 = 0 → Step i c r)

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyCheck : PolyRaw fun z : Input × Cert => decide (Check z.1 z.2) := by
  unfold Check Step Compatible
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_implies, dite_eq_ite, decide_not, Bool.decide_iff_dist, Bool.beq_eq_decide_eq]
  fun_prop

private theorem target_exists {i : Input} (hw : WellFormed i) (x : Fin i.2.1.length) :
    ∃ u : Object i, key u = i.2.1.getD x.val (0, 0) ∧
      ∀ f : Object i → ℕ, targetLocation (i.1, i.2.1, 31, i.2.2) f x = f u := by
  rw [List.getD_eq_getElem _ _ x.isLt]
  have h := hw.1 i.2.1[x.val] (List.getElem_mem x.isLt)
  change (i.2.1[x.val].1 = 0 ∧ i.2.1[x.val].2 < i.2.1.length) ∨
    (i.2.1[x.val].1 = 1 ∧ i.2.1[x.val].2 < i.1) at h
  rcases h with ⟨ht, hj⟩ | ⟨ht, hj⟩
  · refine ⟨.inl ⟨_, hj⟩, Prod.ext ht.symm rfl, fun f => ?_⟩
    simp [targetLocation, ht, hj]
  · refine ⟨.inr ⟨_, hj⟩, Prod.ext ht.symm rfl, fun f => ?_⟩
    simp [targetLocation, ht, hj]

private theorem covered {i : Input} {c : Cert} (h : Check i c) (j : ℕ)
    (hj : j < i.2.1.length) : ∃ r ∈ c.1, r.1 = (0, j) := by
  obtain ⟨-, -, -, h0, -, h⟩ := h
  induction j with
  | zero => exact h0.resolve_left (by omega)
  | succ j ih =>
    obtain ⟨r, hr, he⟩ := ih (by omega)
    have hs := ((h r hr).2.2.2 (congrArg Prod.fst he)).1
    rw [he] at hs
    exact hs.resolve_left (by dsimp; omega)

private def bytes (M : ℕ) := Finset.Icc 1 M

private theorem card_bytes (M : ℕ) : (bytes M).card = M := by
  simp [bytes, Nat.card_Icc]

/-- Fill in the missing objects without using reserved bytes or moving listed objects. -/
private theorem extend_table {i : Input} {c : Cert} (h : Check i c) :
    ∃ f : Object i → ℕ, (∀ u, 1 ≤ f u ∧ f u ≤ i.2.2) ∧ Function.Injective f ∧
      (∀ u, f u ∉ c.2) ∧ ∀ u r, r ∈ c.1 → r.1 = key u → f u = r.2 := by
  classical
  obtain ⟨hc, -, -, -, -, h⟩ := h
  let B := bytes i.2.2 \ c.2.toFinset
  have hb : Fintype.card (Object i) ≤ B.card := by
    have hd := Finset.le_card_sdiff c.2.toFinset (bytes i.2.2)
    rw [card_bytes] at hd
    simp only [Object, Fintype.card_sum, Fintype.card_fin]
    exact le_trans (by have := c.2.toFinset_card_le; omega) hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Object i) ≤ Fintype.card B by simpa using hb)
  let D := {u : Object i // ∃ r ∈ c.1, r.1 = key u}
  have hh (u : D) : ∃ r ∈ c.1, r.1 = key u.val := u.property
  choose R hR hk using hh
  have hr (u : D) : (R u).2 ∈ B := by
    obtain ⟨ha, hn, -⟩ := h _ (hR u)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ha, fun hm => hn (List.mem_toFinset.mp hm)⟩
  let a : D → B := fun u => ⟨_, hr u⟩
  have ha : Function.Injective a := by
    intro u v huv
    have he := ((h _ (hR u)).2.2.1 _ (hR v)).1.mpr (congrArg Subtype.val huv)
    exact Subtype.ext (key_inj ((hk u).symm.trans (he.trans (hk v))))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : D => e u.val) a
    (e.injective.comp Subtype.val_injective) ha
  refine ⟨fun u => (σ (e u)).val, fun u => Finset.mem_Icc.mp
    (Finset.mem_sdiff.mp (σ (e u)).property).1,
    Subtype.val_injective.comp (σ.injective.comp e.injective),
    fun u hu => (Finset.mem_sdiff.mp (σ (e u)).property).2 (List.mem_toFinset.mpr hu), ?_⟩
  intro u r hr' he
  let v : D := ⟨u, r, hr', he⟩
  exact (congrArg Subtype.val (hσ v)).trans
    (((h _ (hR v)).2.2.1 r hr').1.mp ((hk v).trans he.symm))

private theorem check_sound {i : Input} {c : Cert} (h : Check i c) :
    WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i := by
  have hw : WellFormed i := ⟨h.2.2.1, Nat.zero_lt_succ 30, h.2.1⟩
  obtain ⟨f, hb, hi, hL, hT⟩ := extend_table h
  have ht := h.2.2.2.2.2
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocations.CodeGenerationUnfixedVariableLocationsFeasible,
    withBound]
  refine ⟨hw, f, hb, hi, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨r, hr, he⟩ := covered h x.val x.isLt
    obtain ⟨s, hs, hd⟩ := covered h y.val y.isLt
    rw [hT (.inl x) r hr he, hT (.inl y) s hs hd]
    apply ((ht r hr).2.2.1 s hs).2 (congrArg Prod.fst he) (congrArg Prod.fst hd)
    rw [he, hd]
    exact hxy
  · intro x
    obtain ⟨r, hr, he⟩ := covered h x.val x.isLt
    obtain ⟨u, hu, hf⟩ := target_exists hw x
    obtain ⟨s, hs, hd, hcase⟩ := ((ht r hr).2.2.2 (congrArg Prod.fst he)).2
    rw [he] at hd
    rw [hf, hT (.inl x) r hr he, hT u s hs (hd.trans hu.symm)]
    rcases hcase with hd | hm
    · exact .inl (by omega)
    · exact .inr ⟨h.2.2.2.2.1 _ hm, by rintro ⟨v, hv⟩; exact hL v (hv ▸ hm)⟩

private def row {i : Input} (f : Object i → ℕ) (u : Object i) : Row := (key u, f u)

private theorem check_complete {i : Input} (hw : WellFormed i)
    (hf : CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i) :
    ∃ c : Cert, Check i c ∧ c.1.length ≤ 2 * i.2.1.length ∧ c.2.length ≤ i.2.1.length ∧
      ∀ r ∈ c.1, r.1.1 ≤ i.2.2 ∧ r.1.2 ≤ i.2.2 := by
  classical
  dsimp only [CodeGenerationUnfixedVariableLocationsFixedBoundFeasible,
    CodeGenerationUnfixedVariableLocations.CodeGenerationUnfixedVariableLocationsFeasible,
    withBound] at hf
  obtain ⟨f, hb, hi, hmono, hspan⟩ := hf
  change Object i → ℕ at f
  change ∀ u, 1 ≤ f u ∧ f u ≤ i.2.2 at hb
  choose t ht hloc using target_exists hw
  let U : List (Object i) := List.ofFn Sum.inl ++ List.ofFn t
  let T := U.map (row f)
  have hI (x : Fin i.2.1.length) : row f (.inl x) ∈ T :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨x, rfl⟩))
  have htarget (x : Fin i.2.1.length) : row f (t x) ∈ T :=
    List.mem_map_of_mem (List.mem_append_right _ (List.mem_ofFn.mpr ⟨x, rfl⟩))
  -- Reserve just those successor addresses that are in memory and vacant.
  let S := (Finset.univ.image fun x : Fin i.2.1.length => f (.inl x) + 1).filter
    fun b => b ≤ i.2.2 ∧ b ∉ Set.range f
  have hS (b : ℕ) (h : b ∈ S) : b ≤ i.2.2 ∧ b ∉ Set.range f := (Finset.mem_filter.mp h).2
  have hdis : Disjoint (Finset.univ.image f) S := by
    refine Finset.disjoint_left.mpr fun b hb' hs => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hb'
    exact (hS _ hs).2 ⟨u, rfl⟩
  have hsub : Finset.univ.image f ∪ S ⊆ bytes i.2.2 := by
    intro b h
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
      exact hb u
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨by omega, (hS _ h).1⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hi,
    Finset.card_univ, card_bytes] at hcount
  simp only [Fintype.card_sum, Fintype.card_fin] at hcount
  have hlen : S.card ≤ i.2.1.length := by
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have hM : 0 < i.2.2 := hw.2.2
  refine ⟨(T, S.toList), ⟨by simpa using hcount, hM, hw.1, ?_,
    fun b h => (hS b (Finset.mem_toList.mp h)).1, ?_⟩,
    by simp [T, U, two_mul], by simpa using hlen, ?_⟩
  · by_cases h : i.2.1.length = 0
    · exact Or.inl h
    · exact Or.inr ⟨_, hI ⟨0, Nat.pos_of_ne_zero h⟩, rfl⟩
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨hb u, fun h => (hS _ (Finset.mem_toList.mp h)).2 ⟨u, rfl⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
      refine ⟨key_inj.eq_iff.trans hi.eq_iff.symm, ?_⟩
      cases u with
      | inr v => simp [row, key]
      | inl x =>
        cases v with
        | inr w => simp [row, key]
        | inl y => exact fun _ _ h => hmono x y h
    · cases u with
      | inr v => simp [row, key]
      | inl x =>
        intro _
        refine ⟨?_, _, htarget x, ht x, ?_⟩
        · by_cases h : x.val + 1 = i.2.1.length
          · exact Or.inl h
          · exact Or.inr ⟨_, hI ⟨x.val + 1, by omega⟩, rfl⟩
        · rcases hspan x with h | h
          · rw [hloc x f] at h
            change ((f (.inl x) : ℤ) - f (t x)).natAbs < 31 at h
            left
            change f (.inl x) < f (t x) + 31 ∧ f (t x) < f (.inl x) + 31
            omega
          · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, h⟩))
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    cases u <;> simp only [row, key] <;> omega

/-! ### Polynomial tests on decoded data

Each test below works on every decodable payload, not just on the output of `bitEncode`.
The running-time proof also covers arbitrary malformed strings. For a bounded quantifier,
pass the whole context and one list element to the test of the body.
-/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def Reads (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → bitDecode (F s) = some (f x)

def Tests (P : α → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → (F s = true ↔ P x)

-- Keep the public interface used by other verifiers, with the shared decoded test rules.
theorem readsId : Reads (fun x : α => x) :=
  Decoded.source

theorem readsConst (b : β) : Reads (fun _ : α => b) :=
  Decoded.fixed b

theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun x => (f x).1 :=
  Decoded.Reads.left h

theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun x => (f x).2 :=
  Decoded.Reads.right h

theorem Reads.up {f : α → β} (h : Reads f) : Reads fun x : α × γ => f x.1 :=
  Decoded.Reads.up h

theorem Reads.atD {f : α → List β} {j : α → ℕ} (h : Reads f) (hj : Reads j) (b : β) :
    Reads fun x => (f x).getD (j x) b :=
  Decoded.Reads.getD h hj b

variable {P Q : α → Prop} {a b c : α → ℕ}

theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∧ Q x :=
  Decoded.Tests.both hp hq

theorem Tests.or (hp : Tests P) (hq : Tests Q) : Tests fun x => P x ∨ Q x :=
  let ⟨_, hF, h⟩ := Decoded.Tests.imp (Decoded.Tests.neg hp) hq
  ⟨_, hF, fun s x hx => (h s x hx).trans or_iff_not_imp_left.symm⟩

theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests fun x => a x = b x :=
  Decoded.Reads.eq ha hb

theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests fun x => a x < b x :=
  Decoded.Reads.lt ha hb

theorem Reads.le (ha : Reads a) (hb : Reads b) : Tests fun x => a x ≤ b x :=
  Decoded.Reads.le ha hb

theorem Reads.addEq (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests fun x => a x + b x = c x :=
  Decoded.Reads.eq (Decoded.Reads.add ha hb) hc

theorem Reads.count {f : α → List β} (hf : Reads f) (ha : Reads a) :
    Tests fun x => (f x).length = a x :=
  Decoded.Reads.lenEq hf ha

theorem Reads.all {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun z : α × β => p z.1 z.2) : Tests fun x => ∀ y ∈ f x, p x y :=
  Decoded.Reads.all hf (R := p) hp

theorem Reads.ex {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Tests fun z : α × β => p z.1 z.2) : Tests fun x => ∃ y ∈ f x, p x y :=
  Decoded.Reads.ex hf (R := p) hp

end Tests

/-! ### Certificate size and membership -/

private theorem short_cert {i : Input} {c : Cert} (h : Check i c)
    (hT : c.1.length ≤ 2 * i.2.1.length) (hL : c.2.length ≤ i.2.1.length)
    (hk : ∀ r ∈ c.1, r.1.1 ≤ i.2.2 ∧ r.1.2 ≤ i.2.2) :
    (bitEncode c).length ≤ 60 * ((bitEncode i).length + 1) ^ 2 := by
  let N := (bitEncode i).length
  have hn : i.2.1.length ≤ N := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hs {a : ℕ} (ha : a ≤ i.2.2) : (bitEncode a).length ≤ N :=
    (PolyRaw.length_encode_nat_mono ha).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have h₁ := (PolyRaw.length_encode_list_le c.1 (7 * N + 3) fun r hr => by
    simp only [PolyRaw.length_encode_prod]
    linarith only [hs (hk r hr).1, hs (hk r hr).2, hs (h.2.2.2.2.2 r hr).1.2]).trans
      (Nat.mul_le_mul_right _ (hT.trans (Nat.mul_le_mul_left 2 hn)))
  have h₂ := (PolyRaw.length_encode_list_le c.2 N fun b hb => hs (h.2.2.2.2.1 b hb)).trans
    (Nat.mul_le_mul_right _ (hL.trans hn))
  rw [PolyRaw.length_encode_prod]
  change _ ≤ 60 * (N + 1) ^ 2
  nlinarith only [h₁, h₂]

/-- **CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationUnfixedVariableLocationsFixedBound_mem_NP :
    codeGenerationUnfixedVariableLocationsFixedBoundDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cp cn)) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dp dn)) (polyDecodable_list dn))
    (fun x => ?_) polyCheck (fun _ _ h => check_sound (of_decide_eq_true h))
    (Polynomial.C 60 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases hx : bitDecode (α := Input) x <;>
      simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, hx]
  · obtain ⟨c, hc, hT, hL, hk⟩ := check_complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using short_cert hc hT hL hk⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound
