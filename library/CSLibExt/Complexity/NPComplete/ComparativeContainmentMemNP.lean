/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameHelpers
import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Encoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# COMPARATIVE CONTAINMENT belongs to NP

A certificate for an instance `(n, R, S)` is a list `Y` of numbers, which stands for the set of its
elements. The check `check (i, Y)` asks that the instance `i = (n, R, S)` is well formed, that every
element of `Y` is below `n`, and that the members of `S` that contain `Y` have at most the total
weight of the members of `R` that contain `Y`.

* `check_sound`: an instance with an accepted list is well formed and feasible.
* `check_complete`: a well-formed feasible instance `i` has an accepted list whose encoding has at
  most `|e(i)|²` bits, `e(i)` the canonical encoding of `i`. The list comes from a witness with at
  most `L + 1` elements, `L` the total number of elements of the members (`exists_short`).
* `polyCheck`: the check is a raw polynomial-time map
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `comparativeContainment_mem_NP`: COMPARATIVE CONTAINMENT belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The declarations on certificates with mask bits (`Certificate`, `maskOk`, `maskOk_iff`,
`sum_pick_covers`, `sum_pick_append_true`) and on raw bit strings (`normFrames_of_decode`,
`unframeBits_of_decode`, `ltRaw`) are used by the version with unit weights,
`CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.SSVerify (pick)

/-! ### Members that contain a set -/

/-- The certificate: the set `Y` as a list, the mask bits of the members of `R` and of `S`, the
total `t` and the slack `s`. -/
abbrev Certificate := List ℕ × List Bool × List Bool × ℕ × ℕ

/-- Every element of `Y` is an element of `E`. -/
def covers (Y E : List ℕ) : Bool := Y.all fun y => E.any fun e => decide (y = e)

/-- The mask `m` gives, member by member, whether the member of `C` contains `Y`. -/
def maskOk (Y : List ℕ) (C : List (List ℕ × ℕ)) (m : List Bool) : Bool :=
  decide (C.length = m.length) && (C.zip m).all fun p => p.2 == covers Y p.1.1

theorem covers_iff {Y E : List ℕ} : covers Y E = true ↔ ∀ y ∈ Y, y ∈ E := by
  simp [covers]

theorem maskOk_iff {Y : List ℕ} {C : List (List ℕ × ℕ)} {m : List Bool} :
    maskOk Y C m = true ↔ m = C.map fun T => covers Y T.1 := by
  rw [@eq_comm _ m, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [maskOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun hp => (h _ hp).symm⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => (h hp).symm⟩

/-- The total weight of the members of `C` that contain every element of the list `Y`. -/
private def listWeight (Y : List ℕ) (C : List (List ℕ × ℕ)) : ℕ :=
  (C.map fun T => if covers Y T.1 then T.2 else 0).sum

/-- When the list `Yl` has the same elements as `Y`, `listWeight Yl C` is the containing weight
of `Y`. -/
private theorem listWeight_eq {n : ℕ} {Y : Finset (Fin n)} {Yl : List ℕ}
    (hY : ∀ y : ℕ, y ∈ Yl ↔ ∃ k ∈ Y, (k : ℕ) = y) (C : List (List ℕ × ℕ)) :
    listWeight Yl C = containingWeight C Y := by
  simp [listWeight, containingWeight, covers_iff, hY]

-- For a list `Yl` with the same elements as `Y`, the weights that the containment mask of `Yl`
-- selects sum to the containing weight of `Y`.
theorem sum_pick_covers {n : ℕ} (C : List (List ℕ × ℕ)) (Y : Finset (Fin n))
    (Yl : List ℕ) (hY : ∀ y : ℕ, y ∈ Yl ↔ ∃ k ∈ Y, (k : ℕ) = y) :
    (pick (C.map (·.2)) (C.map fun T => covers Yl T.1)).sum = containingWeight C Y := by
  rw [← listWeight_eq hY]
  induction C with
  | nil => rfl
  | cons T C ih => cases h : covers Yl T.1 <;> simp_all [pick, listWeight]

-- For a mask with one bit per number, appending a number to the list and the bit `true` to the
-- mask adds that number to the selected sum. This is `ListChecks.sum_pick_append` on singletons.
theorem sum_pick_append_true :
    ∀ (ws : List ℕ) (m : List Bool), m.length = ws.length → ∀ s : ℕ,
      (pick (ws ++ [s]) (m ++ [true])).sum = (pick ws m).sum + s := by
  intro ws m hm s
  rw [ListChecks.sum_pick_append ws [s] [true] hm]
  simp [pick]

/-- The containing weight of `{y}` is zero when `y` lies in no member. -/
private theorem containingWeight_eq_zero {n : ℕ} {C : List (List ℕ × ℕ)} {y : Fin n}
    (h : ∀ T ∈ C, (y : ℕ) ∉ T.1) : containingWeight C {y} = 0 := by
  induction C with
  | nil => rfl
  | cons T C ih =>
    have hw : containingWeight (T :: C) {y} =
        (if ∀ k ∈ ({y} : Finset (Fin n)), (k : ℕ) ∈ T.1 then T.2 else 0) +
          containingWeight C {y} := rfl
    rw [hw, ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')]
    have hT := h T List.mem_cons_self
    simp [hT]

-- A feasible instance has a witness with at most `L + 1` elements, where `L` is the total
-- number of elements of the members: a witness with an element outside every member is
-- contained in no member, and so is that element alone.
theorem exists_short {i : ComparativeContainmentInstance}
    (h : ComparativeContainmentFeasible i) :
    ∃ Y : Finset (Fin i.1), containingWeight i.2.2 Y ≤ containingWeight i.2.1 Y ∧
      Y.card ≤ ((i.2.1 ++ i.2.2).map fun T => T.1.length).sum + 1 := by
  obtain ⟨Y, hY⟩ := h
  by_cases hU : ∀ y ∈ Y, ∃ T ∈ i.2.1 ++ i.2.2, (y : ℕ) ∈ T.1
  · refine ⟨Y, hY, ?_⟩
    have h₁ : Y.card ≤ ((i.2.1 ++ i.2.2).flatMap (·.1)).toFinset.card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun y hy => ?_) Fin.val_injective.injOn
      obtain ⟨T, hT, hyT⟩ := hU y hy
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap]
      exact ⟨T, hT, hyT⟩
    have h₂ := List.toFinset_card_le ((i.2.1 ++ i.2.2).flatMap (·.1))
    rw [List.length_flatMap] at h₂
    omega
  · push Not at hU
    obtain ⟨y, -, hy⟩ := hU
    refine ⟨{y}, ?_, by simp⟩
    rw [containingWeight_eq_zero fun T hT => hy T (List.mem_append_right _ hT),
      containingWeight_eq_zero fun T hT => hy T (List.mem_append_left _ hT)]

/-! ### Reading raw bit strings -/

-- Apply `FrameHelpers.normFrames_frames` to the blocks given by `decode_list_nat`.
theorem normFrames_of_decode {r : List Bool} {E : List ℕ} (h : bitDecode r = some E) :
    FrameHelpers.normFrames r = bitEncode E := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, FrameHelpers.normFrames_frames, encode_decoded_nat_blocks]

-- `FOTC.Internal.bitDecode_list_bool_eq_some_iff` makes the input canonical, so
-- `StreamScan.unframeBits_encode` applies directly.
theorem unframeBits_of_decode {r : List Bool} {bs : List Bool}
    (h : bitDecode r = some bs) : unframeBits r = bs := by
  rw [(Cslib.Complexity.FOTC.Internal.bitDecode_list_bool_eq_some_iff r bs).mp h,
    unframeBits_encode]

/-- A number `e` below `N`, read on `delimit N ++ e`. -/
def ltRaw (N e : List Bool) : Bool := decide (decodeNat e < decodeNat N)

/-! ### The check on decoded instances -/

/-- A weighted subset of `Fin n`: distinct elements (`List.dedup` changes nothing) below `n` and a
positive weight. -/
private def memberOk (n : ℕ) (T : List ℕ × ℕ) : Bool :=
  decide (T.1.dedup = T.1) && T.1.all (fun e => decide (e < n)) && decide (0 < T.2)

private theorem memberOk_iff {n : ℕ} {T : List ℕ × ℕ} :
    memberOk n T = true ↔ WeightedSubsetWellFormed n T := by
  simp [memberOk, WeightedSubsetWellFormed, List.dedup_eq_self, and_assoc]

/-- The check of a pair `(i, Y)` of a decoded instance `i = (n, R, S)` and a list `Y`: `i` is well
formed, the elements of `Y` are below `n`, and the members of `S` that contain `Y` have at most the
total weight of the members of `R` that contain `Y`. -/
private def check (z : ComparativeContainmentInstance × List ℕ) : Bool :=
  z.1.2.1.all (memberOk z.1.1) && z.1.2.2.all (memberOk z.1.1) &&
    z.2.all (fun y => decide (y < z.1.1)) &&
    decide (listWeight z.2 z.1.2.2 ≤ listWeight z.2 z.1.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check memberOk listWeight covers
  fun_prop

/-- **Soundness.** An instance with an accepted list is well formed and feasible. -/
private theorem check_sound {i : ComparativeContainmentInstance} {Y : List ℕ}
    (h : check (i, Y) = true) : WellFormed i ∧ ComparativeContainmentFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, memberOk_iff] at h
  obtain ⟨⟨hw, hY⟩, h⟩ := h
  have hYf : ∀ y : ℕ, y ∈ Y ↔ ∃ k ∈ Finset.univ.filter fun k : Fin i.1 => (k : ℕ) ∈ Y,
      (k : ℕ) = y := fun y => by
    simpa [Fin.exists_iff] using hY y
  exact ⟨hw, _, by rwa [listWeight_eq hYf, listWeight_eq hYf] at h⟩

/-- **Completeness.** A well-formed feasible instance has an accepted list whose encoding has at
most `m²` bits, where `m` is the number of bits of the canonical encoding of the instance. -/
private theorem check_complete {i : ComparativeContainmentInstance} (hw : WellFormed i)
    (hf : ComparativeContainmentFeasible i) :
    ∃ Y, check (i, Y) = true ∧ (bitEncode Y).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨Y, hY, hcard⟩ := exists_short hf
  have hYl : ∀ y : ℕ, y ∈ Y.toList.map Fin.val ↔ ∃ k ∈ Y, (k : ℕ) = y := by simp
  have hlt : ∀ y ∈ Y.toList.map Fin.val, y < i.1 := by simp
  refine ⟨_, ?_, (list_nat_encode_length_le _ i.1.size fun y hy =>
    Nat.size_le_size (hlt y hy).le).trans ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, memberOk_iff,
      listWeight_eq hYl]
    exact ⟨⟨hw, hlt⟩, hY⟩
  · -- The members list at most one element per bit of their encoding.
    have hL (C : List (List ℕ × ℕ)) := sum_le_of_decode (fun T => T.1.length)
      (fun _ _ => decoded_fst_list_length_le) (bitDecode_bitEncode C)
    have hR := hL i.2.1
    have hS := hL i.2.2
    simp only [List.map_append, List.sum_append] at hcard
    simp only [pow_two, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      List.length_map, Finset.length_toList]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **COMPARATIVE CONTAINMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparativeContainment_mem_NP :
    comparativeContainmentDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  have cm := polyCanonical_list (polyCanonical_prod cl polyCanonical_nat)
  have dm := polyDecodable_list (polyDecodable_prod dl polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cm cm))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dm dm)) cl dl
    (P := fun i => WellFormed i ∧ ComparativeContainmentFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (Polynomial.X ^ 2) fun i h => by simpa using check_complete h.1 h.2
  cases h : bitDecode (α := ComparativeContainmentInstance) x <;>
    simp [comparativeContainmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
