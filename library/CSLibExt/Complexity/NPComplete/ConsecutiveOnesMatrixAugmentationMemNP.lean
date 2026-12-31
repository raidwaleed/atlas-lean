/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP

The verifier checks that every row has the declared width and the budget is positive.
For a nonempty list of rows it checks a proposed column permutation and a list of cells to
set to one within the budget. It enumerates the rows from the input and checks every triple
of positions in the proposed order. Repeated or out-of-range changes cannot help: each actual
change needs a distinct list entry. With no rows and a positive budget, two empty lists
suffice even when the binary width is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolyTimeKit

private abbrev Instance := ConsecutiveOnesMatrixAugmentationInstance
private abbrev Changes := List (ℕ × ℕ)

/-! ### Framed permutations -/

-- The values of a permutation of `Fin n`, in order, as a list of frames. Shared with other
-- consecutive-ones verifiers.
def order {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Bool :=
  ((List.ofFn fun j => encodeNat (σ j).val).map delimit).flatten

-- Each index must be canonical so that two encodings of the same number cannot pass
-- the multiplicity check.
private def indexOk (N a : List Bool) : Bool :=
  decide (a.getLast? ≠ some false) && decide (decodeNat a < decodeNat N)

-- Whether `xs` is `order σ` for a permutation `σ` of `Fin (decodeNat N)` (`isOrder_iff`).
@[no_expose] def isOrder (N xs : List Bool) : Bool :=
  frameCountEq N xs && allF indexOk N xs && FrameCount.countCheck false xs [true, true]

theorem isOrder_iff {N xs : List Bool} {n : ℕ} (hn : decodeNat N = n) :
    isOrder N xs = true ↔ ∃ σ : Equiv.Perm (Fin n), xs = order σ := by
  constructor
  · intro h
    obtain ⟨bs, hb⟩ : ∃ bs, undelimitBlocks xs = some bs := by
      cases he : undelimitBlocks xs with
      | none => simp [isOrder, frameCountEq, he] at h
      | some bs => exact ⟨bs, rfl⟩
    simp only [isOrder, frameCountEq, allF, FrameCount.countCheck, hb, hn, indexOk,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_cons, List.length_nil,
      beq_iff_eq, decide_eq_false_iff_not, not_le] at h
    obtain ⟨⟨hl, hc⟩, hu⟩ := h
    clear hn
    subst n
    have hnd : bs.Nodup := by
      apply List.nodup_iff_count_eq_one.mpr
      intro a ha
      have := hu a ha
      have := List.count_pos_iff.mpr ha
      omega
    let f : Fin bs.length → Fin bs.length := fun j =>
      ⟨decodeNat (bs.get j), (hc _ (bs.get_mem j)).2⟩
    have he (j : Fin bs.length) : encodeNat (f j).val = bs.get j := by
      change encodeNat (decodeNat _) = _
      rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        Cslib.Complexity.FramedCNF.normalizeNat, ite_eq_right (hc _ (bs.get_mem j)).1]
    have hi : Function.Injective f := by
      intro j k hjk
      apply hnd.injective_get
      rw [← he j, ← he k, hjk]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), ?_⟩
    change xs = ((List.ofFn fun j => encodeNat (f j).val).map delimit).flatten
    simp only [he, List.ofFn_get, blocks_decode_sound hb]
  · rintro ⟨σ, rfl⟩
    let b := fun j => encodeNat (σ j).val
    have hnd : (List.ofFn b).Nodup := by
      apply List.nodup_ofFn.mpr
      intro j k h
      apply σ.injective
      apply Fin.ext
      simpa [b, decode_encodeNat] using congrArg decodeNat h
    change isOrder N ((List.ofFn b).map delimit).flatten = true
    simp only [isOrder, frameCountEq, allF, FrameCount.countCheck, undelimitBlocks_flatten_delimit,
      hn, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rw [List.forall_mem_ofFn_iff]
      intro j
      suffices (encodeNat (σ j).val).getLast? ≠ some false by
        simp [indexOk, b, this, decode_encodeNat, hn]
      intro h
      have he := Cslib.Complexity.FramedCNF.normalizeNat_encodeNat (σ j).val
      simp [Cslib.Complexity.FramedCNF.normalizeNat, h] at he
    · intro a ha
      rw [List.count_eq_one_of_mem hnd ha]
      rfl

-- A check on every frame of `order σ` is a check at every index of `Fin n`. Shared with other
-- consecutive-ones verifiers.
theorem all_order {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : List Bool → List Bool → Bool) (c : List Bool) :
    allF P c (order σ) = true ↔ ∀ j : Fin n, P c (encodeNat j.val) = true := by
  simp only [allF, order, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.forall_mem_ofFn_iff]
  constructor
  · intro h j
    simpa using h (σ.symm j)
  · exact fun h j => h (σ j)

-- The frame of `order σ` at index `j` is `σ j`. Shared with other consecutive-ones verifiers.
theorem at_order {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    frameAt (encodeNat j.val) (order σ) = encodeNat (σ j).val := by
  rw [frameAt, order, undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD_eq_getElem?_getD]

theorem polyOrder {d xs : List Bool → List Bool} (hd : IsPolyTime d)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => isOrder (d s) (xs s) := by
  have hlast (a : List Bool) (q : Option Bool) :
      scan (fun _ b => (some b, [])) (fun t => [decide (t ≠ some false)]) q a =
        [decide (a.getLast?.or q ≠ some false)] := by
    induction a generalizing q with
    | nil => rfl
    | cons b a ih => simp only [scan, ih, List.getLast?_cons, Option.or_some, Option.some_or,
        List.nil_append]
  have hcan : IsPolyTime fun s => decide ((afterFrame s).getLast? ≠ some false) := by
    simpa only [hlast, Function.comp_apply, Option.or_none, List.headD_cons] using
      polyHead (polyAfterFrame.comp
        (polyScan (fun _ b => (some b, [])) (fun t => [decide (t ≠ some false)]) none))
  have hi : IsPolyTime fun s => indexOk (firstFrame s) (afterFrame s) :=
    combine Bool.and hcan (polyNatLt polyAfterFrame polyFirstFrame)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hd hxs) (polyAllF hi hd hxs))
    ((polyPair hxs (PolyRaw.const [true, true]).isPolyTime).comp
      (FrameCount.isPolyTime_countCheck false))

/-! ### Reading the augmented matrix -/

-- The matrix `A` with the cells listed in `d` set to one.
def filled (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r : Fin i.2.1.length) (c : Fin i.1) : Bool :=
  entry i r c || d.contains (r.val, c.val)

-- The context carries the column permutation, the original row, its index and the changes.
private def rowData (U row r D : List Bool) := delimit U ++ (delimit row ++ (delimit r ++ D))

private def cell (s j : List Bool) : Bool :=
  let c := frameAt j (firstFrame s)
  let rd := afterFrame (afterFrame s)
  (frameAt c (firstFrame (afterFrame s))).headD false ||
    anyF (fun k p => decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
      decide (decodeNat (afterFrame k) = decodeNat (afterFrame p)))
      (delimit (firstFrame rd) ++ c) (afterFrame rd)

private def triple (s z : List Bool) : Bool :=
  let y := firstFrame s
  let x := firstFrame (afterFrame s)
  let t := afterFrame (afterFrame s)
  decide (decodeNat y < decodeNat x) || decide (decodeNat z < decodeNat y) ||
    !cell t x || !cell t z || cell t y

private def middle (s y : List Bool) : Bool :=
  allF triple (delimit y ++ s) (firstFrame (afterFrame s))

private def leftEnd (s x : List Bool) : Bool :=
  allF middle (delimit x ++ s) (firstFrame s)

private def rowCheck (s r : List Bool) : Bool :=
  let U := firstFrame (afterFrame s)
  allF leftEnd (rowData U (frameAt r (firstFrame s)) r (afterFrame (afterFrame s))) U

-- Every row of `filled` has consecutive ones in the column order `U` (`grid_iff`).
@[no_expose] def grid (A R U D : List Bool) : Bool :=
  allF rowCheck (delimit A ++ (delimit U ++ D)) R

private theorem cell_eq {i : Instance} {A D : List Bool} {d : Changes}
    (hw : WellFormed i) (hA : bitDecode A = some i.2.1) (hD : bitDecode D = some d)
    (σ : Equiv.Perm (Fin i.1)) (r : Fin i.2.1.length) (j : Fin i.1) :
    cell (rowData (order σ) (frameAt (encodeNat r.val) A) (encodeNat r.val) D)
      (encodeNat j.val) = filled i d r (σ j) := by
  have hr : bitDecode (frameAt (encodeNat r.val) A) = some (i.2.1.get r) := by
    simpa [decode_encodeNat] using frameAt_decode hA (j := encodeNat r.val)
      (by simp [decode_encodeNat])
  have hc : (σ j).val < (i.2.1.get r).length := by
    rw [hw.1 _ (List.get_mem _ _)]
    exact (σ j).isLt
  have hb := frameAt_decode hr (j := encodeNat (σ j).val) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hb
  simp only [cell, rowData, firstFrame_delimit, afterFrame_delimit, at_order,
    bool_eq_of_decode hb, List.headD_cons, filled, entry, List.getD_eq_getElem _ _ hc]
  congr 1
  rw [← List.any_beq', anyF_decode hD]
  rintro p ⟨a, b⟩ hp
  obtain ⟨ha, hb'⟩ := decode_pair_fields hp
  rw [Bool.eq_iff_iff]
  simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, Option.some.inj ha,
    Option.some.inj hb', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
  simp only [eq_comm]

theorem grid_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {A D : List Bool}
    {d : List (ℕ × ℕ)} (hw : WellFormed i) (hA : bitDecode A = some i.2.1)
    (hD : bitDecode D = some d)
    (ρ : Equiv.Perm (Fin i.2.1.length)) (σ : Equiv.Perm (Fin i.1)) :
    grid A (order ρ) (order σ) D = true ↔
      ∀ (r : Fin i.2.1.length) (x y z : Fin i.1), x ≤ y → y ≤ z →
        filled i d r (σ x) = true → filled i d r (σ z) = true → filled i d r (σ y) = true := by
  have he := cell_eq hw hA hD σ
  unfold rowData at he
  simp only [grid, all_order, rowCheck, firstFrame_delimit, afterFrame_delimit, leftEnd,
    middle, triple, rowData, decode_encodeNat, he]
  simp [imp_iff_not_or, or_assoc]

private theorem polyCell {s j : List Bool → List Bool} (hs : IsPolyTime s) (hj : IsPolyTime j) :
    IsPolyTime fun x => cell (s x) (j x) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hc := polyFrameAt hj (hs.comp F)
  have hrd := (hs.comp T).comp T
  exact combine Bool.or (polyHead (polyFrameAt hc ((hs.comp T).comp F)))
    (polyAnyF (P := fun k p => decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
        decide (decodeNat (afterFrame k) = decodeNat (afterFrame p)))
      (combine Bool.and (polyNatEq (F.comp F) (T.comp F)) (polyNatEq (F.comp T) (T.comp T)))
      (polyPack (hrd.comp F) hc) (hrd.comp T))

theorem polyGrid {A R U D : List Bool → List Bool} (hA : IsPolyTime A)
    (hR : IsPolyTime R) (hU : IsPolyTime U) (hD : IsPolyTime D) :
    IsPolyTime fun s => grid (A s) (R s) (U s) (D s) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hx := (F.comp T).comp F
  have hy := F.comp F
  have ht := (F.comp T).comp T
  have h₃ : IsPolyTime fun s => triple (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatLt hy hx) (polyNatLt T hy)) (polyNotB (polyCell ht hx)))
      (polyNotB (polyCell ht T))) (polyCell ht hy)
  have h₂ : IsPolyTime fun s => middle (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyPack T F) hx
  have h₁ : IsPolyTime fun s => leftEnd (firstFrame s) (afterFrame s) :=
    polyAllF h₂ (polyPack T F) hy
  have hr : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    polyAllF h₁ (polyPack hx (polyPack (polyFrameAt T hy) (polyPack T ht))) hx
  exact polyAllF hr (polyPack hA (polyPack hU hD)) hR

/-! ### The verifier on decoded instances and certificates -/

private theorem order_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    order σ = bitEncode (List.ofFn fun j => (σ j).val) := by
  rw [PolyRaw.encode_list, List.map_ofFn]
  rfl

private def verify (p : Instance × List ℕ × Changes) : Bool :=
  let i := p.1
  let u := bitEncode p.2.1
  (i.2.1.all (fun row => decide (row.length = i.1)) && decide (0 < i.2.2)) &&
    (decide (i.2.1.length = 0) || (!decide (i.2.2 < p.2.2.length) &&
      (isOrder (encodeNat i.1) u &&
        grid (bitEncode i.2.1) (order (Equiv.refl (Fin i.2.1.length))) u (bitEncode p.2.2))))

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  refine PolyRaw.and_comp (by fun_prop) (PolyRaw.or_comp (by fun_prop)
    (PolyRaw.and_comp (by fun_prop) ?_))
  obtain ⟨R, hR, he⟩ := PolyRaw.rangeLength (α := List Bool)
  have F := polyFirstFrame
  have T := polyAfterFrame
  have A := (F.comp T).comp F
  have h := combine Bool.and (polyOrder (F.comp F) (T.comp F))
    (polyGrid A (A.comp hR) (T.comp F) (T.comp T))
  refine ⟨_, polyBit h, fun p => ?_⟩
  have hr : List.ofFn (@Fin.val p.1.2.1.length) = List.range p.1.2.1.length := by
    apply List.ext_getElem <;> simp
  simp only [Function.comp_apply, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
    he, order_eq, Equiv.refl_apply, hr, PolyRaw.encode_bool, PolyRaw.encode_nat]

-- The input fields pass the shape test exactly for a well-formed instance. Shared with other
-- consecutive-ones verifiers.
theorem shape_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {N A K : List Bool}
    (hn : decodeNat N = i.1) (ha : bitDecode A = some i.2.1) (hk : decodeNat K = i.2.2) :
    (allF frameCountEq N A && decide (decodeNat [] < decodeNat K)) = true ↔ WellFormed i := by
  have he : allF frameCountEq N A = i.2.1.all fun a => decide (a.length = i.1) := by
    rw [allF_decode ha]
    intro b a hb
    rw [frameCountEq_decode hb, hn]
  rw [he, hk, show decodeNat [] = 0 from rfl]
  simp [WellFormed]

private theorem sound (i : Instance) (w : List ℕ × Changes) (h : verify (i, w) = true) :
    WellFormed i ∧ ConsecutiveOnesMatrixAugmentationFeasible i := by
  obtain ⟨u, d⟩ := w
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨hw, h⟩ := h
  refine ⟨hw, ?_⟩
  rcases h with hzero | ⟨hbudget, hu, hg⟩
  · refine ⟨entry i, fun _ _ => id, ?_, Equiv.refl _, fun r => ?_⟩
    · simp
    · have := r.isLt
      omega
  obtain ⟨σ, hσ⟩ := (isOrder_iff (decode_encodeNat i.1)).mp hu
  rw [hσ] at hg
  refine ⟨filled i d, fun r c hrc => by simp [filled, hrc], ?_, σ,
    (grid_iff (i := i) hw (bitDecode_bitEncode _) (bitDecode_bitEncode _) (Equiv.refl _) σ).mp hg⟩
  refine le_trans ?_ ((List.toFinset_card_le d).trans hbudget)
  apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val))
  · intro p hp
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hp
    simpa [filled, h₁] using h₂
  · intro p _ q _ he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

/-! ### Short certificates -/

theorem length_order {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (order σ).length ≤ n * (2 * n + 1) := by
  rw [order_eq]
  apply bounded_nat_list_encode_length_le _ n (by simp)
  rw [List.forall_mem_ofFn_iff]
  exact fun j => (σ j).isLt

-- With at least one row, both dimensions and the number of cells are raw-input bounded. Shared
-- with other consecutive-ones verifiers.
theorem dimensions {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hm : i.2.1.length ≠ 0) :
    i.2.1.length ≤ x.length ∧ i.1 ≤ x.length ∧ i.2.1.length * i.1 ≤ x.length := by
  obtain ⟨n, rows, k⟩ := i
  have hm' := decoded_middle_list_length_le hx
  obtain ⟨N, t, rfl, _, ht⟩ := decoded_pair_parts hx
  obtain ⟨A, K, rfl, ha, _⟩ := decoded_pair_parts ht
  have hs := sum_le_of_decode (List.length (α := Bool)) (fun _ _ h => decoded_list_length_le h) ha
  have he : rows.map List.length = rows.map (fun _ => n) := List.map_congr_left hw.1
  rw [he, List.map_const', List.sum_replicate, smul_eq_mul] at hs
  have hl : n ≤ rows.length * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
  refine ⟨hm', ?_, ?_⟩ <;> simp only [List.length_append, length_delimit] <;> omega

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : ConsecutiveOnesMatrixAugmentationFeasible i) :
    ∃ w, verify (i, w) = true ∧ (bitEncode w).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  have hshape : (i.2.1.all (fun row => decide (row.length = i.1)) && decide (0 < i.2.2)) = true :=
    by simpa [WellFormed] using hw
  by_cases hm : i.2.1.length = 0
  · refine ⟨([], []), by simp [verify, hshape, hm], ?_⟩
    change 0 < 10 * ((bitEncode i).length + 1) ^ 2
    exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  obtain ⟨B, hkeep, hcost, σ, hσ⟩ := hf
  let s := Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
    entry i p.1 p.2 = false ∧ B p.1 p.2 = true
  let d := s.toList.map fun p => (p.1.val, p.2.val)
  have hd : d.length ≤ i.2.2 := by simpa [d] using (show s.card ≤ i.2.2 from hcost)
  have he : filled i d = B := by
    funext r c
    have hmem : (r.val, c.val) ∈ d ↔ entry i r c = false ∧ B r c = true := by
      refine Iff.trans (b := (r, c) ∈ s) ?_ (by simp [s])
      simp only [d, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, ha', hb'⟩
        exact (Prod.ext (Fin.ext ha') (Fin.ext hb') : (a, b) = (r, c)) ▸ hab
      · exact fun h => ⟨(r, c), h, rfl, rfl⟩
    rw [filled, Bool.eq_iff_iff, Bool.or_eq_true, List.contains_iff_mem, hmem]
    cases h : entry i r c with
    | false => simp
    | true => simp [hkeep r c h]
  refine ⟨(List.ofFn fun j => (σ j).val, d), ?_, ?_⟩
  · simp only [verify, hshape, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ← order_eq σ]
    refine Or.inr ⟨hd, (isOrder_iff (decode_encodeNat i.1)).mpr ⟨σ, rfl⟩, ?_⟩
    rw [grid_iff hw (bitDecode_bitEncode _) (bitDecode_bitEncode d), he]
    exact hσ
  let n := (bitEncode i).length
  obtain ⟨hr, hc, hrc⟩ := dimensions (bitDecode_bitEncode i) hw hm
  have hs : d.length ≤ n := by
    simpa [d] using (show s.card ≤ i.2.1.length * i.1 by simpa using s.card_le_univ).trans hrc
  have hlen := length_bitEncode_list_le (l := d) (m := 3 * n + 1) (by
    intro a ha
    obtain ⟨⟨r, c⟩, _, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := (size_le_self r.val).trans (r.isLt.le.trans hr)
    have := (size_le_self c.val).trans (c.isLt.le.trans hc)
    dsimp only
    omega)
  have hcol := (length_order σ).trans (Nat.mul_le_mul hc (show 2 * i.1 + 1 ≤ 2 * n + 1 by omega))
  rw [length_bitEncode_prod]
  dsimp only
  rw [← order_eq σ]
  nlinarith only [hcol, hlen.trans (Nat.mul_le_mul_right _ hs)]

/-- **CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem consecutiveOnesMatrixAugmentation_mem_NP :
    consecutiveOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ConsecutiveOnesMatrixAugmentationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (fun x => ?_) polyVerify sound (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [consecutiveOnesMatrixAugmentationDec, hx]
  · exact fun i h => by simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
