/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PermutationGroupBaseDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# SAT reduces to PERMUTATION GROUP BASE

We use the dense Cook–Levin tableau, padding it to a square. Each cell has two blocks,
one per truth value, and an auxiliary block. A generator flips one of three independent
bits in each block it touches. One bit forces the base to meet a truth block in each
cell, exhausting its budget. A second propagates each variable's value cyclically through
the rows. The last checks that a chosen value satisfies a literal in each clause. Auxiliary
blocks ensure that even an empty clause has a nontrivial generator.

The construction from the dense tableau is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

open BitstringEncoding ComplexityTheory

private abbrev Bits := List Bool
private abbrev Matrix := ℕ → ℕ → Bool → Bool
private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Tag := Option Bool × Bool × Bool × Bool
private abbrev Letter (n : ℕ) := Fin (n * n * 24)

private inductive Key where
  | slot (i j : ℕ)
  | wire (i j : ℕ)
  | row (i : ℕ)
  deriving DecidableEq

private noncomputable def code : Tag ≃ Fin 24 := Fintype.equivFinOfCardEq (by
  simp [Tag, Fintype.card_prod])

private noncomputable def number (n : ℕ) : Cell n × Tag ≃ Letter n :=
  (finProdFinEquiv.prodCongr code).trans finProdFinEquiv

private def nextRow (n i : ℕ) := if i + 1 = n then 0 else i + 1

-- True covers the incoming wire; false covers the outgoing one.
private def dest (n i : ℕ) (b : Bool) := if b then i else nextRow n i

private def shift (n : ℕ) (L : Matrix) (f : Key → Bool) (i j : ℕ) : Tag → Tag
  | (none, a, b, c) => (none, a, b, c ^^ f (.row i))
  | (some v, a, b, c) => (some v, a ^^ f (.slot i j), b ^^ f (.wire (dest n i v) j),
      c ^^ (L i j v && f (.row i)))

private theorem shift_twice (n : ℕ) (L : Matrix) (f : Key → Bool) (i j : ℕ) (t : Tag) :
    shift n L f i j (shift n L f i j t) = t := by
  rcases t with ⟨_ | v, a, b, c⟩ <;> simp [shift]

private noncomputable def flipBits (n : ℕ) (L : Matrix) (f : Key → Bool) :
    Equiv.Perm (Letter n) :=
  let act (p : Cell n × Tag) := (p.1, shift n L f p.1.1 p.1.2 p.2)
  let inv : Function.Involutive act := fun p => by simp [act, shift_twice]
  ((number n).symm.trans (inv.toPerm act)).trans (number n)

private theorem flip_apply (n : ℕ) (L : Matrix) (f : Key → Bool) (p : Cell n) (t : Tag) :
    flipBits n L f (number n (p, t)) = number n (p, shift n L f p.1 p.2 t) := by
  simp [flipBits, Function.Involutive.toPerm]

private theorem xor_fixed (a b : Bool) : (a ^^ b) = a ↔ b = false := by
  cases a <;> cases b <;> decide

private theorem fixed_some (n : ℕ) (L : Matrix) (f : Key → Bool) (p : Cell n)
    (v a b c : Bool) :
    flipBits n L f (number n (p, some v, a, b, c)) = number n (p, some v, a, b, c) ↔
      f (.slot p.1 p.2) = false ∧ f (.wire (dest n p.1 v) p.2) = false ∧
        (L p.1 p.2 v = true → f (.row p.1) = false) := by
  cases h : L p.1 p.2 v <;> simp [flip_apply, shift, h, xor_fixed]

private theorem fixed_none (n : ℕ) (L : Matrix) (f : Key → Bool) (p : Cell n) (a b c : Bool) :
    flipBits n L f (number n (p, none, a, b, c)) = number n (p, none, a, b, c) ↔
      f (.row p.1) = false := by
  simp [flip_apply, shift, xor_fixed]

private def single (k : Key) (l : Key) := decide (l = k)

private def keys (n : ℕ) : List Key :=
  (List.range n).flatMap fun i => .row i ::
    (List.range n).flatMap fun j => [.slot i j, .wire i j]

private def images {m : ℕ} (σ : Equiv.Perm (Fin m)) := List.ofFn fun x => (σ x).val

private noncomputable def target (n : ℕ) (L : Matrix) : PermutationGroupBaseInstance :=
  (n * n * 24, (keys n).map fun k => images (flipBits n L (single k)), n * n)

private theorem range_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem target_wf {n : ℕ} (hn : 0 < n) (L : Matrix) : WellFormed (target n L) := by
  refine ⟨?_, Nat.mul_pos hn hn, by dsimp [target]; omega⟩
  intro g hg
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  have h := (flipBits n L (single k)).map_finRange_perm.map Fin.val
  rw [range_val, List.map_map] at h
  rw [images, List.ofFn_eq_map]
  exact h

private theorem images_get {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (images σ).getD x 0 = (σ x).val := by
  simp [images, List.getD_eq_getElem?_getD]

private theorem in_group {n : ℕ} {L : Matrix} {k : Key} (h : k ∈ keys n) :
    flipBits n L (single k) ∈ group (target n L) := by
  apply Subgroup.subset_closure
  exact ⟨_, List.mem_map_of_mem h, fun x => (images_get _ x).symm⟩

-- The closure contains only simultaneous flips: multiplication takes parity, and each
-- simultaneous flip is its own inverse.
private theorem group_form {n : ℕ} {L : Matrix} {σ : Equiv.Perm (Letter n)}
    (h : σ ∈ group (target n L)) : ∃ f, σ = flipBits n L f := by
  induction h using Subgroup.closure_induction with
  | mem σ h =>
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨single k, Equiv.ext fun x => Fin.ext ((he x).trans (images_get _ x))⟩
  | one =>
    refine ⟨fun _ => false, Equiv.ext fun x => ?_⟩
    change x = flipBits n L (fun _ => false) x
    obtain ⟨⟨p, _ | v, a, b, c⟩, rfl⟩ := (number n).surjective x <;>
      simp [flip_apply, shift]
  | mul σ τ _ _ hσ hτ =>
    obtain ⟨f, rfl⟩ := hσ
    obtain ⟨g, rfl⟩ := hτ
    refine ⟨fun k => g k ^^ f k, Equiv.ext fun x => ?_⟩
    change flipBits n L f (flipBits n L g x) = flipBits n L (fun k => g k ^^ f k) x
    obtain ⟨⟨p, _ | v, a, b, c⟩, rfl⟩ := (number n).surjective x
    · simp [flip_apply, shift]
    · cases h : L p.1 p.2 v <;> simp [flip_apply, shift, h]
  | inv σ _ hσ =>
    obtain ⟨f, rfl⟩ := hσ
    refine ⟨f, inv_eq_of_mul_eq_one_left ?_⟩
    ext x
    obtain ⟨⟨p, t⟩, rfl⟩ := (number n).surjective x
    simp [flip_apply, shift_twice]

private def Satisfies (n : ℕ) (L : Matrix) :=
  ∃ a : ℕ → Bool, ∀ i : Fin n, ∃ j : Fin n, L i j (a j) = true

private def succRow {n : ℕ} (i : Fin n) : Fin n := ⟨nextRow n i, by
  unfold nextRow
  split <;> omega⟩

private theorem succ_inj {n : ℕ} : Function.Injective (succRow (n := n)) := by
  intro i j h
  simp only [succRow, nextRow, Fin.mk.injEq] at h
  apply Fin.ext
  split_ifs at h <;> omega

private theorem dest_surj {n : ℕ} (i : Fin n) (v : Bool) : ∃ k : Fin n, dest n k v = i.val := by
  cases v
  · obtain ⟨k, hk⟩ := Finite.surjective_of_injective succ_inj i
    exact ⟨k, congrArg Fin.val hk⟩
  · exact ⟨i, rfl⟩

-- Covering all wires is a surjection of a finite cycle onto itself. A change of value
-- would either leave a wire uncovered or cover it twice.
private theorem consistent {n : ℕ} (a : Fin n → Bool)
    (h : ∀ i : Fin n, ∃ k : Fin n, dest n k (a k) = i.val) (i j : Fin n) : a i = a j := by
  let d (k : Fin n) := if a k then k else succRow k
  have hd (k : Fin n) : (d k).val = dest n k (a k) := by
    cases e : a k <;> simp [d, dest, e, succRow]
  have hs : Function.Surjective d := fun k => by
    obtain ⟨l, hl⟩ := h k
    exact ⟨l, Fin.ext ((hd _).trans hl)⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  have step (k : Fin n) : a (succRow k) = a k := by
    cases h₁ : a k <;> cases h₂ : a (succRow k) <;> try rfl
    · have he := hi (show d k = d (succRow k) by simp [d, h₁, h₂])
      exact (h₂.symm.trans ((congrArg a he.symm).trans h₁))
    · obtain ⟨l, hl⟩ := hs (succRow k)
      unfold d at hl
      split at hl
      · rename_i hl'
        subst l
        exact h₂.symm.trans hl'
      · have := succ_inj hl; subst l; contradiction
  have start (m : ℕ) (hm : m < n) : a ⟨m, hm⟩ = a ⟨0, by omega⟩ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e : (⟨m + 1, hm⟩ : Fin n) = succRow ⟨m, by omega⟩ := by
        simp [succRow, nextRow, hm.ne]
      rw [e, step, ih]
  exact (start _ i.isLt).trans (start _ j.isLt).symm

private theorem of_assignment {n : ℕ} {L : Matrix} (h : Satisfies n L) :
    PermutationGroupBaseFeasible (target n L) := by
  obtain ⟨a, ha⟩ := h
  let pick (p : Cell n) := number n (p, some (a p.2), false, false, false)
  refine ⟨Finset.univ.image pick, Finset.card_image_le.trans ?_, eq_bot_iff.mpr ?_⟩
  · simp [target, Cell, Fintype.card_prod]
  intro σ hσ
  obtain ⟨f, rfl⟩ := group_form hσ.1
  have hx (p : Cell n) := (fixed_some n L f p (a p.2) false false false).mp
    ((mem_fixingSubgroup_iff _).mp hσ.2 (pick p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  have row (i : Fin n) : f (.row i) = false := by
    obtain ⟨j, hj⟩ := ha i
    exact (hx (i, j)).2.2 hj
  have wire (i j : Fin n) : f (.wire i j) = false := by
    obtain ⟨k, hk⟩ := dest_surj i (a j)
    rw [← hk]
    exact (hx (k, j)).2.1
  apply Subgroup.mem_bot.mpr
  apply Equiv.ext
  intro x
  obtain ⟨⟨p, _ | v, b, c, d⟩, rfl⟩ := (number n).surjective x
  · exact (fixed_none ..).mpr (row p.1)
  · refine (fixed_some ..).mpr ⟨(hx p).1, ?_, fun _ => row p.1⟩
    cases v
    · exact wire (succRow p.1) p.2
    · exact wire p.1 p.2

private theorem to_assignment {n : ℕ} {L : Matrix} (hn : 0 < n)
    (h : PermutationGroupBaseFeasible (target n L)) : Satisfies n L := by
  obtain ⟨B, hcard, hbase⟩ := h
  change Finset (Letter n) at B
  change B.card ≤ n * n at hcard
  have moves (k : Key) (hk : k ∈ keys n) (y : Letter n)
      (hy : flipBits n L (single k) y ≠ y) : ∃ x ∈ B, flipBits n L (single k) x ≠ x := by
    by_contra! hfix
    have hmem : flipBits n L (single k) ∈ (⊥ : Subgroup (Equiv.Perm (Fin (target n L).1))) :=
      hbase.le ⟨in_group hk, (mem_fixingSubgroup_iff _).mpr hfix⟩
    exact hy (congrArg (fun σ : Equiv.Perm (Letter n) => σ y) (Subgroup.mem_bot.mp hmem))
  -- Every cell contributes a truth block. By the cardinality bound these points exhaust B.
  have slot (p : Cell n) : ∃ t : Tag, (number n (p, t)) ∈ B ∧ t.1 ≠ none := by
    obtain ⟨x, hx, hm⟩ := moves (.slot p.1 p.2) (by simp [keys])
      (number n (p, some true, false, false, false)) (by simp [fixed_some, single])
    obtain ⟨⟨q, o, a, b, c⟩, rfl⟩ := (number n).surjective x
    cases o with
    | none => simp [fixed_none, single] at hm
    | some v =>
      have he : q = p := by
        have he' : q.1.val = p.1.val ∧ q.2.val = p.2.val := by
          simpa [fixed_some, single] using hm
        exact Prod.ext (Fin.ext he'.1) (Fin.ext he'.2)
      subst q
      exact ⟨_, hx, by simp⟩
  choose t ht ht' using slot
  let pick (p : Cell n) := number n (p, t p)
  have full : Finset.univ.image pick = B := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun p _ => ht p)
    have inj : Function.Injective pick := fun p q e => congrArg Prod.fst ((number n).injective e)
    rw [Finset.card_image_of_injective _ inj]
    simpa [Cell, Fintype.card_prod] using hcard
  let value (p : Cell n) := (t p).1.getD false
  have tag (p) : (t p).1 = some (value p) := by
    have := ht' p
    unfold value
    cases e : (t p).1 <;> simp_all only [ne_eq, not_true_eq_false, Option.getD_some]
  have hit (k : Key) (hk : k ∈ keys n) (y : Letter n) (hy : flipBits n L (single k) y ≠ y) :
      ∃ p : Cell n, k = .slot p.1 p.2 ∨ k = .wire (dest n p.1 (value p)) p.2 ∨
        (L p.1 p.2 (value p) = true ∧ k = .row p.1) := by
    obtain ⟨x, hx, hm⟩ := moves k hk y hy
    rw [← full] at hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨p, ?_⟩
    have he : pick p = number n (p, some (value p), (t p).2) := by rw [← tag]
    rw [he, ne_eq, fixed_some n L _ p _ (t p).2.1 (t p).2.2.1 (t p).2.2.2] at hm
    by_contra hc
    apply hm
    simp only [single, decide_eq_false_iff_not]
    exact ⟨fun e => hc (.inl e.symm), fun e => hc (.inr (.inl e.symm)),
      fun h e => hc (.inr (.inr ⟨h, e.symm⟩))⟩
  have wires (i j : Fin n) : ∃ k : Fin n, dest n k (value (k, j)) = i.val := by
    obtain ⟨⟨k, l⟩, hm⟩ := hit (.wire i j) (by simp [keys])
      (number n ((i, j), some true, false, false, false)) (by simp [fixed_some, single, dest])
    simp only [Key.wire.injEq, reduceCtorEq, false_or, and_false, or_false] at hm
    obtain ⟨he, rfl⟩ := And.imp_right (fun h => Fin.ext h) hm
    exact ⟨k, he.symm⟩
  let z : Fin n := ⟨0, hn⟩
  refine ⟨fun j => if hj : j < n then value (z, ⟨j, hj⟩) else false, fun i => ?_⟩
  obtain ⟨⟨k, j⟩, hm⟩ := hit (.row i) (by simp [keys])
    (number n ((i, z), none, false, false, false)) (by simp [fixed_none, single])
  simp only [Key.row.injEq, reduceCtorEq, false_or] at hm
  have hki : i = k := Fin.ext hm.2
  subst k
  refine ⟨j, ?_⟩
  simp only [dite_eq_left j.isLt]
  rw [consistent (fun l => value (l, j)) (fun l => wires l j) z i]
  exact hm.1

/-! ### Reading the dense tableau -/

open Computability Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def frames {α : Type} (f : α → Bits) (xs : List α) :=
  ((xs.map f).map delimit).flatten

private def table := frames (frames (Option.toList (α := Bool)))

-- Replace each dense pair by the corresponding part of a doubly framed stream. A
-- slot is an empty payload for absence, and a one-bit payload for a literal.
private def pairStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, [true, false])
  | some true, b => (none, [true, true, true, !b, true, false])

private def reframe := scan pairStep (fun _ => []) none

private theorem reframe_clause (c : Clause) (r : Bits) :
    reframe (encodeClause c ++ r) = delimit (frames Option.toList c) ++ reframe r := by
  induction c with
  | nil => rfl
  | cons o c ih =>
    cases o with
    | none => exact congrArg (fun z => true :: false :: z) ih
    | some b =>
      cases b
      · exact congrArg (fun z => true :: true :: true :: false :: true :: false :: z) ih
      · exact congrArg (fun z => true :: true :: true :: true :: true :: false :: z) ih

private theorem reframe_encode (φ : CNF) : reframe (encodeCNF φ) = table φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change reframe (encodeClause c ++ encodeCNF φ) = _
    rw [reframe_clause, ih]
    rfl

private def dim (x : Bits) := x.length + 1

private def literal (x : Bits) (i j : ℕ) (v : Bool) : Bool :=
  let s := frameAt (encodeNat j) (frameAt (encodeNat i) x)
  !(frameLt (encodeNat i) x) || (!s.isEmpty && (s.headD false == v))

private theorem literal_in (φ : CNF) (i j : ℕ) (hi : i < φ.length) (v : Bool) :
    literal (table φ) i j v = true ↔ φ[i][j]? = some (some v) := by
  have get : ((φ.map (frames Option.toList)).getD i []) = frames Option.toList φ[i] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  simp only [literal, table, frameLt, frameAt, frames, undelimitBlocks_flatten_delimit,
    decode_encodeNat, List.length_map, hi, decide_true, Bool.not_true, Bool.false_or]
  simp only [get, frames, undelimitBlocks_flatten_delimit, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rcases φ[i][j]? with _ | (_ | b) <;> simp

private theorem literal_pad (φ : CNF) (i j : ℕ) (hi : ¬ i < φ.length) (v : Bool) :
    literal (table φ) i j v = true := by
  simp only [literal, table, frameLt, frames, undelimitBlocks_flatten_delimit, decode_encodeNat,
    List.length_map, hi, decide_false, Bool.not_false, Bool.true_or]

private theorem frames_bounds {α : Type} (f : α → Bits) (l : List α) :
    l.length ≤ (frames f l).length ∧ ∀ a ∈ l, (f a).length ≤ (frames f l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (a :: l).length ≤ (delimit (f a) ++ frames f l).length ∧
      ∀ b ∈ a :: l, (f b).length ≤ (delimit (f a) ++ frames f l).length
    simp only [List.length_cons, List.length_append, length_delimit, List.mem_cons]
    constructor
    · omega
    · rintro b (rfl | hb)
      · omega
      · have := ih.2 b hb
        omega

private theorem table_sat (φ : CNF) :
    Satisfies (dim (table φ)) (literal (table φ)) ↔ ∃ a, cnfSat φ a := by
  have hs := frames_bounds (frames Option.toList) φ
  have hl : φ.length < dim (table φ) := Nat.lt_succ_of_le hs.1
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn fun j : Fin (dim (table φ)) => a j, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj⟩ := ha ⟨i, hi.trans hl⟩
    exact ⟨j, a j, (literal_in φ i j hi _).mp hj, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i => ?_⟩
    by_cases hi : i.val < φ.length
    · have hc := List.getElem_mem hi
      obtain ⟨j, v, hj, hv⟩ := ha _ hc
      have hdim : j < dim (table φ) := (List.getElem?_eq_some_iff.mp hj).choose.trans_le
        (((frames_bounds Option.toList φ[i.val]).1.trans (hs.2 _ hc)).trans (Nat.le_succ _))
      refine ⟨⟨j, hdim⟩, (literal_in φ _ _ hi _).mpr ?_⟩
      simpa [List.getD_eq_getElem?_getD, hv] using hj
    · exact ⟨⟨0, Nat.succ_pos _⟩, literal_pad φ _ _ hi _⟩

open Cslib.Complexity.Karp.UnaryGraph (Unary polyRange)

-- Two unary counters can be compared, and a test can select one of them.
private theorem unary_eq {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => decide (a x = b x) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatEq ha.binary hb.binary

private theorem unary_branch {p : Bits → Bool} (hp : IsPolyTime p) (f : Bool → Bits → ℕ)
    (hf : ∀ b, Unary (f b)) : Unary fun x => f (p x) x := by
  unfold Unary
  convert polyIte hp (hf true) (hf false) using 2 with x
  change List.replicate (f (p x) x) true = _
  cases p x <;> rfl

private theorem polyBool (b : Bool) : IsPolyTime (fun _ : Bits => b) := polyHead (polyConst [b])

open IsPolyTime (combine)

private theorem polyLiteral {x : Bits → Bits} {i j : Bits → ℕ} (hx : IsPolyTime x)
    (hi : Unary i) (hj : Unary j) (v : Bool) : IsPolyTime fun y => literal (x y) (i y) (j y) v := by
  have hs := polyFrameAt hj.binary (polyFrameAt hi.binary hx)
  exact combine Bool.or (polyNotB (polyFrameLt hi.binary hx))
    (combine Bool.and (polyNotB (hs.comp polyIsEmpty))
      (combine (· == ·) (polyHead hs) (polyBool v)))

private inductive PolyKey : (Bits → Key) → Prop
  | slot {i j : Bits → ℕ} (hi : Unary i) (hj : Unary j) : PolyKey fun x => .slot (i x) (j x)
  | wire {i j : Bits → ℕ} (hi : Unary i) (hj : Unary j) : PolyKey fun x => .wire (i x) (j x)
  | row {i : Bits → ℕ} (hi : Unary i) : PolyKey fun x => .row (i x)

private theorem PolyKey.lift {k : Bits → Key} (hk : PolyKey k) :
    PolyKey fun y => k (afterFrame y) := by
  cases hk with
  | slot hi hj => exact .slot hi.lift hj.lift
  | wire hi hj => exact .wire hi.lift hj.lift
  | row hi => exact .row hi.lift

private theorem PolyKey.test {k l : Bits → Key} (hk : PolyKey k) (hl : PolyKey l) :
    IsPolyTime fun y => single (k y) (l y) := by
  cases hk <;> cases hl <;> simp only [single, Key.slot.injEq, Key.wire.injEq, Key.row.injEq,
    reduceCtorEq, decide_false] <;>
    first | exact polyBool false | exact unary_eq (by assumption) (by assumption)
          | exact combine Bool.and (unary_eq (by assumption) (by assumption))
              (unary_eq (by assumption) (by assumption))

private theorem polyDest {n i : Bits → ℕ} (hn : Unary n) (hi : Unary i) (v : Bool) :
    Unary fun x => dest (n x) (i x) v := by
  cases v
  · have hs := hi.add (.const 1)
    convert unary_branch (unary_eq hs hn) (fun b x => if b then 0 else i x + 1)
      (by rintro (_ | _) <;> [exact hs; exact .const 0]) using 2 with x
    simp [dest, nextRow]
  · exact hi

/-! ### Writing the permutation tables -/

private theorem lookup {a b c : Bits → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (g : Bool → Bool → Bool → ℕ) : Unary fun y => g (a y) (b y) (c y) :=
  unary_branch ha (fun u y => g u (b y) (c y)) fun u =>
    unary_branch hb (fun v y => g u v (c y)) fun v =>
      unary_branch hc (fun w _ => g u v w) fun _ => .const _

private theorem polyShift {x : Bits → Bits} {n i j : Bits → ℕ} {k : Bits → Key}
    (hx : IsPolyTime x) (hn : Unary n) (hi : Unary i) (hj : Unary j) (hk : PolyKey k) (t : Tag) :
    Unary fun y => (code (shift (n y) (literal (x y)) (single (k y)) (i y) (j y) t)).val := by
  have hr := hk.test (.row hi)
  rcases t with ⟨_ | v, a, b, c⟩
  · exact lookup (polyBool a) (polyBool b) (combine (· ^^ ·) (polyBool c) hr)
      fun u v w => (code (none, u, v, w)).val
  · exact lookup (combine (· ^^ ·) (polyBool a) (hk.test (.slot hi hj)))
      (combine (· ^^ ·) (polyBool b) (hk.test (.wire (polyDest hn hi v) hj)))
      (combine (· ^^ ·) (polyBool c) (combine Bool.and (polyLiteral hx hi hj v) hr))
      fun u z w => (code (some v, u, z, w)).val

private theorem blocks_ofFn {m n : ℕ} {α : Type} (f : Fin (m * n) → α) :
    List.ofFn f = (List.finRange m).flatMap fun i =>
      (List.finRange n).map fun j => f (finProdFinEquiv (i, j)) := by
  rw [List.ofFn_mul, List.flatMap_def]
  simp only [List.ofFn_eq_map, Nat.mul_comm, Nat.add_comm]
  rfl

private noncomputable def entry (n : ℕ) (L : Matrix) (k : Key) (i j : ℕ) (t : Tag) : Bits :=
  delimit (encodeNat ((code (shift n L (single k) i j t)).val + 24 * (j + n * i)))

private theorem images_bits (n : ℕ) (L : Matrix) (k : Key) :
    bitEncode (images (flipBits n L (single k))) =
      (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
        (List.finRange 24).flatMap fun u => entry n L k i j (code.symm u) := by
  have h (i j : Fin n) (u : Fin 24) :
      delimit (bitEncode (flipBits n L (single k)
        (finProdFinEquiv (finProdFinEquiv (i, j), u))).val) = entry n L k i j (code.symm u) := by
    have he : finProdFinEquiv (finProdFinEquiv (i, j), u) =
        number n ((i, j), code.symm u) := by simp [number]
    rw [he, flip_apply]
    rfl
  rw [images, blocks_ofFn, ← List.ofFn_id (n * n), blocks_ofFn, ← range_val n,
    bitEncode_eq_flatMap]
  simp only [List.flatMap_assoc, List.flatMap_map, id_eq, h]

private theorem polyFixed {α : Type} (l : List α) (g : Bits → α → Bits)
    (hg : ∀ u, IsPolyTime fun y => g y u) : IsPolyTime fun y => l.flatMap (g y) := by
  induction l with
  | nil => exact polyConst []
  | cons a l ih => exact polyAppend (hg a) ih

private noncomputable def rowBits (n : ℕ) (L : Matrix) (k : Key) :=
  delimit (bitEncode (images (flipBits n L (single k))))

private theorem polyRow {x : Bits → Bits} {n : Bits → ℕ} {k : Bits → Key}
    (hx : IsPolyTime x) (hn : Unary n) (hk : PolyKey k) :
    IsPolyTime fun y => rowBits (n y) (literal (x y)) (k y) := by
  unfold rowBits
  simp_rw [images_bits]
  apply IsPolyTime.comp _ polyDelimit
  apply polyRange hn
  apply polyRange hn.lift
  apply polyFixed
  intro u
  have hj := Unary.length polyFirstFrame
  have hi := hj.lift
  have hs := polyShift ((polyAfterFrame.comp polyAfterFrame).comp hx) hn.lift.lift hi hj
    hk.lift.lift (code.symm u)
  exact (hs.add ((Unary.const 24).mul (hj.add (hn.lift.lift.mul hi)))).binary.comp polyDelimit

private noncomputable def output (x : Bits) := bitEncode (target (dim x) (literal x))

private theorem polyOutput : IsPolyTime output := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hn : Unary dim := (Unary.length hid).add (.const 1)
  have hs := hn.mul hn
  have hg : IsPolyTime fun x => (keys (dim x)).flatMap (rowBits (dim x) (literal x)) := by
    simp only [keys, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply polyRange hn
    have hi := Unary.length polyFirstFrame
    apply polyAppend (polyRow polyAfterFrame hn.lift (.row hi))
    apply polyRange hn.lift
    have hx := polyAfterFrame.comp polyAfterFrame
    exact polyAppend (polyRow hx hn.lift.lift (.slot hi.lift hi))
      (polyRow hx hn.lift.lift (.wire hi.lift hi))
  have he (x : Bits) : output x = delimit (encodeNat (dim x * dim x * 24)) ++
      (delimit ((keys (dim x)).flatMap (rowBits (dim x) (literal x))) ++
        encodeNat (dim x * dim x)) := by
    unfold output target
    change delimit (encodeNat _) ++ (delimit (bitEncode (List.map _ _)) ++ encodeNat _) = _
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    rfl
  change IsPolyTime fun x => output x
  simp_rw [he]
  exact polyPack (hs.mul (.const 24)).binary (polyPack hg hs.binary)

private theorem output_correct (φ : CNF) :
    SAT (encodeCNF φ) ↔ permutationGroupBaseDec (output (reframe (encodeCNF φ))) = true := by
  have hn : 0 < dim (table φ) := Nat.succ_pos _
  rw [SAT, decodeCNF_encodeCNF, reframe_encode, ← table_sat]
  simp only [output, permutationGroupBaseDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (target_wf hn _)]
  exact ⟨of_assignment, to_assignment hn⟩

open Cslib.Complexity.CookLevin.Hardness Cslib.Complexity.CookLevin.Package

/-- **SAT reduces to PERMUTATION GROUP BASE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: K. D. Blaha, *Algorithms for Permutation Groups and Cayley
Networks* (1989), ch. II, pp. 13–14, the decision problem SB and Theorem 2.1 (a reduction from exact
cover by 3-sets); Crescenzi and Kann, compendium, problem MINIMUM PERMUTATION GROUP BASE, for the
problem definition. -/
public theorem satDec_polyManyOneRed_permutationGroupBase :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec permutationGroupBaseDec := by
  -- Instantiate Cook–Levin with the SAT verifier. Even on a malformed SAT input the
  -- reduction gives a complete dense encoding, so no partial last clause needs reading.
  obtain ⟨p, R, ⟨V₀⟩, hR⟩ := Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  let V : Turing.TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable ToCanonical.computable V₀
  have hp : IsPolyTime reframe := polyScan _ _ _
  refine ⟨output ∘ reframe ∘ red V p, ((isPolyTime_red V p).comp hp).comp polyOutput, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  refine (v_correct V (R := fun a y => R (a, y) = true)
    (L' := fun a => Cslib.CookLevin.satDec a = true) (fun _ => Iff.rfl) hR x).trans ?_
  simp only [Function.comp_apply, red, fR, phiOf]
  exact output_correct _

end MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase
