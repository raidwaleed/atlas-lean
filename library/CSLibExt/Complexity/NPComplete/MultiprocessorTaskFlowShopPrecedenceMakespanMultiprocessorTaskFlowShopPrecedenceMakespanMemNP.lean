/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanDefs
public import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# Membership in NP of `FMPT|prec; p_ij = 1|C_max`

`multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP` takes as certificate a table of start
times, one row per job, together with a list of indices with unary counts, so that the verifier
can quantify over all jobs and stages by scanning explicitly encoded lists. Acyclicity of the
precedence arcs is not checked separately: a schedule that obeys the arcs strictly increases
the start time of the first operation along every arc.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MetaMathlibExt BitstringEncoding ComplexityTheory

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open Computability (decodeNat)
open DecodedInputTests (Reads Checks)

local notation "Bits" => List Bool
abbrev Input := MultiprocessorTaskFlowShopPrecedenceMakespanInstance
abbrev Indices := List ℕ × List (List ℕ)
abbrev Table := List (List ℕ)
abbrev Cert := Indices × Table

variable {A : Type} [BitstringEncoding A]

def Covers (u : Indices) (xs : List A) : Prop :=
  xs.length ∈ u.1 ∧ ∀ n ∈ u.1, n ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
    l.length = m ∧ (0 :: l).length = n

def Loop (u : Indices) (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ u.1, n < xs.length → p n

omit [BitstringEncoding A] in
private theorem loop_iff {u : Indices} {xs : List A} (h : Covers u xs) (p : ℕ → Prop) :
    Loop u xs p ↔ ∀ i : Fin xs.length, p i.val := by
  have mem (n : ℕ) (hn : n ≤ xs.length) : n ∈ u.1 := by
    induction hn using Nat.decreasingInduction with
    | self => exact h.1
    | of_succ n _ ih =>
      obtain ⟨m, hm, l, _, hl, he⟩ := h.2 _ ih (Nat.succ_ne_zero _)
      rw [List.length_cons, hl] at he
      exact Nat.succ.inj he ▸ hm
  exact ⟨fun a i => a _ (mem _ i.isLt.le) i.isLt, fun a n _ hn => a ⟨n, hn⟩⟩

def Different (l r : List ℕ) : Prop :=
  ¬ ((∀ n ∈ l, n ∈ r) ∧ ∀ n ∈ r, n ∈ l)

def Stages (u : Indices) (m : ℕ) (xs : List (List ℕ)) : Prop :=
  0 < xs.length ∧ (∀ l ∈ xs, ∀ n ∈ l, n < m) ∧
    Loop u xs fun i => Loop u xs fun j => i ≠ j →
      Different (xs.getD i []) (xs.getD j [])

/- Every job lists one processing time per stage (its length is an index equal to the number
of stages), and all of them are `1`. -/
def UnitCheck (u : Indices) (xs : List (List ℕ)) (jobs : List (List ℕ)) : Prop :=
  ∀ job ∈ jobs, (∃ n ∈ u.1, xs.length = n ∧ job.length = n) ∧ ∀ p ∈ job, p = 1

/- Both endpoints of every arc are jobs. -/
def ArcCheck (jobs : List (List ℕ)) (es : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ es, p.1 < jobs.length ∧ p.2 < jobs.length

def cell (z : Table) (i s : ℕ) : ℕ :=
  (z.getD i []).getD s 0

variable (rel : ℕ → ℕ → Prop)

/- A polynomial-time test for `rel` on any two readable natural numbers. We compare both
stage indices and start times, using `<` in the flow shop and `≠` in the open shop. -/
def TestRel : Prop :=
  ∀ {α : Type} [_enc : BitstringEncoding α] {a b : α → ℕ},
    Reads a → Reads b → Checks (fun e => rel (a e) (b e))

/- Two operations must respect the within-job relation, avoid simultaneous use of a shared
machine, and obey the precedence arcs. -/
def PairCheck (x : Input) (z : Table) (i s j t : ℕ) : Prop :=
  (i = j → rel s t → rel (cell z i s) (cell z j t)) ∧
    (¬ (i = j ∧ s = t) → (∃ k ∈ x.2.1.getD s [], k ∈ x.2.1.getD t []) →
      cell z i s ≠ cell z j t) ∧
    ((i, j) ∈ x.2.2.2.1 → cell z i s < cell z j t)

def Schedule (x : Input) (u : Indices) (z : Table) : Prop :=
  Loop u x.2.2.1 fun i => Loop u x.2.1 fun s =>
    cell z i s < x.2.2.2.2 ∧ Loop u x.2.2.1 fun j => Loop u x.2.1 fun t => PairCheck rel x z i s j t

def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.2.1 ∧ Covers w.1 x.2.2.1 ∧ Stages w.1 x.1 x.2.1 ∧
    UnitCheck w.1 x.2.1 x.2.2.1 ∧ ArcCheck x.2.2.1 x.2.2.2.1 ∧ Schedule rel x w.1 w.2

private theorem acceptTest (testRel : TestRel rel) :
    ∃ V : Input × Cert → Bool, PolyRaw V ∧ ∀ i c, V (i, c) = true ↔ Accept rel i c := by
  classical
  -- Run the given relation test on the canonical encoding of a pair of naturals.
  obtain ⟨r, hr, he⟩ := testRel (α := ℕ × ℕ) Reads.self.fst Reads.self.snd
  let R := fun p : ℕ × ℕ => r (bitEncode p)
  have hR : PolyRaw R := ⟨_, polyBit hr, fun _ => rfl⟩
  have hrel (a b : ℕ) : rel a b ↔ R (a, b) = true := (he (bitDecode_bitEncode (a, b))).symm
  refine ⟨fun z => decide (Accept rel z.1 z.2), ?_, fun _ _ => decide_eq_true_iff⟩
  have imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]
    simp [imp_iff_not_or]
  simp only [Accept, Covers, Stages, UnitCheck, ArcCheck, Schedule, Loop, Different, PairCheck,
    cell, hrel, ne_eq]
  simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, Bool.decide_and, imp,
    Bool.decide_eq_true]
  fun_prop

theorem stage_iff {u : Indices} {xs : List (List ℕ)} (h : Covers u xs) (m : ℕ) :
    Stages u m xs ↔ StagesWellFormed m xs := by
  have hd (l r : List ℕ) : Different l r ↔ l.toFinset ≠ r.toFinset := by
    simp only [Different, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      List.mem_toFinset]
  simp only [Stages, loop_iff h, List.getD_eq_getElem _ _ (Fin.isLt _), hd,
    StagesWellFormed, List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j he
    by_contra ne
    have hi : i.val < xs.length := by simpa using i.isLt
    have hj : j.val < xs.length := by simpa using j.isLt
    apply hc ⟨_, hi⟩ ⟨_, hj⟩ (fun e => ne (Fin.ext e))
    simpa [List.get_eq_getElem] using he
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j ne he
    have hi : i.val < (xs.map List.toFinset).length := by simp
    have hj : j.val < (xs.map List.toFinset).length := by simp
    have hij := hc (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) (by simpa [List.get_eq_getElem] using he)
    exact ne (by simpa [Fin.ext_iff] using hij)

theorem unit_iff {u : Indices} {xs jobs : List (List ℕ)} (h : Covers u xs) :
    UnitCheck u xs jobs ↔ UnitJobs xs.length jobs := by
  simp only [UnitCheck, UnitJobs]
  constructor
  · intro a job hj
    obtain ⟨⟨n, -, h₁, h₂⟩, h₃⟩ := a job hj
    exact ⟨h₂.trans h₁.symm, h₃⟩
  · intro a job hj
    exact ⟨⟨xs.length, h.1, rfl, (a job hj).1⟩, (a job hj).2⟩

theorem finish_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ d ↔ ∀ s, σ j s < d := by
  simp [completionTime, Finset.sup_le_iff]

private theorem chain_lt {n r : ℕ} (σ : Fin n → Fin r → ℕ)
    (h : ∀ i (s : Fin r) (hs : s.1 + 1 < r), σ i s + 1 ≤ σ i ⟨s.1 + 1, hs⟩)
    (i : Fin n) {s t : Fin r} (hst : s < t) : σ i s < σ i t := by
  have key : ∀ d (tv : ℕ) (ht : tv < r), tv = s.1 + d + 1 → σ i s < σ i ⟨tv, ht⟩ := by
    intro d
    induction d with
    | zero =>
      rintro tv ht rfl
      exact h i s ht
    | succ d ih =>
      rintro tv ht rfl
      have h₁ := ih (s.1 + d + 1) (by omega) rfl
      have h₂ := h i ⟨s.1 + d + 1, by omega⟩ ht
      exact Nat.lt_of_lt_of_le h₁ (Nat.le_of_succ_le h₂)
  obtain ⟨tv, ht⟩ := t
  have hv := Fin.lt_def.mp hst
  simp only at hv
  exact key (tv - s.1 - 1) tv ht (by omega)

theorem schedule_iff (x : Input) {u : Indices} (z : Table)
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Schedule rel x u z ↔ ∀ i : Fin x.2.2.1.length, ∀ s : Fin x.2.1.length,
      cell z i s < x.2.2.2.2 ∧ ∀ j : Fin x.2.2.1.length, ∀ t : Fin x.2.1.length,
        (i = j → rel s t → rel (cell z i s) (cell z j t)) ∧
        ((i, s) ≠ (j, t) → (∃ k, k ∈ x.2.1.get s ∧ k ∈ x.2.1.get t) →
          cell z i s ≠ cell z j t) ∧
        (Prec x.2.2.2.1 i j → cell z i s < cell z j t) := by
  simp only [Schedule, loop_iff hr, loop_iff hs, PairCheck, Prec, List.get_eq_getElem,
    List.getD_eq_getElem _ _ (Fin.isLt _), Fin.val_inj, ne_eq, Prod.mk.injEq]

private theorem sound {x : Input} {w : Cert} (h : Accept (· < ·) x w) :
    WellFormed x ∧ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible x := by
  obtain ⟨hs, hr, hm, hu, ha, hz⟩ := h
  have a := (schedule_iff (· < ·) x w.2 hs hr).mp hz
  have hw := (stage_iff hs x.1).mp hm
  let σ := fun (i : Fin x.2.2.1.length) (s : Fin x.2.1.length) => cell w.2 i s
  have hlen : 0 < x.2.1.length := List.length_pos_iff.mpr hw.1
  let s₀ : Fin x.2.1.length := ⟨0, hlen⟩
  have hstep : ∀ i j, Relation.TransGen (Prec x.2.2.2.1) i j → σ i s₀ < σ j s₀ := by
    intro i j hij
    induction hij with
    | single hp => exact ((a i s₀).2 _ s₀).2.2 hp
    | tail _ hp ih => exact ih.trans (((a _ s₀).2 _ s₀).2.2 hp)
  refine ⟨⟨hw, (unit_iff hs).mp hu, ha, fun j hj => (hstep j j hj).false⟩, σ,
    ⟨⟨fun i s hs' => ((a i s).2 i ⟨s.1 + 1, hs'⟩).1 rfl
      (Nat.lt_succ_self _), ?_⟩, ?_⟩,
    fun i => (finish_iff σ i _).mpr fun s => (a i s).1⟩
  · intro i s j t ne he
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using ((a i s).2 j t).2.1 ne he
  · exact fun i j hij t => (finish_iff σ i _).mpr fun s => ((a i s).2 j t).2.2 hij

def indicesOf (N : ℕ) : Indices :=
  (List.range (N + 1), (List.range N).map fun k => List.replicate k 0)

omit [BitstringEncoding A] in
theorem covers_indicesOf {xs : List A} {N : ℕ} (h : xs.length ≤ N) :
    Covers (indicesOf N) xs := by
  refine ⟨List.mem_range.mpr (by omega), fun n hn h0 => ?_⟩
  have hn' := List.mem_range.mp hn
  refine ⟨n - 1, List.mem_range.mpr (by omega), List.replicate (n - 1) 0,
    List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, ?_⟩
  simp only [List.length_cons, List.length_replicate]
  omega

def tableOf (x : Input) (σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ) : Table :=
  List.ofFn fun i => List.ofFn fun s => σ i s

theorem cell_tableOf (x : Input) (σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ)
    (i : Fin x.2.2.1.length) (s : Fin x.2.1.length) :
    cell (tableOf x σ) i s = σ i s := by
  simp [cell, tableOf]

private theorem complete {x : Input} (hw : WellFormed x)
    {σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ}
    (hs : IsMPTPrecedenceSchedule x.2.1 x.2.2.2.1 σ)
    (hk : ∀ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) :
    Accept (· < ·) x (indicesOf (x.2.1.length + x.2.2.1.length), tableOf x σ) := by
  have cs : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.1 :=
    covers_indicesOf (by omega)
  have cr : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.2.1 :=
    covers_indicesOf (by omega)
  obtain ⟨hm, hu, ha, -⟩ := hw
  refine ⟨cs, cr, (stage_iff cs x.1).mpr hm, (unit_iff cs).mpr hu, ha,
    (schedule_iff (· < ·) x _ cs cr).mpr fun i s => ?_⟩
  obtain ⟨⟨hchain, hconf⟩, hprec⟩ := hs
  simp only [cell_tableOf]
  refine ⟨(finish_iff σ i _).mp (hk i) s, fun j t => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl hst
    exact chain_lt σ hchain i hst
  · intro ne he
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hconf i s j t ne he
  · intro hp
    exact (finish_iff σ i _).mp (hprec i j hp t) s

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      i.2.2.2.2.size ≤ x.length := by
  obtain ⟨m, S, R, P, K⟩ := i
  obtain ⟨Mp, r₁, rfl, hM, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Sp, r₂, rfl, hS, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Rp, r₃, rfl, hR, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Pp, Kp, rfl, -, hK⟩ := decoded_pair_parts hr₃
  have h₁ := size_decodeNat_le Mp
  have h₂ := decoded_list_length_le hS
  have h₃ := decoded_list_length_le hR
  have h₄ := size_decodeNat_le Kp
  rw [natRead hM] at h₁
  rw [natRead hK] at h₄
  simp only [List.length_append, length_delimit]
  omega

open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self) in
theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ) (hk : ∀ j s, σ j s < i.2.2.2.2) :
    (bitEncode ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ) : Cert)).length ≤
      80 * (x.length + 1) ^ 3 := by
  obtain ⟨hm, hr, hn, hK⟩ := input_bounds hx
  have hcell : ∀ j s, (bitEncode (σ j s)).length ≤ x.length + 1 := by
    intro j s
    rw [BinaryNatEncoding.length_bitEncode]
    have h₁ := Nat.size_le_size (hk j s).le
    omega
  have hrow : ∀ row ∈ tableOf i σ,
      (bitEncode row).length ≤ (x.length + 1) * (7 * (x.length + 1)) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_bitEncode_list_le (m := x.length + 1) fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hcell j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have htab : (bitEncode (tableOf i σ)).length ≤
      (x.length + 1) * (15 * (x.length + 1) ^ 2) := by
    refine (length_bitEncode_list_le hrow).trans ?_
    rw [tableOf, List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have hu₁ : (bitEncode (List.range (i.2.1.length + i.2.2.1.length + 1))).length ≤
      (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (length_bitEncode_list_le (m := 2 * (x.length + 1)) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have := size_le_self k
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₂ : (bitEncode ((List.range (i.2.1.length + i.2.2.1.length)).map
      fun k => List.replicate k 0)).length ≤ (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (length_bitEncode_list_le (m := 2 * (x.length + 1)) fun l hl => ?_).trans ?_
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
      refine (length_bitEncode_list_le (m := 0) fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
      · have := List.mem_range.mp hk'
        simp only [List.length_replicate]
        omega
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  simp only [indicesOf, length_bitEncode_prod]
  have h₃ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem encodings :
    PolyCanonical Input ∧ PolyDecodable Input ∧ PolyCanonical Cert ∧ PolyDecodable Cert := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_list (polyCanonical_list cn)
  have dt := polyDecodable_list (polyDecodable_list dn)
  exact ⟨polyCanonical_prod cn (polyCanonical_prod ct (polyCanonical_prod ct
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))),
    polyDecodable_prod dn (polyDecodable_prod dt (polyDecodable_prod dt
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))),
    polyCanonical_prod (polyCanonical_prod (polyCanonical_list cn) ct) ct,
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list dn) dt) dt⟩

theorem verifier_exists_of_testRel (testRel : TestRel rel) :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept rel i c := by
  obtain ⟨V, hV, he⟩ := acceptTest rel testRel
  obtain ⟨hi, hi', hc, hc'⟩ := encodings
  have hp : PolyRaw (fun q : Bits × Bits => delimit q.1 ++ q.2) :=
    PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)) PolyRaw.snd
  have hd := PolyRaw.decodeElim (polyCanonical_prod hi hc) (polyDecodable_prod hi' hc') hV false
  refine ⟨_, hp.isPolyTime.comp hd, fun x w => ?_⟩
  rw [Function.comp_apply, bitDecode_prod_of_undelimit (undelimit_delimit x w)]
  cases bitDecode (α := Input) x <;> cases bitDecode (α := Cert) w <;> simp [he]

end Helpers

/-- **`FMPT|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP :
    multiprocessorTaskFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, he⟩ := acceptTest (· < ·) @DecodedInputTests.Checks.lt
  obtain ⟨hi, hi', hc, hc'⟩ := encodings
  refine Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw hi hi' hc hc'
    (P := fun i => WellFormed i ∧ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible i)
    ?_ hV (fun i c h => sound ((he i c).mp h)) (Polynomial.C 80 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;>
      simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, hx]
  · rintro i ⟨hw, σ, hs, hk⟩
    refine ⟨(indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ),
      (he i _).mpr (complete hw hs hk), ?_⟩
    simpa using cert_length_le (bitDecode_bitEncode i) σ fun j s => (finish_iff σ j _).mp (hk j) s

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
