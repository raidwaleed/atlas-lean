/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count

/-!
# A certificate for the two-machine unit-time MPM open shop with chains

The certificate is a table with the start time and the machine of every operation. The check reads
absent entries as zeros, tests the schedule and counts the late jobs. Precedence itself witnesses
acyclicity: along an arc the start at the first stage strictly increases. For completeness, rank
the occupied time slots to remove idle time without delaying any operation: a yes-instance with `n`
jobs and `r` stages has an accepted table whose start times are all below `n * r`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Cert := List (List (ℕ × ℕ))

/-! ### The check on decoded data -/

-- The start time and the machine of job `j` at stage `s`; absent entries are read as `(0, 0)`.
private def op (c : Cert) (j s : ℕ) : ℕ × ℕ := (c.getD j []).getD s (0, 0)

-- The conditions of `WellFormed`, except that the arcs have no cycle.
private def Local (i : Shop) : Prop :=
  (i.1 ≠ [] ∧ (∀ M ∈ i.1, ∀ k ∈ M, k < 2) ∧ (i.1.map List.toFinset).Nodup) ∧
  (∀ M ∈ i.1, M ≠ []) ∧ i.2.2.1.Nodup ∧
  (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
  (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
  ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b

private instance (i : Shop) : Decidable (Local i) := by
  unfold Local
  infer_instance

-- If the operations of job `j` at stage `s` and of job `k` at stage `t` start together and share
-- the job or the machine, then they are the same operation.
private def Apart (c : Cert) (j s k t : ℕ) : Prop :=
  (op c j s).1 = (op c k t).1 ∧ (j = k ∨ (op c j s).2 = (op c k t).2) → j = k ∧ s = t
deriving Decidable

-- Besides `Local`: every operation runs on a machine of its stage and collides with no other one,
-- every start of the source of an arc is before every start of its target, and at most `K` jobs
-- have some start at or after their due date.
private abbrev Valid (i : Shop) (c : Cert) : Prop :=
  Local i ∧
  (∀ j < i.2.1.length, ∀ s < i.1.length, (op c j s).2 ∈ i.1.getD s [] ∧
    ∀ k < i.2.1.length, ∀ t < i.1.length, Apart c j s k t) ∧
  (∀ a ∈ i.2.2.1, ∀ s < i.1.length, ∀ t < i.1.length, (op c a.1 s).1 < (op c a.2 t).1) ∧
  ((List.range i.2.1.length).filter fun j =>
    ∃ s < i.1.length, i.2.1.getD j 0 ≤ (op c j s).1).length ≤ i.2.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise

private theorem polyRaw_valid : PolyRaw fun z : Shop × Cert => decide (Valid z.1 z.2) := by
  classical
  -- Different machine sets: some entry of one of the two lists is not in the other one.
  have hd (l : List (List ℕ)) : (l.map List.toFinset).Nodup ↔ l.Pairwise fun M N =>
      (!(M.all (decide <| · ∈ N) && N.all (decide <| · ∈ M))) = true := by
    simp [List.Nodup, List.pairwise_map, Finset.Subset.antisymm_iff, Finset.subset_iff,
      -not_and, not_and_or]
  have ball (n : ℕ) (p : ℕ → Prop) : (∀ j < n, p j) ↔ ∀ j ∈ List.range n, p j := by simp
  have bex (n : ℕ) (p : ℕ → Prop) : (∃ j < n, p j) ↔ ∃ j ∈ List.range n, p j := by simp
  simp only [Valid, Local, Apart, op, hd, ball, bex, ← List.dedup_eq_self (α := ℕ × ℕ), ne_eq,
    Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem]
  simp only [imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]

-- With unit operations started at the times `σ j s`, there are as many late jobs as jobs with some
-- start at or after the due date.
private theorem late_card (i : Shop) (σ : ℕ → ℕ → ℕ) :
    (Finset.univ.filter fun j : Fin i.2.1.length => i.2.1.get j <
      completionTime (fun _ _ => 1) (fun j (s : Fin i.1.length) => σ j s) j).card =
    ((List.range i.2.1.length).filter fun j =>
      ∃ s < i.1.length, i.2.1.getD j 0 ≤ σ j s).length := by
  have h (j : Fin i.2.1.length) : i.2.1.get j < completionTime (fun _ _ => 1)
      (fun j (s : Fin i.1.length) => σ j s) j ↔
        ∃ s < i.1.length, i.2.1.getD j 0 ≤ σ j s := by
    simp [completionTime, Finset.lt_sup_iff, Fin.exists_iff]
  simp only [h]
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j =>
    if ∃ s < i.1.length, i.2.1.getD j 0 ≤ σ j s then 1 else 0), ← Finset.card_filter]
  rfl

private theorem sound {i : Shop} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨⟨hs, hp, hn, hb, hf, hg⟩, ho, hc, hk⟩ := h
  have mem (j : Fin i.2.1.length) (s : Fin i.1.length) : (op c j s).2 ∈ i.1.get s := by
    simpa using (ho j j.isLt s s.isLt).1
  refine ⟨⟨hs, hp, hn, hb, hf, hg, fun j hj => ?_⟩, fun j s => (op c j s).1,
    fun j s => ⟨(op c j s).2, hs.2.1 _ (i.1.get_mem s) _ (mem j s)⟩,
    ⟨⟨mem, fun j s t hst => ?_, fun j s k t hne ha => ?_⟩, fun j k p t => ?_⟩,
    (late_card i fun j s => (op c j s).1).trans_le hk⟩
  · have h0 := List.length_pos_iff.mpr hs.1
    have h := hj.lift (p := (· < ·)) (fun j => (op c j 0).1) fun _ _ p => hc _ p 0 h0 0 h0
    rw [Relation.transGen_eq_self] at h
    exact lt_irrefl _ h
  · exact (unit_disjoint _ _).mpr fun e => hst (Fin.ext
      ((ho j j.isLt s s.isLt).2 j j.isLt t t.isLt ⟨e, .inl rfl⟩).2)
  · refine (unit_disjoint _ _).mpr fun e => hne ?_
    have h := (ho j j.isLt s s.isLt).2 k k.isLt t t.isLt ⟨e, .inr (congrArg Fin.val ha)⟩
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · exact Finset.sup_le fun s _ => hc _ p s s.isLt t t.isLt

/-! ### Constructing a certificate -/

private def table {n r : ℕ} (σ : Fin n → Fin r → ℕ) (a : Fin n → Fin r → Fin 2) : Cert :=
  List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val)

private theorem op_table {n r : ℕ} (σ : Fin n → Fin r → ℕ) (a : Fin n → Fin r → Fin 2) (j : Fin n)
    (s : Fin r) : op (table σ a) j s = (σ j s, (a j s).val) := by
  simp [op, table]

-- If `n` and `r` are at most `b` and every start time is below `n * r`, then the encoding of the
-- table that `table` builds has at most the stated number of bits.
private theorem table_length {n r b : ℕ} (hn : n ≤ b) (hr : r ≤ b) (σ : Fin n → Fin r → ℕ)
    (a : Fin n → Fin r → Fin 2) (hσ : ∀ j s, σ j s < n * r) :
    (bitEncode (table σ a)).length ≤ b * (2 * (b * (2 * (2 * (b * b) + 2) + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ _ fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hn))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  refine (PolyRaw.length_encode_list_le _ _ fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hr))
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
  have := size_le_self (σ j s)
  have := size_le_self (a j s).val
  have := (hσ j s).trans_le (Nat.mul_le_mul hn hr)
  have := (a j s).isLt
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

-- A feasible schedule of a well-formed instance yields an accepted table with start times below the
-- number of operations: each start time becomes the number of occupied slots before it, counted
-- as in the NP-membership proof for the weighted sum of completion times on this open shop.
private theorem complete {i : Shop} (hw : WellFormed i)
    (hf : MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ (σ : Fin i.2.1.length → Fin i.1.length → ℕ) (a : Fin i.2.1.length → Fin i.1.length → Fin 2),
      (∀ j s, σ j s < i.2.1.length * i.1.length) ∧ Valid i (table σ a) := by
  classical
  obtain ⟨σ, a, ⟨⟨hm, hjob, hmach⟩, hp⟩, hk⟩ := hf
  obtain ⟨hs, hne, hn, hb, hf, hg, -⟩ := hw
  let slot (t : ℕ) : Prop := ∃ p : Fin i.2.1.length × Fin i.1.length, σ p.1 p.2 = t
  have hslot (j s) : slot (σ j s) := ⟨(j, s), rfl⟩
  have hfin : (Set.ofPred slot).Finite := Set.finite_range fun p : _ × _ => σ p.1 p.2
  let τ (j : Fin i.2.1.length) (s : Fin i.1.length) := Nat.count slot (σ j s)
  have inj {j s k t} (h : τ j s = τ k t) : σ j s = σ k t :=
    Nat.count_injective (hslot j s) (hslot k t) h
  refine ⟨τ, a, fun j s => ?_, ⟨hs, hne, hn, hb, hf, hg⟩, fun j hj s hs => ?_,
    fun e he s hs t ht => ?_, ?_⟩
  · refine (Nat.count_lt_card hfin (hslot j s)).trans_le ?_
    rw [show hfin.toFinset = Finset.univ.image fun p : _ × _ => σ p.1 p.2 by ext; simp [slot]]
    exact Finset.card_image_le.trans_eq (by simp)
  · lift j to Fin _ using hj
    lift s to Fin _ using hs
    refine ⟨by simpa [op_table] using hm j s, fun k hk t ht h => ?_⟩
    lift k to Fin _ using hk
    lift t to Fin _ using ht
    simp only [op_table] at h
    by_contra hne
    obtain ⟨e, h | h⟩ := h
    · obtain rfl := Fin.ext h
      exact (unit_disjoint _ _).mp (hjob j s t fun h => hne ⟨rfl, congrArg _ h⟩) (inj e)
    · refine (unit_disjoint _ _).mp (hmach j s k t (fun h => hne ?_) (Fin.ext h)) (inj e)
      exact ⟨congrArg (·.1.val) h, congrArg (·.2.val) h⟩
  · have h := Nat.count_strict_mono (hslot ⟨e.1, (hb e he).1⟩ ⟨s, hs⟩)
      ((Finset.le_sup (f := fun s => σ ⟨e.1, (hb e he).1⟩ s + 1) (Finset.mem_univ ⟨s, hs⟩)).trans
        (hp ⟨e.1, (hb e he).1⟩ ⟨e.2, (hb e he).2⟩ he ⟨t, ht⟩))
    exact (congrArg Prod.fst (op_table τ a ⟨e.1, _⟩ ⟨s, hs⟩)).trans_lt
      (h.trans_eq (congrArg Prod.fst (op_table τ a ⟨e.2, _⟩ ⟨t, ht⟩)).symm)
  · rw [← late_card i fun j s => (op (table τ a) j s).1]
    refine (Finset.card_le_card (Finset.monotone_filter_right _ fun j _ h => ?_)).trans hk
    simp only [op_table] at h
    exact h.trans_le (Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (Nat.count_le _) 1)

/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := Shop) (β := Cert)
    (P := fun i => WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) polyRaw_valid (fun _ _ h => sound (of_decide_eq_true h))
    (.X * (2 * (.X * (2 * (2 * (.X * .X) + 2) + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  iterate 2
    · repeat' first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
    · repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  · cases hx : bitDecode (α := Shop) x <;> simp [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, hx]
  · obtain ⟨σ, a, hσ, h⟩ := complete hw hf
    refine ⟨table σ a, decide_eq_true h, ?_⟩
    simpa using table_length ((PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
      ((PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)) σ a hσ

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs
