/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma

/-!
# Two parallel multipurpose machines with chains: membership in NP

The certificate gives one machine, start and finish per job, and a table of strict reachability.
The verifier enumerates the jobs from the instance and checks the table by the last-edge
recurrence. Positive job lengths and the time inequalities on arcs make that recurrence well
founded, even though the input need not list the transitive reduction. The verifier only compares
and adds binary times; it never loops over the horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation opLength eligible IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### The verifier -/

private abbrev Inst := MultipurposeParallelTwoMachinesChainsMakespanInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Job := List (ℕ × List ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := List Row × Edges

private def localOk (K : ℕ) (job : Job) (r : Row) : Prop :=
  job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ (∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 2) ∧
    r.1 ∈ o.2 ∧ r.2.1 + o.1 = r.2.2 ∧ r.2.2 ≤ K

private def pairOk (E : Edges) (j k : ℕ) (r s : Row) : Prop :=
  ((j, k) ∈ E → r.2.2 ≤ s.2.1) ∧
    (j ≠ k → r.1 = s.1 → r.2.2 ≤ s.2.1 ∨ s.2.2 ≤ r.2.1)

private def cover (u : List ℕ) (R : Edges) (j k : ℕ) : Prop :=
  (j, k) ∈ R ∧ ¬∃ z ∈ u, (j, z) ∈ R ∧ (z, k) ∈ R

private def tableOk (u : List ℕ) (E R : Edges) : Prop :=
  (∀ j ∈ u, ∀ k ∈ u, (j, k) ∈ R ↔ (j, k) ∈ E ∨ ∃ z ∈ u, (j, z) ∈ R ∧ (z, k) ∈ E) ∧
  ∀ j ∈ u, ∀ a ∈ u, ∀ b ∈ u,
    (cover u R j a → cover u R j b → a = b) ∧ (cover u R a j → cover u R b j → a = b)

private def row (rs : List Row) (j : ℕ) : Row := rs.getD j (0, 0, 0)

private def check (i : Inst) (c : Cert) : Prop :=
  let n := i.1.2.1.length
  let u := List.range n
  i.1.1 = 2 ∧ (∀ e ∈ i.2, e.1 < n ∧ e.2 < n) ∧
  (∀ j ∈ u, localOk i.1.2.2 (i.1.2.1.getD j []) (row c.1 j)) ∧
  (∀ j ∈ u, ∀ k ∈ u, pairOk i.2 j k (row c.1 j) (row c.1 k)) ∧
  tableOk u i.2 c.2

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem checkT : PolyRaw (fun p : Inst × Cert => decide (check p.1 p.2)) := by
  unfold check
  simp only [Bool.decide_and]
  unfold localOk pairOk row tableOk cover
  simp only [↓List.decide_forall_mem, ↓List.decide_exists_mem, ↓Bool.decide_and,
    ↓Bool.decide_or, ↓Bool.decide_iff_dist, Bool.beq_eq_decide_eq, ne_eq, ↓decide_not,
    imp_iff_not_or, Bool.not_not]
  fun_prop

/-! ### Checking the transitive closure -/

private abbrev Idx (i : Inst) := Fin i.1.2.1.length

private theorem table_spec {i : Inst} {R : Edges}
    (hr : ∀ j k : Idx i, (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k) :
    tableOk (List.range i.1.2.1.length) i.2 R ↔ IsChains i := by
  have hcov (j k : Idx i) : cover (List.range i.1.2.1.length) R j k ↔
      ImmediatePredecessor i.2 j k := by
    simp only [cover, List.mem_range, ← exists_prop (a := _ < _), Nat.exists_lt_iff_fin, hr,
      ImmediatePredecessor, not_exists]
  simp only [tableOk, List.mem_range, Nat.forall_lt_iff_fin, ← exists_prop (a := _ < _),
    Nat.exists_lt_iff_fin, hcov, hr, Fin.val_inj, IsChains]
  exact ⟨fun h => ⟨fun j a b => (h.2 j a b).1, fun j a b => (h.2 j a b).2⟩,
    fun h => ⟨Relation.transGen_iff (Prec i.2), fun j a b => ⟨h.1 j a b, h.2 j a b⟩⟩⟩

private theorem table_sound {i : Inst} {R : Edges}
    (ht : tableOk (List.range i.1.2.1.length) i.2 R)
    (t : Idx i → ℕ) (inc : ∀ j k, Prec i.2 j k → t j < t k) : IsChains i := by
  have step := ht.1
  simp only [List.mem_range, Nat.forall_lt_iff_fin, ← exists_prop (a := _ < _),
    Nat.exists_lt_iff_fin] at step
  suffices hr : ∀ j k : Idx i, (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k from
    (table_spec hr).mp ht
  intro j k
  constructor
  · induction k using (measure t).wf.induction with
    | h k ih =>
      intro h
      rcases (step j k).mp h with e | ⟨z, hz, e⟩
      · exact .single e
      · exact (ih z (inc z k e) hz).tail e
  · intro h
    induction h with
    | single h => exact (step _ _).mpr (.inl h)
    | tail _ e ih => exact (step _ _).mpr (.inr ⟨_, ih, e⟩)

/-! ### Soundness and completeness of the schedule checks -/

private theorem readJob (i : Inst) (j : Idx i) : i.1.2.1.getD j.val [] = i.1.2.1.get j := by
  simp [List.getD, j.isLt]

private theorem sound {i : Inst} {c : Cert} (hc : check i c) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesChainsMakespanFeasible i := by
  obtain ⟨hm, he, hl, hp, ht⟩ := hc
  simp only [List.mem_range, Nat.forall_lt_iff_fin, readJob] at hl hp
  let r (j : Idx i) := row c.1 j
  have one (j : Idx i) := (hl j).1
  have allJobs (job : Job) (hj : job ∈ i.1.2.1) :
      job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ o.2 ≠ [] ∧ ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 2 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    refine ⟨one j, fun o ho => ?_⟩
    obtain ⟨hpos, hvalid, hmem, -⟩ := (hl j).2 o ho
    exact ⟨hpos, List.ne_nil_of_mem hmem, hvalid⟩
  have atOp (t : Operation i.1) := (hl t.1).2 _ (List.get_mem _ t.2)
  have inc (j k : Idx i) (e : Prec i.2 j k) : (r j).2.1 < (r k).2.1 := by
    let t : Operation i.1 := ⟨j, ⟨0, by rw [one]; decide⟩⟩
    have hlt : (r j).2.1 < (r j).2.2 := (atOp t).2.2.2.1 ▸
      Nat.lt_add_of_pos_right (atOp t).1
    exact hlt.trans_le ((hp j k).1 e)
  have path {j k : Idx i} (h : Relation.TransGen (Prec i.2) j k) :
      (r j).2.1 < (r k).2.1 := by
    induction h with
    | single e => exact inc _ _ e
    | tail _ e ih => exact ih.trans (inc _ _ e)
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨he, fun j h => lt_irrefl _ (path h)⟩,
    table_sound ht (fun j => (r j).2.1) inc⟩,
    fun t => (r t.1).1, fun t => (r t.1).2.1, ⟨fun t => (atOp t).2.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj
    exact List.ne_nil_of_length_pos (by rw [(allJobs job hj).1]; decide)
  · exact fun job hj o ho => ((allJobs job hj).2 o ho).2.1
  · rw [hm]
    exact fun job hj o ho => ((allJobs job hj).2 o ho).2.2
  · exact fun job hj => ⟨(allJobs job hj).1, fun o ho => ((allJobs job hj).2 o ho).1⟩
  · intro t s hne heq _ _
    have hd : t.1.val ≠ s.1.val := by
      obtain ⟨j, a⟩ := t
      obtain ⟨k, b⟩ := s
      intro h
      obtain rfl : j = k := Fin.ext h
      have := one j
      have : a = b := Fin.ext (by omega)
      exact hne (by rw [this])
    simpa only [opLength, r, (atOp t).2.2.2.1, (atOp s).2.2.2.1] using
      (hp t.1 s.1).2 hd heq
  · intro j a b h
    have := one j
    omega
  · intro t s h
    simpa only [opLength, r, (atOp t).2.2.2.1] using (hp t.1 s.1).1 h
  · intro t
    exact (atOp t).2.2.2.1.le.trans (atOp t).2.2.2.2

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesChainsMakespanFeasible i) :
    ∃ (rs : List Row) (R : Edges), let n := i.1.2.1.length
      check i (rs, R) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2 ≤ i.1.2.2) ∧
      R.length ≤ n * n ∧ ∀ e ∈ R, e.1 < n ∧ e.2 < n := by
  classical
  obtain ⟨⟨hm, -, -, hm'⟩, hj, he, hc⟩ := hw
  rw [hm] at hm'
  obtain ⟨a, σ, ⟨ha, hs, -⟩, hp, hk⟩ := hf
  let n := i.1.2.1.length
  let u := List.range n
  let R := (u ×ˢ u).filter fun e => decide (∃ j k : Idx i,
    j.val = e.1 ∧ k.val = e.2 ∧ Relation.TransGen (Prec i.2) j k)
  have hr (j k : Idx i) : (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k := by
    simp [R, u, n, j.isLt, k.isLt, Fin.val_inj]
  have hjob (j : Idx i) := hj _ (List.get_mem _ j)
  let op (j : Idx i) : Operation i.1 := ⟨j, ⟨0, by rw [(hjob j).1]; decide⟩⟩
  let r (j : Idx i) : Row := (a (op j), σ (op j), σ (op j) + opLength i.1 (op j))
  have read (j : Idx i) : row (List.ofFn r) j.val = r j := by
    simp [row, List.getD, j.isLt]
  have pos (j : Idx i) : 0 < opLength i.1 (op j) := (hjob j).2 _ (List.get_mem _ (op j).2)
  have machines (j : Idx i) := hm' _ (List.get_mem _ j) _ (List.get_mem _ (op j).2)
  refine ⟨List.ofFn r, R, ⟨hm, he.1, ?_, ?_, (table_spec hr).mpr hc⟩,
    List.length_ofFn, ?_, ?_, ?_⟩
  · simp only [List.mem_range, Nat.forall_lt_iff_fin]
    intro j
    rw [readJob, read]
    refine ⟨(hjob j).1, fun o ho => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have hk' : k = (op j).2 := by
      have := (hjob j).1
      change k = (⟨0, _⟩ : Fin (i.1.2.1.get j).length)
      exact Fin.ext (by simp only; omega)
    rw [hk']
    exact ⟨pos j, machines j, ha _, rfl, hk _⟩
  · simp only [List.mem_range, Nat.forall_lt_iff_fin]
    intro j k
    rw [read, read]
    refine ⟨fun h => hp _ _ h, fun hne heq => hs _ _ ?_ heq (pos j) (pos k)⟩
    exact fun h => hne (congrArg (fun t : Operation i.1 => t.1.val) h)
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨(machines j _ (ha _)).2, (Nat.le_add_right _ _).trans (hk _), hk _⟩
  · exact (List.length_filter_le _ _).trans (by rw [List.length_product]; simp [u, n])
  · rintro ⟨j, k⟩ h
    simpa [u, n] using (List.mem_filter.mp h).1

/-! ### Encoded length of the witness constructed by `complete` -/

private theorem short {i : Inst} {rs : List Row} {R : Edges} (hl : rs.length = i.1.2.1.length)
    (hs : ∀ r ∈ rs, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2 ≤ i.1.2.2)
    (hr : R.length ≤ i.1.2.1.length * i.1.2.1.length)
    (he : ∀ e ∈ R, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length) :
    (bitEncode (rs, R)).length ≤ 16 * ((bitEncode i).length + 1) ^ 3 := by
  let X := (bitEncode i).length
  have bounds : i.1.2.1.length ≤ X ∧ i.1.2.2.size ≤ X := by
    have := PolyRaw.length_le_encode_list i.1.2.1
    simp only [X, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrows : (bitEncode rs).length ≤ X * (2 * (3 * X + 6) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * X + 6) ?_).trans
      (Nat.mul_le_mul_right _ (hl.le.trans bounds.1))
    intro r h
    obtain ⟨hm, hstart, hfinish⟩ := hs r h
    have hm' := (size_le_self _).trans hm
    have hs' := (Nat.size_le_size hstart).trans bounds.2
    have hf' := (Nat.size_le_size hfinish).trans bounds.2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hreach : (bitEncode R).length ≤ X * X * (2 * (3 * X + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * X + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul bounds.1 bounds.1)))
    intro e h
    have hj := (size_le_self _).trans ((he e h).1.le.trans bounds.1)
    have hk := (size_le_self _).trans ((he e h).2.le.trans bounds.1)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  rw [length_bitEncode_prod]
  change 2 * (bitEncode rs).length + 1 + (bitEncode R).length ≤ 16 * (X + 1) ^ 3
  ring_nf at hrows hreach ⊢
  omega

/-! ### Membership in NP -/

/-- **`PMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsMakespan_mem_NP :
    multipurposeParallelTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
    MultipurposeParallelTwoMachinesChainsMakespanFeasible i) ?_ ?_ ?_ ?_ (fun x => ?_)
    checkT (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 3) (fun i hg => ?_)
  · repeat first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
  · repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  · repeat first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
  · repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  · cases hx : bitDecode (α := Inst) x <;>
      simp [multipurposeParallelTwoMachinesChainsMakespanDec, hx]
  · obtain ⟨rs, R, hcheck, hl, hs, hr, he⟩ := complete hg.1 hg.2
    exact ⟨_, decide_eq_true hcheck, by simpa using short hl hs hr he⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan
