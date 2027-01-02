/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# NP membership for two multipurpose machines with chains, unit times and total tardiness

The certificate gives the machine and start time of each job, a precedence reachability table,
and one tardiness allowance per job. The allowances must add up to at most the input budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := MultipurposeParallelTwoMachinesUnitChainsTardinessInstance
private abbrev Job (i : Input) := Fin i.1.1.2.1.length
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := (Pairs × Pairs) × List ℕ

/-! ### Schedules as lists of pairs -/

private def Fits (i : Input) (f : Job i → ℕ × ℕ) : Prop :=
  (∀ j, ∀ o ∈ i.1.1.2.1.get j, (f j).1 ∈ o.2) ∧ Function.Injective f ∧
    ∀ j k : Job i, (j.val, k.val) ∈ i.1.2 → (f j).2 < (f k).2

-- For a well-formed instance, jobs and operations correspond one-to-one. Since each
-- operation lasts one time unit, a collision is exactly a repeated machine-time pair.
private theorem feasible_iff {i : Input} (hw : WellFormed i) :
    MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i ↔
      ∃ f, Fits i f ∧ (∑ j, ((f j).2 + 1 - dueDate i j)) ≤ i.1.1.2.2 := by
  let Op := (j : Job i) × Fin (i.1.1.2.1.get j).length
  have one (j : Job i) := hw.1.2.1 _ (List.get_mem _ j)
  let e : Op ≃ Job i := {
    toFun := Sigma.fst
    invFun j := ⟨j, ⟨0, by rw [(one j).1]; decide⟩⟩
    right_inv _ := rfl
    left_inv := by
      rintro ⟨j, k⟩
      have h := (one j).1
      have hk := k.isLt
      exact congrArg (Sigma.mk j) (Fin.ext (by change 0 = k.val; omega)) }
  let duration (t : Op) := ((i.1.1.2.1.get t.1).get t.2).1
  have unit (t : Op) : duration t = 1 := (one t.1).2 _ (List.get_mem _ t.2)
  have total (σ : Op → ℕ) : (∑ t, (σ t + duration t - dueDate i t.1)) =
      ∑ j, (σ (e.symm j) + 1 - dueDate i j) := by
    simp only [unit]
    exact (Equiv.sum_comp e.symm (fun t => σ t + 1 - dueDate i t.1)).symm
  constructor
  · rintro ⟨a, σ, ⟨he, hno, _⟩, hp, hb⟩
    refine ⟨fun j => (a (e.symm j), σ (e.symm j)), ⟨?_, ?_, ?_⟩, (total σ).symm.le.trans hb⟩
    · intro j o ho
      obtain ⟨k, rfl⟩ := List.get_of_mem ho
      have h : e.symm j = ⟨j, k⟩ := e.symm_apply_apply ⟨j, k⟩
      change a (e.symm j) ∈ _
      rw [h]
      exact he ⟨j, k⟩
    · intro j k h
      by_contra hn
      have hne := e.symm.injective.ne hn
      have pos (t : Op) : 0 < duration t := by rw [unit]; decide
      have hor := hno _ _ hne (congrArg Prod.fst h) (pos _) (pos _)
      change σ (e.symm j) + duration (e.symm j) ≤ σ (e.symm k) ∨
        σ (e.symm k) + duration (e.symm k) ≤ σ (e.symm j) at hor
      have ht : σ (e.symm j) = σ (e.symm k) := congrArg Prod.snd h
      rw [unit, unit, ht] at hor
      omega
    · intro j k hjk
      have h : σ (e.symm j) + duration (e.symm j) ≤ σ (e.symm k) := hp _ _ hjk
      rw [unit] at h
      exact h
  · rintro ⟨f, ⟨he, hi, hp⟩, hb⟩
    refine ⟨fun t => (f t.1).1, fun t => (f t.1).2, ⟨?_, ?_, ?_⟩, ?_,
      (total (fun t => (f t.1).2)).le.trans hb⟩
    · exact fun t => he _ _ (List.get_mem _ t.2)
    · intro t t' hn hm _ _
      have ht : (f t.1).2 ≠ (f t'.1).2 := fun h => hn (e.injective (hi (Prod.ext hm h)))
      change (f t.1).2 + duration t ≤ (f t'.1).2 ∨ (f t'.1).2 + duration t' ≤ (f t.1).2
      rw [unit, unit]
      omega
    · intro j k k' hk
      have h := (one j).1
      have hk' := k'.isLt
      omega
    · intro t t' h
      change (f t.1).2 + duration t ≤ (f t'.1).2
      rw [unit]
      exact hp _ _ h

/-! ### Checking reachability and the chain condition -/

-- Split a nonempty path at its last arc. Strictly increasing start times make this
-- recurrence determine the whole reachability table on job indices.
private def paths (n : ℕ) (A R : Pairs) : Bool :=
  (List.range n).all fun j => (List.range n).all fun k =>
    decide (decide ((j, k) ∈ R) = decide ((j, k) ∈ A ∨
      ∃ c ∈ List.range n, (j, c) ∈ R ∧ (c, k) ∈ A))

private def ExactTable (n : ℕ) (A R : Pairs) : Prop :=
  (fun j k : Fin n => (j.val, k.val) ∈ R) =
    Relation.TransGen (fun j k : Fin n => (j.val, k.val) ∈ A)

private theorem paths_iff {n : ℕ} {A R : Pairs} {t : Fin n → ℕ}
    (ht : ∀ j k : Fin n, (j.val, k.val) ∈ A → t j < t k) :
    paths n A R = true ↔ ExactTable n A R := by
  have spec : paths n A R = true ↔ ∀ j k : Fin n,
      (j.val, k.val) ∈ R ↔ (j.val, k.val) ∈ A ∨
        ∃ c : Fin n, (j.val, c.val) ∈ R ∧ (c.val, k.val) ∈ A := by
    simp only [paths, List.all_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_decide,
      Fin.forall_iff, Fin.exists_iff, exists_prop]
  rw [spec, ExactTable]
  constructor
  · intro h
    funext j k
    apply propext
    constructor
    · induction k using (measure t).wf.induction with
      | h k ih =>
        intro p
        rcases (h j k).mp p with e | ⟨c, r, e⟩
        · exact .single e
        · exact .tail (ih c (ht c k e) r) e
    · intro p
      induction p with
      | single e => exact (h _ _).mpr (.inl e)
      | tail _ e ih => exact (h _ _).mpr (.inr ⟨_, ih, e⟩)
  · intro h j k
    have eq (a b : Fin n) := congrFun (congrFun h a) b
    simp only [eq]
    constructor
    · rintro (e | ⟨r, e⟩)
      · exact .inl e
      · exact .inr ⟨_, r, e⟩
    · rintro (e | ⟨_, r, e⟩)
      · exact .single e
      · exact .tail r e

private def immediate (n : ℕ) (R : Pairs) (j k : ℕ) : Bool :=
  decide ((j, k) ∈ R ∧ ∀ c ∈ List.range n, ¬ ((j, c) ∈ R ∧ (c, k) ∈ R))

private def valid (i : Input) (R : Pairs) : Bool :=
  let jobs := i.1.1.2.1
  let n := jobs.length
  let edge := immediate n R
  let machines := decide (i.1.1.1 = 2 ∧ (∀ job ∈ jobs, ¬ job = []) ∧
    (∀ job ∈ jobs, ∀ o ∈ job, ¬ o.2 = []) ∧
    ∀ job ∈ jobs, ∀ o ∈ job, ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ i.1.1.1)
  let units := decide (∀ job ∈ jobs, job.length = 1 ∧ ∀ o ∈ job, o.1 = 1)
  let arcs := decide (∀ e ∈ i.1.2, e.1 < n ∧ e.2 < n) &&
    (List.range n).all fun j => !decide ((j, j) ∈ R)
  let chains := (List.range n).all fun j => (List.range n).all fun a => (List.range n).all fun b =>
    (!edge j a || (!edge j b || decide (a = b))) &&
    (!edge a j || (!edge b j || decide (a = b)))
  machines && (units && (arcs && chains))

private theorem all_indices {n : ℕ} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp only [List.all_eq_true, List.mem_range, Fin.forall_iff]

private theorem valid_iff {i : Input} {R : Pairs} (hr : ExactTable i.1.1.2.1.length i.1.2 R) :
    valid i R = true ∧ i.2.length = i.1.1.2.1.length ↔ WellFormed i := by
  let reach := Relation.TransGen (fun j k : Job i => (j.val, k.val) ∈ i.1.2)
  have edge (j k : Job i) : immediate i.1.1.2.1.length R j k = true ↔
      reach j k ∧ ∀ c, ¬ (reach j c ∧ reach c k) := by
    rw [← show _ = reach from hr]
    simp only [immediate, decide_eq_true_eq, List.mem_range, Fin.forall_iff]
  have loop (j : Job i) : (j.val, j.val) ∈ R ↔ reach j j := iff_of_eq (congrFun (congrFun hr j) j)
  refine and_congr ?_ Iff.rfl
  simp only [valid, Bool.and_eq_true, all_indices, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, ← imp_iff_not_or, edge, decide_eq_true_eq, loop, Fin.val_inj]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  simp only [forall_and]
  rfl

/-! ### The typed verifier -/

private def check (z : Input × Certificate) : Bool :=
  let i := z.1
  let S := z.2.1.1
  let R := z.2.1.2
  let T := z.2.2
  let n := i.1.1.2.1.length
  let slot := fun j => S.getD j (0, 0)
  decide (S.length = n ∧ T.length = n) &&
    ((List.range n).all fun j => (i.1.1.2.1.getD j []).all fun o => decide ((slot j).1 ∈ o.2)) &&
    decide (S.dedup = S) &&
    ((List.range n).all fun j => (List.range n).all fun k =>
      !decide ((j, k) ∈ i.1.2) || decide ((slot j).2 < (slot k).2)) &&
    paths n i.1.2 R && valid i R && decide (i.2.length = n) &&
    ((List.range n).all fun j => decide ((slot j).2 + 1 ≤ i.2.getD j 0 + T.getD j 0)) &&
    decide (T.sum ≤ i.1.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check valid paths immediate
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_or, Bool.decide_and,
    decide_not]
  fun_prop

private theorem check_iff (i : Input) (f : Job i → ℕ × ℕ) (R : Pairs) (g : Job i → ℕ) :
    check (i, ((List.ofFn f, R), List.ofFn g)) = true ↔
      Fits i f ∧ ExactTable i.1.1.2.1.length i.1.2 R ∧
      WellFormed i ∧ (∀ j, (f j).2 + 1 ≤ dueDate i j + g j) ∧ (∑ j, g j) ≤ i.1.1.2.2 := by
  have get {α : Type} (u : Job i → α) (d : α) (j : Job i) : (List.ofFn u).getD j d = u j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, true_and,
    List.dedup_eq_self, List.nodup_ofFn, all_indices, List.getD_eq_get, get, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, List.sum_ofFn, Fits, and_assoc]
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hp => ?_
  rw [paths_iff (t := fun j => (f j).2) hp]
  refine and_congr_right fun hr => ?_
  rw [← and_assoc, valid_iff (i := i) hr]
  rfl

private theorem sound (i : Input) (w : Certificate) (h : check (i, w) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i := by
  obtain ⟨⟨S, R⟩, T⟩ := w
  have hl : S.length = i.1.1.2.1.length ∧ T.length = i.1.1.2.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact ⟨h.1, h.2.1⟩
  have asList {α : Type} {l : List α} {n : ℕ} (e : l.length = n) :
      ∃ f : Fin n → α, List.ofFn f = l := by subst n; exact ⟨_, List.ofFn_get l⟩
  obtain ⟨f, rfl⟩ := asList hl.1
  obtain ⟨g, rfl⟩ := asList hl.2
  obtain ⟨hf, _, hw, hc, hb⟩ := (check_iff i f R g).mp h
  refine ⟨hw, (feasible_iff hw).mpr ⟨f, hf, ?_⟩⟩
  exact (Finset.sum_le_sum fun j _ => Nat.sub_le_iff_le_add.mpr
    ((hc j).trans_eq (Nat.add_comm _ _))).trans hb

/-! ### Constructing a short witness -/

open PolyRaw (length_encode_list_le length_encode_prod length_encode_nat_mono
  length_encode_fst_le length_encode_snd_le)

private theorem reachability (i : Input) {N : ℕ} (hn : i.1.1.2.1.length ≤ N) :
    ∃ R : Pairs, ExactTable i.1.1.2.1.length i.1.2 R ∧
      (bitEncode R).length ≤ N * N * (2 * (3 * N + 1) + 1) := by
  classical
  let jobs := List.finRange i.1.1.2.1.length
  let keep (p : Job i × Job i) :=
    decide (Relation.TransGen (fun j k : Job i => (j.val, k.val) ∈ i.1.2) p.1 p.2)
  let R := ((jobs ×ˢ jobs).filter keep).map fun p => (p.1.val, p.2.val)
  refine ⟨R, ?_, ?_⟩
  · funext j k
    apply propext
    change (j.val, k.val) ∈ R ↔ _
    simp [R, jobs, keep, Fin.val_inj]
  · have hlen : R.length ≤ N * N := by
      unfold R
      rw [List.length_map]
      apply (List.length_filter_le _ _).trans
      simpa only [jobs, List.length_product, List.length_finRange] using Nat.mul_le_mul hn hn
    refine (length_encode_list_le R (3 * N + 1) ?_).trans (Nat.mul_le_mul_right _ hlen)
    intro p hp
    obtain ⟨⟨j, k⟩, _, rfl⟩ := List.mem_map.mp hp
    have small (a : Job i) : (bitEncode a.val).length ≤ N := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Cslib.Complexity.PolyTimeKit.size_le_self _).trans (a.isLt.le.trans hn)
    rw [length_encode_prod]
    exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (small j)) 1)
      (small k)).trans (by omega)

open Polynomial (X)

private noncomputable def bound : Polynomial ℕ :=
  let slots := X * (2 * (2 * X + 6) + 1)
  let reach := X * X * (2 * (3 * X + 1) + 1)
  2 * (2 * slots + 1 + reach) + 1 + X * (2 * X + 1)

private theorem complete (i : Input)
    (h : WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i) :
    ∃ w : Certificate, check (i, w) = true ∧
      (bitEncode w).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨hw, feasible⟩ := h
  obtain ⟨f, hf, hb⟩ := (feasible_iff hw).mp feasible
  let g (j : Job i) := (f j).2 + 1 - dueDate i j
  let N := (bitEncode i).length
  have hn : i.1.1.2.1.length ≤ N := by
    rw [← hw.2]
    exact (PolyRaw.length_le_encode_list i.2).trans (length_encode_snd_le i)
  obtain ⟨R, hr, hR⟩ := reachability i hn
  have hc (j : Job i) : (f j).2 + 1 ≤ dueDate i j + g j := by unfold g; omega
  refine ⟨((List.ofFn f, R), List.ofFn g), (check_iff i f R g).mpr ⟨hf, hr, hw, hc, hb⟩, ?_⟩
  -- Each allowance fits the budget, so the due date plus the budget bounds the start time.
  have cost (j : Job i) : (bitEncode (g j)).length ≤ N := by
    have hj := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hbase := (length_encode_fst_le i.1).trans (length_encode_fst_le i)
    exact (length_encode_nat_mono (hj.trans hb)).trans ((length_encode_snd_le i.1.1.2).trans
      ((length_encode_snd_le i.1.1).trans hbase))
  have hT := length_encode_list_le (List.ofFn g) N (List.forall_mem_ofFn_iff.mpr cost)
  rw [List.length_ofFn] at hT
  have hS := length_encode_list_le (List.ofFn f) (2 * N + 6) (by
    refine List.forall_mem_ofFn_iff.mpr fun j => ?_
    have hj := List.get_mem i.1.1.2.1 j
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (hw.1.1.2.1 _ hj)
    have hm := hw.1.1.2.2.2 _ hj _ ho _ (hf.1 j o ho)
    rw [hw.1.1.1] at hm
    have hm' : (bitEncode (f j).1).length ≤ 2 := length_encode_nat_mono hm.2
    have hd : (bitEncode (dueDate i j)).length ≤ N := by
      unfold dueDate
      rw [List.getD_eq_getElem _ _ (show j.val < i.2.length by rw [hw.2]; exact j.isLt)]
      exact (PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans (length_encode_snd_le i)
    have ht := (length_encode_nat_mono (Nat.le_of_succ_le (hc j))).trans
      (PolyRaw.length_encode_add_le _ _)
    rw [length_encode_prod]
    have := cost j
    omega)
  rw [List.length_ofFn] at hS
  have hs' := hS.trans (Nat.mul_le_mul_right _ hn)
  have ht' := hT.trans (Nat.mul_le_mul_right _ hn)
  rw [length_encode_prod, length_encode_prod]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs') 1) hR)) 1) ht'

/-- **`PMPM2|chains; p_i=1|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesUnitChainsTardiness_mem_NP :
    multipurposeParallelTwoMachinesUnitChainsTardinessDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw ?_ ?_ ?_ ?_ ?_ polyCheck sound bound complete
  · repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · intro x
    cases hx : bitDecode (α := Input) x <;>
      simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, hx]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness
