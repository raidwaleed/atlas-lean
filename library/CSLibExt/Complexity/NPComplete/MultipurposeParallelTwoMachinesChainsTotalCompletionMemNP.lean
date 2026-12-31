/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-machine multipurpose scheduling with chains and total completion time belongs to NP

A certificate is a pair `(S, R)` of lists: `S` gives the machine and the start time of every job,
and `R` the pairs `(j, k)` of jobs such that `k` is reachable from `j` along precedence arcs. The
check `check` tests the instance, the schedule and its total completion time, and that `R`
satisfies the last-arc recursion for reachability. Along each arc the start time strictly
increases, so this recursion has only one solution. Testing the covers of `R` allows redundant
precedence arcs. The check compares and adds binary numbers and never loops up to the bound `K`.

* `check_iff`: the check passes exactly when the instance is well formed, `S` is a schedule that
  obeys the arcs with total completion time at most `K`, and `R` is reachability on the jobs.
* `polyRaw_check`: the check is raw polynomial-time.
* `exists_certificate`: a well-formed instance with a feasible schedule has an accepted
  certificate of encoded length at most cubic in that of the instance.

`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` derives membership in NP from them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop
open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule)
open MultipurposeParallelTwoMachinesChainsMakespan
  (MultipurposeParallelTwoMachinesChainsMakespanInstance WellFormed IsChains)
open MultipurposeParallelPrecedenceTotalCompletion
  (MultipurposeParallelPrecedenceTotalCompletionFeasible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### The check on decoded instances -/

private abbrev Input := MultipurposeParallelTwoMachinesChainsMakespanInstance

/-- A certificate `(S, R)`: the machine and the start time of each job, in the order of the jobs,
and the pairs `(j, k)` of jobs such that `k` is reachable from `j` along arcs. -/
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The indices of the jobs of `i`. -/
private abbrev jobs (i : Input) : List ℕ := List.range i.1.2.1.length

/-- The operations of job `j`, none when `j` is not the index of a job. -/
private abbrev ops (i : Input) (j : ℕ) : List (ℕ × List ℕ) := i.1.2.1.getD j []

/-- The machine that the certificate gives to job `j`, `0` when it has no entry for `j`. -/
private def mach (c : Cert) (j : ℕ) : ℕ := (c.1.getD j (0, 0)).1

/-- The start time that the certificate gives to job `j`, `0` when it has no entry for `j`. -/
private def start (c : Cert) (j : ℕ) : ℕ := (c.1.getD j (0, 0)).2

/-- The certificate lists `k` as reachable from `j`, but for no job `b` lists both `b` as reachable
from `j` and `k` as reachable from `b`. -/
private def cover (i : Input) (c : Cert) (j k : ℕ) : Bool :=
  decide ((j, k) ∈ c.2 ∧ ∀ b ∈ jobs i, ¬ ((j, b) ∈ c.2 ∧ (b, k) ∈ c.2))

/-- The check of a certificate `(S, R)`. The instance has two machines, nonempty jobs, and nonempty
machine sets among these machines; every job is one operation, of positive length; the arcs name
jobs. Every job runs on an eligible machine, ends by the start of every job to which it has an arc,
and does not overlap another job on its machine; the completion times add up to at most `K`. On the
jobs, `R` satisfies the last-arc recursion for reachability, and its covers give every job at most
one immediate successor and at most one immediate predecessor. -/
private def check (i : Input) (c : Cert) : Bool :=
  decide (i.1.1 = 2 ∧ (∀ job ∈ i.1.2.1, job ≠ []) ∧ (∀ job ∈ i.1.2.1, ∀ o ∈ job, o.2 ≠ []) ∧
    ∀ job ∈ i.1.2.1, ∀ o ∈ job, ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ i.1.1) &&
  decide (∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, 0 < o.1) &&
  decide (∀ e ∈ i.2, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length) &&
  decide (∀ j ∈ jobs i, ∀ o ∈ ops i j, mach c j ∈ o.2 ∧ ∀ k ∈ jobs i, ∀ p ∈ ops i k,
    ((j, k) ∈ i.2 → start c j + o.1 ≤ start c k) ∧
    (j ≠ k → mach c j = mach c k →
      start c j + o.1 ≤ start c k ∨ start c k + p.1 ≤ start c j)) &&
  decide (((jobs i).map fun j => ((ops i j).map fun o => start c j + o.1).sum).sum ≤ i.1.2.2) &&
  decide (∀ j ∈ jobs i, ∀ k ∈ jobs i,
    (j, k) ∈ c.2 ↔ (j, k) ∈ i.2 ∨ ∃ b ∈ jobs i, (j, b) ∈ c.2 ∧ (b, k) ∈ i.2) &&
  decide (∀ j ∈ jobs i, ∀ a ∈ jobs i, ∀ b ∈ jobs i,
    (cover i c j a → cover i c j b → a = b) ∧ (cover i c a j → cover i c b j → a = b))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
/-- The check is raw polynomial-time. -/
private theorem polyRaw_check : PolyRaw fun z : Input × Cert => check z.1 z.2 := by
  unfold check mach start cover
  simp only [Bool.decide_eq_true, Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist, decide_not,
    imp_iff_not_or, List.decide_forall_mem, List.decide_exists_mem, ne_eq, beq_eq_decide]
  fun_prop

/-! ### Meaning of the check -/

private theorem all_range {n : ℕ} {P : ℕ → Prop} :
    (∀ j ∈ List.range n, P j) ↔ ∀ j : Fin n, P j := by
  simp [Fin.forall_iff]

private theorem ex_range {n : ℕ} {P : ℕ → Prop} :
    (∃ j ∈ List.range n, P j) ↔ ∃ j : Fin n, P j := by
  simp [Fin.exists_iff]

/-- If `t` strictly increases along `E` and `R` satisfies the last-arc recursion for `E`, then `R`
is the transitive closure of `E`: the recursion decreases `t`, which rules out spurious paths. -/
private theorem iff_transGen {α : Type} {E R : α → α → Prop} (t : α → ℕ)
    (lt : ∀ j k, E j k → t j < t k) (h : ∀ j k, R j k ↔ E j k ∨ ∃ b, R j b ∧ E b k) (j k : α) :
    R j k ↔ Relation.TransGen E j k := by
  induction k using (measure t).wf.induction with
  | h k ih =>
    rw [h, Relation.transGen_iff]
    exact or_congr_right (exists_congr fun b => and_congr_left fun e => ih b (lt b k e))

/-- Every job is a single operation, of positive length. -/
private abbrev Single (i : Input) : Prop :=
  ∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, 0 < o.1

/-- The operation of job `j` when every job is a single operation, of positive length. -/
private def jobOp {i : Input} (h : Single i) (j : Fin i.1.2.1.length) : Operation i.1 :=
  ⟨j, ⟨0, by rw [(h _ (List.get_mem _ j)).1]; exact Nat.one_pos⟩⟩

private theorem jobOp_fst {i : Input} (h : Single i) (t : Operation i.1) : jobOp h t.1 = t := by
  obtain ⟨j, k⟩ := t
  have := (h _ (List.get_mem _ j)).1
  exact congrArg (Sigma.mk j) (Fin.ext (by simp only; omega))

private theorem opLength_pos {i : Input} (h : Single i) (t : Operation i.1) : 0 < opLength i.1 t :=
  (h _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)

/-- `a` and `σ` form a schedule that obeys the arcs and has total completion time at most `K`. -/
private abbrev IsSchedule (i : Input) (a σ : Operation i.1 → ℕ) : Prop :=
  IsMPMJobShopSchedule i.1 a σ ∧
    (∀ t t' : Operation i.1, Prec i.2 t.1 t'.1 → σ t + opLength i.1 t ≤ σ t') ∧
    ∑ t, (σ t + opLength i.1 t) ≤ i.1.2.2

/-- A certificate `(S, R)` passes the check exactly when the instance is well formed, `S` gives a
schedule that obeys the arcs and has total completion time at most `K`, and, on the jobs, `R` is
reachability along arcs. -/
private theorem check_iff (i : Input) (c : Cert) : check i c = true ↔
    WellFormed i ∧ IsSchedule i (fun t => mach c t.1) (fun t => start c t.1) ∧
      ∀ j k : Fin i.1.2.1.length,
        (j.val, k.val) ∈ c.2 ↔ Relation.TransGen (Prec i.2) j k := by
  have hops (j : Fin i.1.2.1.length) : ops i j = i.1.2.1.get j := List.getD_eq_getElem _ _ j.2
  have hsum : ((jobs i).map fun j => ((ops i j).map fun o => start c j + o.1).sum).sum =
      ∑ t : Operation i.1, (start c t.1 + opLength i.1 t) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hops, ← Fin.sum_univ_fun_getElem]
    rfl
  have chain (hr : ∀ j k : Fin i.1.2.1.length,
      (j.val, k.val) ∈ c.2 ↔ Relation.TransGen (Prec i.2) j k) :
      (∀ j a b : Fin i.1.2.1.length, (cover i c j a → cover i c j b → a.val = b.val) ∧
        (cover i c a j → cover i c b j → a.val = b.val)) ↔ IsChains i := by
    simp only [cover, decide_eq_true_eq, all_range, hr, ← Fin.ext_iff, forall_and, IsChains,
      ImmediatePredecessor]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, all_range, ex_range, hops, hsum]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hm, h⟩, ha⟩, hs⟩, hK⟩, hR⟩, hc⟩
    have hs' (t t' : Operation i.1) :=
      (hs t.1 _ (List.get_mem _ t.2)).2 t'.1 _ (List.get_mem _ t'.2)
    have lt (j k : Fin i.1.2.1.length) (e : Prec i.2 j k) : start c j < start c k :=
      (Nat.lt_add_of_pos_right (opLength_pos h _)).trans_le ((hs' (jobOp h j) (jobOp h k)).1 e)
    have hr := iff_transGen (fun j : Fin _ => start c j) lt hR
    refine ⟨⟨hm, h, ⟨ha, fun j p => ?_⟩, (chain hr).1 hc⟩,
      ⟨⟨fun t => (hs t.1 _ (List.get_mem _ t.2)).1, fun t t' hne he _ _ => (hs' t t').2 ?_ he,
        fun j a b hab => ?_⟩, fun t t' => (hs' t t').1, hK⟩, hr⟩
    · have := Relation.TransGen.lift (p := (· < ·)) (fun j : Fin _ => start c j) lt _ _ p
      rw [Relation.transGen_eq_self] at this
      exact lt_irrefl _ this
    · exact fun e => hne (by rw [← jobOp_fst h t, ← jobOp_fst h t', Fin.ext e])
    · have := (h _ (List.get_mem _ j)).1
      omega
  · rintro ⟨⟨hm, h, ⟨ha, -⟩, hc⟩, ⟨⟨hmem, hsep, -⟩, hp, hK⟩, hr⟩
    refine ⟨⟨⟨⟨⟨⟨hm, h⟩, ha⟩, fun j o ho => ?_⟩, hK⟩, fun j k => ?_⟩, (chain hr).2 hc⟩
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 ho
      refine ⟨hmem ⟨j, a⟩, fun k p hk => ?_⟩
      obtain ⟨b, rfl⟩ := List.mem_iff_get.1 hk
      exact ⟨hp ⟨j, a⟩ ⟨k, b⟩, fun hne he => hsep ⟨j, a⟩ ⟨k, b⟩
        (fun e => hne (congrArg (fun t : Operation i.1 => t.1.val) e)) he
        (opLength_pos h _) (opLength_pos h _)⟩
    · simp only [hr]
      exact Relation.transGen_iff _ _ _

/-! ### Constructing a short certificate -/

/-- A well-formed instance with a feasible schedule has a certificate that passes the check, of
encoded length at most `6 L ^ 3 + 7 L ^ 2 + 22 L + 1`, where `L` is the encoded length of the
instance. -/
private theorem exists_certificate (i : Input)
    (hg : WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤
      (6 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 22 * Polynomial.X + 1).eval
        (bitEncode i).length := by
  classical
  obtain ⟨hw, a, σ, hs⟩ := hg
  have h : Single i := hw.2.1
  let n := i.1.2.1.length
  let S := List.ofFn fun j => (a (jobOp h j), σ (jobOp h j))
  let R := (List.finRange n ×ˢ List.finRange n).filter fun e =>
    decide (Relation.TransGen (Prec i.2) e.1 e.2)
  let c : Cert := (S, R.map fun e => (e.1.val, e.2.val))
  have hS (t : Operation i.1) : S.getD t.1 (0, 0) = (a t, σ t) := by
    rw [List.getD_eq_getElem _ _ (by simp [S]), List.getElem_ofFn, Fin.eta, jobOp_fst]
  refine ⟨c, (check_iff i c).2 ⟨hw, ?_, fun j k => ?_⟩, ?_⟩
  · simpa only [mach, start, c, hS] using hs
  · simp [c, R, Fin.val_inj]
  set L := (bitEncode i).length with hL
  have hn : n ≤ L ∧ i.1.2.2.size ≤ L := by
    have := length_le_length_bitEncode i.1.2.1
    simp only [hL, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, n]
    omega
  have hlen : R.length ≤ L * L :=
    (List.length_filter_le _ _).trans (by
      simpa only [List.length_product, List.length_finRange] using Nat.mul_le_mul hn.1 hn.1)
  have hS : (bitEncode S).length ≤ L * (2 * (L + 5) + 1) := by
    refine (length_bitEncode_list_le (m := L + 5) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [S] using hn.1))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    have ha := (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ _) _ (hs.1.1 (jobOp h j))).2
    have hσ := (Finset.single_le_sum (f := fun t => σ t + opLength i.1 t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (jobOp h j))).trans hs.2.2
    have ha' := size_le_self (a (jobOp h j))
    have hσ' := Nat.size_le_size ((Nat.le_add_right _ _).trans hσ)
    rw [hw.1.1] at ha
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hR : (bitEncode c.2).length ≤ L * L * (2 * (3 * L + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * L + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [c] using hlen))
    obtain ⟨⟨j, k⟩, -, rfl⟩ := List.mem_map.1 hp
    have := size_le_self j.val
    have := size_le_self k.val
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  rw [length_bitEncode_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  linarith

/-! ### Membership in NP -/

/-- **`PMPM2|chains|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn)))) cn)) cp)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))) dn)) dp)
    (polyCanonical_prod cp cp) (polyDecodable_prod dp dp)
    (P := fun i => WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i)
    (fun x => ?_) polyRaw_check (fun i c hc => ?_) _ exists_certificate
  · unfold multipurposeParallelTwoMachinesChainsTotalCompletionDec
    cases bitDecode (α := Input) x <;> simp
  · obtain ⟨hw, hs, -⟩ := (check_iff i c).1 hc
    exact ⟨hw, _, _, hs⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
