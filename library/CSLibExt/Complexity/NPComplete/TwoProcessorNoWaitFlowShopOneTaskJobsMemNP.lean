/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-processor no-wait flow shop with one-task jobs belongs to NP

A certificate lists, by job, the start times of the first tasks and of the second tasks, and the
job indices `0, …, n - 1` in any order, repetitions allowed. The verifier checks that the index
list holds `0` when there are jobs, stays below `n`, and holds `j + 1` with every listed
`j < n - 1`, so that quantifying over the list quantifies over the jobs. For every listed job it
checks that the job is well formed, that its second task ends by the deadline and, if the job has a
first task, that its second task starts when its first ends; for every two listed jobs it checks
the one-processor conditions on the second processor, and on the first processor when both jobs
have a first task. In a schedule meeting the deadline every task starts by the deadline, so a
yes-instance has a certificate of quadratic length, with first-task start time `0` for a job
without a first task.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate condition -/

private abbrev Inst := TwoProcessorNoWaitFlowShopOneTaskJobsInstance

-- First-task start times, second-task start times and job indices.
private abbrev Cert := List ℕ × (List ℕ × List ℕ)

private abbrev Data := Inst × Cert

-- The job with index `j`; a missing job reads as `(false, 0, 0)`.
private def job (i : Inst) (j : ℕ) : Bool × ℕ × ℕ := i.1.getD j (false, 0, 0)

-- `l` holds exactly the indices below `n`, possibly repeated.
private abbrev Spans (n : ℕ) (l : List ℕ) : Prop :=
  (0 < n → ∃ a ∈ l, a = 0) ∧ ∀ j ∈ l, j < n ∧ (j + 1 < n → ∃ a ∈ l, a = j + 1)

private theorem Spans.mem {n : ℕ} {l : List ℕ} (h : Spans n l) : ∀ j, j < n → j ∈ l
  | 0, hj => by
    obtain ⟨a, ha, rfl⟩ := h.1 hj
    exact ha
  | j + 1, hj => by
    obtain ⟨a, ha, rfl⟩ := (h.2 j (Spans.mem h j (by omega))).2 hj
    exact ha

-- The conditions on the job with index `j` alone.
private abbrev JobOk (z : Data) (j : ℕ) : Prop :=
  (¬ (job z.1 j).1 = true → (job z.1 j).2.1 = 0) ∧
    z.2.2.1.getD j 0 + (job z.1 j).2.2 ≤ z.1.2 ∧
    ((job z.1 j).1 = true → z.2.2.1.getD j 0 = z.2.1.getD j 0 + (job z.1 j).2.1)

-- The one-processor conditions on the jobs with indices `j` and `k`, on both processors.
private abbrev PairOk (z : Data) (j k : ℕ) : Prop :=
  ((job z.1 j).1 = true → (job z.1 k).1 = true →
      (z.2.1.getD j 0 = z.2.1.getD k 0 → j = k) ∧
        (z.2.1.getD k 0 < z.2.1.getD j 0 →
          z.2.1.getD k 0 + (job z.1 k).2.1 ≤ z.2.1.getD j 0)) ∧
    (z.2.2.1.getD j 0 = z.2.2.1.getD k 0 → j = k) ∧
    (z.2.2.1.getD k 0 < z.2.2.1.getD j 0 →
      z.2.2.1.getD k 0 + (job z.1 k).2.2 ≤ z.2.2.1.getD j 0)

private abbrev Accepts (z : Data) : Prop :=
  0 < z.1.2 ∧ Spans z.1.1.length z.2.2.2 ∧
    ∀ j ∈ z.2.2.2, JobOk z j ∧ ∀ k ∈ z.2.2.2, PairOk z j k

attribute [local fun_prop] PolyRaw.le

private theorem polyAccepts : PolyRaw (fun z => decide (Accepts z)) := by
  simp only [Accepts, Spans, JobOk, PairOk, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, decide_implies, dite_eq_ite, ite_not]
  unfold job
  fun_prop

/-! ### Soundness and completeness of the certificate condition -/

private theorem sound {i : Inst} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible i := by
  obtain ⟨s₁, s₂, l⟩ := c
  obtain ⟨hD, hs, hall⟩ := h
  have mem (j : Fin i.1.length) : (j : ℕ) ∈ l := hs.mem j j.isLt
  have hjob (j : Fin i.1.length) : job i j = i.1.get j := List.getD_eq_getElem _ _ j.isLt
  have one (j : Fin i.1.length) := (hall j (mem j)).1
  have two (j k : Fin i.1.length) := (hall j (mem j)).2 k (mem k)
  simp only [JobOk, PairOk, hjob] at one two
  refine ⟨⟨fun x hx => ?_, hD⟩, fun j => s₁.getD j 0, fun j => s₂.getD j 0,
    fun j k hj hk he => Fin.ext (((two j k).1 hj hk).1 he),
    fun j k hj hk hlt => ((two j k).1 hj hk).2 hlt,
    fun j k he => Fin.ext ((two j k).2.1 he), fun j k hlt => (two j k).2.2 hlt,
    fun j => (one j).2.1, fun j hj => (one j).2.2 hj⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  intro hf
  exact (one j).1 (by rw [hf]; exact Bool.false_ne_true)

-- The certificate of a schedule; a job without a first task gets first-task start time `0`.
private def certOf (i : Inst) (σ₁ σ₂ : Fin i.1.length → ℕ) : Cert :=
  (List.ofFn fun j => if (i.1.get j).1 then σ₁ j else 0, List.ofFn σ₂, List.range i.1.length)

private theorem accepts_certOf {i : Inst} (hw : WellFormed i) {σ₁ σ₂ : Fin i.1.length → ℕ}
    (h₁ : ∀ j k, HasFirstTask i j → HasFirstTask i k → σ₁ j = σ₁ k → j = k)
    (h₂ : ∀ j k, HasFirstTask i j → HasFirstTask i k → σ₁ k < σ₁ j →
      σ₁ k + length₁ i k ≤ σ₁ j)
    (h₃ : Function.Injective σ₂) (h₄ : ∀ j k, σ₂ k < σ₂ j → σ₂ k + length₂ i k ≤ σ₂ j)
    (h₅ : ∀ j, σ₂ j + length₂ i j ≤ i.2) (h₆ : ∀ j, HasFirstTask i j → σ₂ j = σ₁ j + length₁ i j) :
    Accepts (i, certOf i σ₁ σ₂) := by
  have hjob (j : ℕ) (hj : j < i.1.length) : job i j = i.1.get ⟨j, hj⟩ :=
    List.getD_eq_getElem _ _ hj
  refine ⟨hw.2, ⟨fun h => ⟨0, List.mem_range.mpr h, rfl⟩,
    fun j hj => ⟨List.mem_range.mp hj, fun h => ⟨j + 1, List.mem_range.mpr h, rfl⟩⟩⟩,
    fun j hj => ?_⟩
  have hj' := List.mem_range.mp hj
  have hgj (f : Fin i.1.length → ℕ) : (List.ofFn f).getD j 0 = f ⟨j, hj'⟩ := by
    simp [List.getD_eq_getElem?_getD, hj']
  simp only [certOf, JobOk, PairOk, hgj, hjob j hj']
  refine ⟨⟨fun hf => ?_, h₅ _, fun hf => by rw [ite_eq_left hf]; exact h₆ _ hf⟩, fun k hk => ?_⟩
  · exact hw.1 _ (List.get_mem _ _) (by simpa using hf)
  have hk' := List.mem_range.mp hk
  have hgk (f : Fin i.1.length → ℕ) : (List.ofFn f).getD k 0 = f ⟨k, hk'⟩ := by
    simp [List.getD_eq_getElem?_getD, hk']
  simp only [hgk, hjob k hk']
  refine ⟨fun hj₁ hk₁ => ?_, fun he => congrArg Fin.val (h₃ he), fun hlt => h₄ _ _ hlt⟩
  rw [ite_eq_left hj₁, ite_eq_left hk₁]
  exact ⟨fun he => congrArg Fin.val (h₁ _ _ hj₁ hk₁ he), fun hlt => h₂ _ _ hj₁ hk₁ hlt⟩

/-! ### The length of the certificate -/

private theorem certOf_length_le {i : Inst} {σ₁ σ₂ : Fin i.1.length → ℕ}
    (hle₁ : ∀ j, HasFirstTask i j → σ₁ j ≤ i.2) (hle₂ : ∀ j, σ₂ j ≤ i.2) :
    (bitEncode (certOf i σ₁ σ₂)).length ≤ 20 * ((bitEncode i).length + 1) ^ 2 := by
  set y := (bitEncode i).length + 1
  have ⟨hn, hD⟩ : i.1.length ≤ y ∧ i.2.size ≤ y := by
    have := PolyRaw.length_le_encode_list i.1
    simp only [y, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega
  have e₁ := list_nat_encode_length_le (List.ofFn fun j => if (i.1.get j).1 then σ₁ j else 0) y
    fun v hv => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      split
      · next hf => exact (Nat.size_le_size (hle₁ j hf)).trans hD
      · simp
  have e₂ := list_nat_encode_length_le (List.ofFn σ₂) y fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact (Nat.size_le_size (hle₂ j)).trans hD
  have e₃ := bounded_nat_list_encode_length_le (List.range i.1.length) y (by simpa using hn)
    fun v hv => (List.mem_range.mp hv).trans_le hn
  rw [List.length_ofFn] at e₁ e₂
  simp only [certOf, PolyRaw.encode_pair, List.length_append, length_delimit]
  have h₁ := Nat.mul_le_mul_right (2 * y + 1) hn
  have hy : 1 ≤ y := Nat.succ_pos _
  nlinarith

/-! ### The verifier -/

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitFlowShopOneTaskJobs_mem_NP :
    twoProcessorNoWaitFlowShopOneTaskJobsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i : Inst =>
      WellFormed i ∧ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_bool
      (polyCanonical_prod cn cn))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod dn dn))) dn)
    (polyCanonical_prod cl (polyCanonical_prod cl cl))
    (polyDecodable_prod dl (polyDecodable_prod dl dl)) ?_ polyAccepts
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, hx]
  · rintro i ⟨hw, σ₁, σ₂, h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨certOf i σ₁ σ₂, decide_eq_true (accepts_certOf hw h₁ h₂ h₃ h₄ h₅ h₆), ?_⟩
    have hle₂ (j) : σ₂ j ≤ i.2 := (Nat.le_add_right _ _).trans (h₅ j)
    have hle₁ (j) (hj : HasFirstTask i j) : σ₁ j ≤ i.2 :=
      (Nat.le_add_right _ _).trans ((h₆ j hj).symm.le.trans (hle₂ j))
    simpa using certOf_length_le hle₁ hle₂

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
