/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NO-WAIT FLOW-SHOP SCHEDULING with a fixed number of processors belongs to NP

This module proves `noWaitFlowShopFixedProcessors_mem_NP` for each fixed `m ≥ 4`.

A certificate is a list of rows `(j, [(σ₀, c₀), …, (σ_{m-1}, c_{m-1})])`, one per job: a tag `j`
and, for each processor `p`, the start time `σ_p` of the job's task on `p` and its completion
time `c_p = σ_p + l(t_p[j])`. The check asks that

* the instance has `m > 0` processors and a positive deadline `D`;
* the rows and the jobs are equally many, and for each job and its row, the job has `m` tasks,
  the row has one pair per task, `σ_p + l(t_p[j]) = c_p ≤ D` for every `p`, and
  `c_p = σ_{p+1}` for every `p + 1 < m` (no waiting);
* the tags of the rows strictly increase, so distinct rows have distinct tags;
* for any two rows with distinct tags and every processor `p`, one task on `p` starts strictly
  before the other and finishes no later than the other starts.

We prove that the check runs in polynomial time on canonical encodings. The verifier from
`mem_NP_of_polyRaw` rejects the pair if either the instance or the certificate fails to decode.
For a well-formed yes-instance, the deadline bounds the times in the witness built from a
feasible schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open MetaMathlibExt BitstringEncoding
open NoWaitFlowShopScheduling

/-- The instance type. -/
private abbrev Inst := NoWaitFlowShopSchedulingInstance

/-- A task of a certificate row: its start and completion times. -/
private abbrev Task := ℕ × ℕ

/-- A certificate row: a tag and one task per processor. -/
private abbrev Row := ℕ × List Task

/-- The certificate: one row per job. -/
private abbrev Certificate := List Row

/-! ### The check on decoded instances -/

/-- A task of length `l` starts at `t.1`, completes at `t.2` and meets the deadline `D`. -/
private def taskOk (D l : ℕ) (t : Task) : Bool :=
  decide (t.1 + l = t.2) && !decide (D < t.2)

/-- A task completes when the next one starts. -/
private def linkOk (t t' : Task) : Bool := decide (t.2 = t'.1)

/-- The local conditions on a job and the tasks of its row. -/
private def localOk (M D : ℕ) (J : List ℕ) (T : List Task) : Bool :=
  decide (J.length = M) &&
    (decide (J.length = T.length) && (J.zip T).all fun p => taskOk D p.1 p.2) &&
    decide (List.IsChain (fun a b => linkOk a b = true) T)

/-- Two tasks on one processor are separated: one starts strictly before the other and finishes
no later than the other starts. -/
private def sepOk (a b : Task) : Bool :=
  (decide (a.1 < b.1) && !decide (b.1 < a.2)) || (decide (b.1 < a.1) && !decide (a.1 < b.2))

/-- Two rows with distinct tags are separated on every processor. -/
private def pairOk (R R' : Row) : Bool :=
  decide (R.1 = R'.1) ||
    (decide (R.2.length = R'.2.length) && (R.2.zip R'.2).all fun p => sepOk p.1 p.2)

/-- The tag of a row is below the tag of the next row. -/
private def incOk (R R' : Row) : Bool := decide (R.1 < R'.1)

/-- The check on a decoded instance and certificate. -/
private def check (m : ℕ) (i : Inst) (W : Certificate) : Bool :=
  decide (i.1 = m) && decide (0 < i.1) && decide (0 < i.2.2) &&
    (decide (i.2.1.length = W.length) &&
      (i.2.1.zip W).all fun p => localOk i.1 i.2.2 p.1 p.2.2) &&
    decide (List.IsChain (fun a b => incOk a b = true) W) &&
    W.all fun R => W.all fun R' => pairOk R R'

/-! ### Soundness and completeness of the check -/

private theorem zip_all_iff {α β : Type} (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) (f : α × β → Bool) :
    (l₁.zip l₂).all f = true ↔ ∀ k (hk : k < l₁.length), f (l₁[k], l₂[k]'(h ▸ hk)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro H k hk
    have hm := H _ (List.getElem_mem (show k < (l₁.zip l₂).length by
      simp only [List.length_zip]; omega))
    rwa [List.getElem_zip] at hm
  · intro H p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    exact H k (by simp only [List.length_zip] at hk; omega)

private theorem disjoint_ico_iff (a b c d : ℕ) :
    Disjoint (Set.Ico a b) (Set.Ico c d) ↔ b ≤ a ∨ d ≤ c ∨ b ≤ c ∨ d ≤ a := by
  constructor
  · intro h
    by_contra hn
    have ht : max a c ∈ Set.Ico a b ∧ max a c ∈ Set.Ico c d := by
      simp only [Set.mem_Ico]
      omega
    exact Set.disjoint_left.mp h ht.1 ht.2
  · intro h
    apply Set.disjoint_left.mpr
    intro t ht hu
    simp only [Set.mem_Ico] at ht hu
    rcases h with h | h | h | h <;> omega

private theorem check_sound {m : ℕ} {i : Inst} {W : Certificate} (h : check m i W = true) :
    WellFormed m i ∧ NoWaitFlowShopSchedulingFeasible i := by
  obtain ⟨M, jobs, D⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hM, hM0⟩, hD⟩, hlen, hloc⟩, hch⟩, hpair⟩ := h
  have hloc' := (zip_all_iff jobs W hlen _).mp (by rw [List.all_eq_true]; exact hloc)
  -- The tags of the rows strictly increase.
  have hch' : List.IsChain (· < ·) (W.map Prod.fst) := by
    rw [List.isChain_map]
    simpa [incOk] using hch
  have hpw := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hch')
  have hidx : ∀ j k (hj : j < jobs.length) (hk : k < jobs.length), j ≠ k →
      (W[j]'(hlen ▸ hj)).1 ≠ (W[k]'(hlen ▸ hk)).1 := by
    intro j k hj hk hjk
    rcases Nat.lt_or_gt_of_ne hjk with hl | hl
    · have := hpw j k (by simp [← hlen, hj]) (by simp [← hlen, hk]) hl
      simp only [List.getElem_map] at this
      omega
    · have := hpw k j (by simp [← hlen, hk]) (by simp [← hlen, hj]) hl
      simp only [List.getElem_map] at this
      omega
  -- The local facts of each job.
  have hJ : ∀ j (hj : j < jobs.length), jobs[j].length = M ∧
      (W[j]'(hlen ▸ hj)).2.length = M ∧
      (∀ p (hp : p < M), (W[j]'(hlen ▸ hj)).2[p]!.1 + jobs[j][p]! =
        (W[j]'(hlen ▸ hj)).2[p]!.2 ∧ (W[j]'(hlen ▸ hj)).2[p]!.2 ≤ D) ∧
      (∀ p, p + 1 < M → (W[j]'(hlen ▸ hj)).2[p]!.2 = (W[j]'(hlen ▸ hj)).2[p + 1]!.1) := by
    intro j hj
    have hl := hloc' j hj
    simp only [localOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨hJM, hTl, hz⟩, hc⟩ := hl
    have hz' := (zip_all_iff _ _ hTl _).mp hz
    refine ⟨hJM, by omega, ?_, ?_⟩
    · intro p hp
      have := hz' p (by omega)
      simp only [taskOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at this
      rw [getElem!_pos _ p (by omega), getElem!_pos _ p (by omega)]
      omega
    · intro p hp
      have := List.isChain_iff_getElem.mp hc p (by omega)
      simp only [linkOk, decide_eq_true_eq] at this
      rw [getElem!_pos _ p (by omega), getElem!_pos _ (p + 1) (by omega)]
      exact this
  have hpr : ∀ j k (hj : j < jobs.length) (hk : k < jobs.length), j ≠ k → ∀ p, p < M →
      sepOk ((W[j]'(hlen ▸ hj)).2[p]!) ((W[k]'(hlen ▸ hk)).2[p]!) = true := by
    intro j k hj hk hjk p hp
    have hq := hpair _ (List.getElem_mem (hlen ▸ hj)) _ (List.getElem_mem (hlen ▸ hk))
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
    rcases hq with hq | ⟨hql, hq⟩
    · exact absurd hq (hidx j k hj hk hjk)
    · have := (zip_all_iff _ _ hql _).mp hq p (by rw [(hJ j hj).2.1]; exact hp)
      rw [getElem!_pos _ p (by rw [(hJ j hj).2.1]; exact hp),
        getElem!_pos _ p (by rw [(hJ k hk).2.1]; exact hp)]
      exact this
  refine ⟨⟨⟨hM0, fun job hjob => ?_, hD⟩, hM⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hjob
    exact (hJ j hj).1
  -- The schedule read off the certificate.
  let σ : Fin M → Fin jobs.length → ℕ := fun p j => (W[j.1]'(hlen ▸ j.2)).2[p.1]!.1
  let c : Fin M → Fin jobs.length → ℕ := fun p j => (W[j.1]'(hlen ▸ j.2)).2[p.1]!.2
  have hl : ∀ p j, taskLength (M, jobs, D) p j = jobs[j.1][p.1]! := by
    intro p j
    have hpj : p.1 < jobs[j.1].length := by rw [(hJ j.1 j.2).1]; exact p.2
    change jobs[j.1].getD p 0 = _
    rw [getElem!_pos jobs[j.1] p.1 hpj]
    exact List.getD_eq_getElem _ _ hpj
  have hsc : ∀ p j, σ p j + taskLength (M, jobs, D) p j = c p j ∧ c p j ≤ D := by
    intro p j
    rw [hl]
    exact (hJ j.1 j.2).2.2.1 p.1 p.2
  have hlink : ∀ j (p q : Fin M), q.1 = p.1 + 1 → c p j = σ q j := by
    intro j p q hq
    have := (hJ j.1 j.2).2.2.2 p.1 (by omega)
    simp only [c, σ, hq]
    exact this
  have hmono : ∀ j (p q : Fin M), p.1 < q.1 → c p j ≤ σ q j := by
    intro j p
    suffices H : ∀ d (q : Fin M), q.1 = p.1 + 1 + d → c p j ≤ σ q j by
      intro q hq
      exact H (q.1 - p.1 - 1) q (by omega)
    intro d
    induction d with
    | zero => intro q hq; exact (hlink j p q hq).le
    | succ d ih =>
      intro q hq
      have h1 := ih ⟨q.1 - 1, by omega⟩ (by simp only; omega)
      have h2 := hlink j ⟨q.1 - 1, by omega⟩ q (by simp only; omega)
      have h3 := hsc ⟨q.1 - 1, by omega⟩ j
      omega
  have hsep : ∀ (p : Fin M) (j k : Fin jobs.length), j ≠ k →
      (σ p j < σ p k ∧ c p j ≤ σ p k) ∨ (σ p k < σ p j ∧ c p k ≤ σ p j) := by
    intro p j k hjk
    have := hpr j.1 k.1 j.2 k.2 (fun e => hjk (Fin.ext e)) p.1 p.2
    simp only [sepOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    simp only [σ, c]
    omega
  refine ⟨σ, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p j k hjk
    by_contra hne
    have := hsep p j k hne
    omega
  · intro p j k hlt
    rw [(hsc p k).1]
    by_cases hjk : j = k
    · subst hjk
      omega
    · have := hsep p j k hjk
      omega
  · intro j p q hpq
    rw [disjoint_ico_iff, (hsc p j).1, (hsc q j).1]
    rcases Nat.lt_or_gt_of_ne (fun e => hpq (Fin.ext e)) with h | h
    · have := hmono j p q h
      omega
    · have := hmono j q p h
      omega
  · intro p j
    rw [(hsc p j).1]
    exact (hsc p j).2
  · intro j p q hq
    rw [(hsc p j).1, hlink j p q hq]
  · intro j p q hq
    rw [(hsc p j).1, hlink j p q hq]

/-- The certificate of a schedule `σ`. -/
private def certOf (i : Inst) (σ : Fin i.1 → Fin i.2.1.length → ℕ) : Certificate :=
  List.ofFn fun j => ((j : ℕ), List.ofFn fun p => (σ p j, σ p j + taskLength i p j))

private theorem check_complete {m : ℕ} {i : Inst} (hw : WellFormed m i)
    {σ : Fin i.1 → Fin i.2.1.length → ℕ} (hf : IsFlowShopSchedule i σ)
    (hn : ∀ j p q, q.1 = p.1 + 1 → σ q j = σ p j + taskLength i p j) :
    check m i (certOf i σ) = true := by
  obtain ⟨⟨hM0, hJ, hD⟩, hM⟩ := hw
  obtain ⟨⟨hinj, hsep, -, hdl⟩, -⟩ := hf
  have hlen : i.2.1.length = (certOf i σ).length := by simp [certOf]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hM, hM0⟩, hD⟩, hlen, ?_⟩, ?_⟩, ?_⟩
  · rw [← List.all_eq_true, zip_all_iff _ _ hlen]
    intro j hj
    have hjl : i.2.1[j].length = i.1 := hJ _ (List.getElem_mem hj)
    have hl : ∀ (p : Fin i.1), taskLength i p ⟨j, hj⟩ =
        i.2.1[j][p.1]'(by rw [hjl]; exact p.2) := by
      intro p
      change i.2.1[j].getD p 0 = _
      exact List.getD_eq_getElem _ _ (by rw [hjl]; exact p.2)
    simp only [certOf, List.getElem_ofFn, localOk, Bool.and_eq_true, decide_eq_true_eq,
      List.length_ofFn]
    refine ⟨⟨hjl, hjl, ?_⟩, ?_⟩
    · rw [zip_all_iff _ _ (by simp [hjl])]
      intro p hp
      simp only [List.getElem_ofFn, taskOk, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      have := hdl ⟨p, by omega⟩ ⟨j, hj⟩
      rw [hl ⟨p, by omega⟩] at this ⊢
      exact ⟨rfl, by omega⟩
    · rw [List.isChain_iff_getElem]
      intro p hp
      simp only [List.length_ofFn] at hp
      simp only [List.getElem_ofFn, linkOk, decide_eq_true_eq]
      exact (hn ⟨j, hj⟩ ⟨p, by omega⟩ ⟨p + 1, hp⟩ rfl).symm
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp only [certOf, List.length_ofFn] at hj
    simp [certOf, incOk]
  · intro R hR R' hR'
    simp only [certOf, List.mem_ofFn] at hR hR'
    obtain ⟨j, rfl⟩ := hR
    obtain ⟨k, rfl⟩ := hR'
    by_cases hjk : j = k
    · simp [pairOk, hjk]
    · simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.length_ofFn]
      right
      refine ⟨trivial, ?_⟩
      rw [zip_all_iff _ _ (by simp)]
      intro p hp
      simp only [List.length_ofFn] at hp
      simp only [List.getElem_ofFn, sepOk, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      have h1 := hinj ⟨p, hp⟩
      have hne : σ ⟨p, hp⟩ j ≠ σ ⟨p, hp⟩ k := fun e => hjk (h1 e)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hsep ⟨p, hp⟩ k j h
        omega
      · have := hsep ⟨p, hp⟩ j k h
        omega

/-! ### Polynomial time and the size of the witness constructed from a schedule -/

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail

private theorem polyCheck (m : ℕ) : PolyRaw (fun p : Inst × Certificate => check m p.1 p.2) := by
  have chain {α : Type} (r : α → α → Bool) (l : List α) :
      decide (l.IsChain (fun a b => r a b = true)) =
        (l.dropLast.zip l.tail).all (fun p => r p.1 p.2) := by
    rw [Bool.eq_iff_iff]
    simp [List.isChain_iff_forall₂, List.forall₂_iff_zip, Prod.forall]
  simp only [check, localOk, taskOk, pairOk, sepOk, chain linkOk, chain incOk]
  simp only [linkOk, incOk, List.dropLast_eq_take]
  fun_prop

/-- At the canonical encoding length of a well-formed instance with `m ≥ 4` processors, this
polynomial bounds the encoded length of `certOf` for any start times meeting the deadline. -/
private noncomputable def certBound (m : ℕ) : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C m * (13 * Polynomial.X + 7))

private theorem length_certOf_le {m : ℕ} (hm : 4 ≤ m) {i : Inst} (hw : WellFormed m i)
    {σ : Fin i.1 → Fin i.2.1.length → ℕ} (hd : ∀ p j, σ p j + taskLength i p j ≤ i.2.2) :
    (bitEncode (certOf i σ)).length ≤ (certBound m).eval (bitEncode i).length := by
  set X := (bitEncode i).length
  have hrest := PolyRaw.length_encode_snd_le i
  have hn : i.2.1.length ≤ X := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans hrest)
  have hD : (bitEncode i.2.2).length ≤ X := (PolyRaw.length_encode_snd_le i.2).trans hrest
  have hrow : ∀ R ∈ certOf i σ, (bitEncode R).length ≤ 2 * X + 1 + m * (2 * (3 * X + 1) + 1) := by
    intro R hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
    rw [PolyRaw.length_encode_prod, ← hw.2]
    refine Nat.add_le_add ?_ ?_
    · simp only [BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.size_le.mpr ((j.isLt.trans_le hn).trans Nat.lt_two_pow_self))) 1
    · refine (PolyRaw.length_encode_list_le _ (3 * X + 1) ?_).trans (by simp)
      intro t ht
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
      simp only [PolyRaw.length_encode_prod]
      have hc := (PolyRaw.length_encode_nat_mono (hd p j)).trans hD
      have hs := (PolyRaw.length_encode_nat_mono (Nat.le_add_right (σ p j) _)).trans hc
      omega
  have hlen := PolyRaw.length_encode_list_le _ _ hrow
  rw [show (certOf i σ).length = i.2.1.length by simp [certOf]] at hlen
  simp only [certBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_ofNat]
  refine hlen.trans (Nat.mul_le_mul hn ?_)
  -- Charge the row tag and its delimiter to the four or more tasks in the row.
  calc
    _ = 4 * X + 3 + m * (12 * X + 6) := by ring
    _ ≤ m * (X + 1) + m * (12 * X + 6) := by
      have := Nat.mul_le_mul_right (X + 1) hm
      omega
    _ = m * (13 * X + 7) := by ring

end Helpers

/-- **NO-WAIT FLOW-SHOP SCHEDULING belongs to NP for every fixed number `m ≥ 4` of processors.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem noWaitFlowShopFixedProcessors_mem_NP (m : ℕ) (hm : 4 ≤ m) :
    noWaitFlowShopFixedProcessorsDec m ∈ Cslib.Complexity.NP
    := by
  classical
  refine mem_NP_of_polyRaw
    (P := fun i : Inst => WellFormed m i ∧
      NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
    ?_ (polyCheck m) (fun _ _ => check_sound) (certBound m) ?_
  · intro x
    cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := Inst) x <;>
      simp [noWaitFlowShopFixedProcessorsDec, hx]
  · rintro i ⟨hw, σ, hf, hn⟩
    exact ⟨certOf i σ, check_complete hw hf hn, length_certOf_le hm hw hf.1.2.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
