/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# PARALLEL MACHINES WITH DEADLINES belongs to NP

This module proves `parallelMachinesDeadlines_mem_NP`. A certificate for an instance with jobs
`(p₁, d₁), …, (pₙ, dₙ)` and `m` machines is a list of records `(k, μ, s, e)`, and the check
accepts it when all of the following hold.

* There are as many records as jobs.
* The record `(k, μ, s, e)` of job `(p, d)`, in the order of the jobs, has `μ < m`, `s + p = e`
  and `e ≤ d`.
* The tags `k` of the records are pairwise distinct.
* Every two records `(k, μ, s, e)` and `(k', μ', s', e')`, a record with itself included, have
  `k = k'`, `μ ≠ μ'`, `e ≤ s'` or `e' ≤ s`.

`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding and rejection of
undecodable inputs. For a feasible instance with canonical encoding `x`, `certificateOf` applied
to a feasible schedule gives a passing certificate of at most `11 (|x| + 1)²` bits.

The layout of the decoded check with `check_sound` and `check_complete` follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and `length_certificateOf_le`
follows its `length_certificateOf_le_of_decode`, now using `PolyRaw.length_encode_list_le`.

The original bit-string proof followed `conjunctiveBooleanQuery_mem_NP`. It copied that module's
`size_decodeNat_le` and adapted its `length_encode_pairs_le`, `verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right` and `polyVerify`. It also copied
`countCheck_frames` from `CSLibExt.Complexity.NPComplete.KAnonymityMemNP` and adapted the second
half of its `canon_iff` for the tag count and its `guardSS`, `guard`, `guard_iff` and `polyGuard`
for addition. The shared verifier and `PolyRaw` rules replace these bit-string helpers.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- A record of the certificate: the tag `k`, the machine `μ`, the start time `s` and the
completion time `e` of a job. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one record per job. -/
private abbrev Certificate := List Rec

/-- The record `r` of a job `(p, d)` on `m` machines: `μ < m`, `s + p = e` and `e ≤ d`. -/
private def recOk (m : ℕ) (job : ℕ × ℕ) (r : Rec) : Bool :=
  decide (r.2.1 < m) && decide (r.2.2.1 + job.1 = r.2.2.2) && decide (r.2.2.2 ≤ job.2)

/-- Two records have the same tag, different machines, or do not overlap. -/
private def apart (r r' : Rec) : Bool :=
  decide (r.1 = r'.1) || !decide (r.2.1 = r'.2.1) || decide (r.2.2.2 ≤ r'.2.2.1) ||
    decide (r'.2.2.2 ≤ r.2.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ParallelMachinesDeadlinesInstance) (T : Certificate) : Bool :=
  (decide (i.1.length = T.length) && (i.1.zip T).all fun p => recOk i.2 p.1 p.2) &&
    decide (T.map Prod.fst).Nodup && T.all fun r => T.all (apart r)

/-- **Soundness.** A passing certificate gives a feasible schedule. -/
private theorem check_sound {i : ParallelMachinesDeadlinesInstance} {T : Certificate}
    (h : check i T = true) : ParallelMachinesDeadlinesFeasible i := by
  obtain ⟨jobs, m⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hrec⟩, hnd⟩, hap⟩ := h
  -- The record of job `j`.
  have hrec' : ∀ j (hj : j < T.length), T[j].2.1 < m ∧
      T[j].2.2.1 + (jobs.getD j (0, 0)).1 = T[j].2.2.2 ∧
      T[j].2.2.2 ≤ (jobs.getD j (0, 0)).2 := by
    intro j hj
    have hj' : j < jobs.length := hlen ▸ hj
    have hz : j < (jobs.zip T).length := by simp [hj, hj']
    have := hrec _ (List.getElem_mem hz)
    simp only [List.getElem_zip, recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [List.getD_eq_getElem _ _ hj']
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hgetD (f : Rec → ℕ) {j : ℕ} (hj : j < T.length) : (T.map f).getD j 0 = f T[j] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  unfold ParallelMachinesDeadlinesFeasible
  dsimp only
  refine ⟨T.map fun r => r.2.2.1, by simp [hlen], T.map fun r => r.2.1, by simp [hlen],
    fun j hj => ?_, fun j hj => ?_, fun a ha b hb hab hμ => ?_⟩
  · rw [hgetD _ (hlen ▸ hj)]
    exact (hrec' j (hlen ▸ hj)).1
  · rw [hgetD _ (hlen ▸ hj)]
    have := hrec' j (hlen ▸ hj)
    omega
  · have haT : a < T.length := hlen ▸ ha
    have hbT : b < T.length := hlen ▸ hb
    rw [hgetD _ haT, hgetD _ hbT] at hμ
    rw [hgetD _ haT, hgetD _ hbT]
    have hk : T[a].1 ≠ T[b].1 := fun he => by
      have := (hnd.getElem_inj_iff (hi := by simpa using haT) (hj := by simpa using hbT)).mp
        (by simpa using he)
      omega
    have h₁ := hap _ (List.getElem_mem haT) _ (List.getElem_mem hbT)
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h₁
    have ra := hrec' a haT
    have rb := hrec' b hbT
    rcases h₁ with ((h₁ | h₁) | h₁) | h₁
    · exact absurd h₁ hk
    · exact absurd hμ h₁
    · left; omega
    · right; omega

/-- The certificate of a schedule: the record of job `j` has the tag `j`, the machine and start
time of job `j`, and its completion time. -/
private def certificateOf (jobs : List (ℕ × ℕ)) (start machine : List ℕ) : Certificate :=
  List.ofFn fun j : Fin jobs.length =>
    (j, machine.getD j 0, start.getD j 0, start.getD j 0 + (jobs.getD j (0, 0)).1)

private theorem length_certificateOf (jobs : List (ℕ × ℕ)) (start machine : List ℕ) :
    (certificateOf jobs start machine).length = jobs.length := by
  simp [certificateOf]

/-- **Completeness.** A feasible schedule passes its certificate. -/
private theorem check_complete {jobs : List (ℕ × ℕ)} {m : ℕ} {start machine : List ℕ}
    (hm : ∀ j < jobs.length, machine.getD j 0 < m)
    (hd : ∀ j < jobs.length, start.getD j 0 + (jobs.getD j (0, 0)).1 ≤ (jobs.getD j (0, 0)).2)
    (hdisj : ∀ a < jobs.length, ∀ b < jobs.length, a < b → machine.getD a 0 = machine.getD b 0 →
      start.getD a 0 + (jobs.getD a (0, 0)).1 ≤ start.getD b 0 ∨
        start.getD b 0 + (jobs.getD b (0, 0)).1 ≤ start.getD a 0) :
    check (jobs, m) (certificateOf jobs start machine) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨(length_certificateOf jobs start machine).symm, fun p hp => ?_⟩, ?_⟩,
    fun r hr r' hr' => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk₁ : k < jobs.length := by simp [length_certificateOf] at hk; omega
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, recOk, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [← List.getD_eq_getElem _ (0, 0) hk₁]
    exact ⟨⟨hm k hk₁, rfl⟩, hd k hk₁⟩
  · rw [certificateOf, List.map_ofFn]
    exact List.nodup_ofFn.mpr fun a b h => Fin.ext (by simpa using h)
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hr'
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases hab : (a : ℕ) = b
    · exact Or.inl (Or.inl (Or.inl hab))
    by_cases hμ : machine.getD a 0 = machine.getD b 0
    · rcases Nat.lt_or_gt_of_ne hab with h | h
      · rcases hdisj a a.2 b b.2 h hμ with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · rcases hdisj b b.2 a a.2 h hμ.symm with h' | h'
        · exact Or.inr h'
        · exact Or.inl (Or.inr h')
    · exact Or.inl (Or.inl (Or.inr hμ))

/-! ### The verifier and the size of the constructed witness -/

attribute [local fun_prop] PolyRaw.le

/-- The Boolean check on a decoded instance and list of schedule records is raw polynomial-time. -/
private theorem polyCheck :
    PolyRaw (fun z : ParallelMachinesDeadlinesInstance × Certificate => check z.1 z.2) := by
  have hzip : PolyRaw (fun z : ParallelMachinesDeadlinesInstance × Certificate => z.1.1.zip z.2) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.fst_comp PolyRaw.fst) PolyRaw.snd) PolyRaw.zip
  unfold check recOk apart
  simp only [← List.dedup_eq_self]
  fun_prop

/-- If each job's machine number is below the machine count and each job finishes by its
deadline, the certificate constructed by `certificateOf` has encoded length at most `11 (n + 1)²`,
where `n` is the length of the canonical instance encoding. Missing start times and machine
numbers default to zero. -/
private theorem length_certificateOf_le {i : ParallelMachinesDeadlinesInstance}
    {start machine : List ℕ} (hm : ∀ j < i.1.length, machine.getD j 0 < i.2)
    (hd : ∀ j < i.1.length,
      start.getD j 0 + (i.1.getD j (0, 0)).1 ≤ (i.1.getD j (0, 0)).2) :
    (bitEncode (certificateOf i.1 start machine)).length ≤ 11 * ((bitEncode i).length + 1) ^ 2 := by
  have hn := PolyRaw.length_le_encode_list i.1
  have hrec : ∀ r ∈ certificateOf i.1 start machine,
      (bitEncode r).length ≤ 5 * ((bitEncode i).length + 1) := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hk : (j : ℕ).size ≤ (bitEncode i.1).length :=
      Nat.size_le.mpr ((j.2.trans_le hn).trans Nat.lt_two_pow_self)
    have hμ := Nat.size_le_size (hm j j.2).le
    have hdj : (i.1.getD j (0, 0)).2.size ≤ (bitEncode i.1).length := by
      rw [List.getD_eq_getElem _ _ j.2, ← BinaryNatEncoding.length_bitEncode]
      exact (PolyRaw.length_encode_snd_le _).trans
        (PolyRaw.length_encode_mem_le (List.getElem_mem _))
    have he := Nat.size_le_size (hd j j.2)
    have hs := Nat.size_le_size ((Nat.le_add_right _ _).trans (hd j j.2))
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have h := PolyRaw.length_encode_list_le _ _ hrec
  rw [length_certificateOf] at h
  refine h.trans ((Nat.mul_le_mul (hn.trans (PolyRaw.length_encode_fst_le i)) le_rfl).trans ?_)
  nlinarith

/-- **PARALLEL MACHINES WITH DEADLINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem parallelMachinesDeadlines_mem_NP :
    parallelMachinesDeadlinesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := ParallelMachinesDeadlinesFeasible)
    (polyCanonical_prod (polyCanonical_list cp) cn) (polyDecodable_prod (polyDecodable_list dp) dn)
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp)))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 11 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := ParallelMachinesDeadlinesInstance) x <;>
      simp [parallelMachinesDeadlinesDec, hx]
  · rintro i ⟨start, -, machine, -, hm, hd, hdisj⟩
    refine ⟨certificateOf i.1 start machine, check_complete hm hd hdisj, ?_⟩
    simpa using length_certificateOf_le (i := i) hm hd

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
