/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MPM flow shop with precedence constraints and total completion time belongs to NP

`multipurposeFlowShopPrecedenceTotalCompletionTime_mem_NP`: `FMPM|prec; p_ij = 1|ΣC_i` belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (Prec IsPrecedenceSchedule completionTime)

private abbrev Instance := MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance

/-! ### The checks -/

-- The entry of a table at job `j` and stage `s`, or `0` when missing.
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ :=
  ((T.getD j []).getD s 0 : ℕ)

-- The list `l` contains exactly the numbers below `n`, in any order and with repetitions.
private def Enumerates (n : ℕ) (l : List ℕ) : Prop :=
  (0 < n → 0 ∈ l) ∧ ∀ s ∈ l, s < n ∧ (s + 1 < n → s + 1 ∈ l)

private theorem Enumerates.mem_iff {n : ℕ} {l : List ℕ} (h : Enumerates n l) (s : ℕ) :
    s ∈ l ↔ s < n :=
  ⟨fun hs => (h.2 s hs).1, Nat.rec (motive := fun k => k < n → k ∈ l) h.1
    (fun k ih hk => (h.2 k (ih (Nat.lt_of_succ_lt hk))).2 hk) s⟩

-- The certificate: the stage count `r`, the job count `n`, the job indices, the stage indices,
-- the start times and the machines by job and stage, the completion times and their running sums.
private abbrev Cert := ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ

private abbrev Data := Instance × Cert

-- The checks on an instance `(m, μ, jobs, prs, K)` and a certificate `(r, n, js, ss, S, A, C, R)`.
private def Accepts (m : ℕ) (μ jobs : List (List ℕ)) (prs : List (ℕ × ℕ)) (K r n : ℕ)
    (js ss : List ℕ)
    (S A : List (List ℕ)) (C R : List ℕ) : Prop :=
  μ.length = r ∧ 0 < r ∧ jobs.length = n ∧ Enumerates r ss ∧ Enumerates n js ∧
  (∀ M ∈ μ, 0 < M.length ∧ ∀ k ∈ M, k < m) ∧
  (∀ s ∈ ss, ∀ t ∈ ss, (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) →
    (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t) ∧
  (∀ job ∈ jobs, job.length = r ∧ ∀ p ∈ job, p = 1) ∧
  (∀ q ∈ prs, q.1 < n ∧ q.2 < n ∧ q.1 ≠ q.2) ∧
  (∀ q ∈ prs, ∀ q' ∈ prs, q.2 = q'.1 → ∃ q'' ∈ prs, q''.1 = q.1 ∧ q''.2 = q'.2) ∧
  (∀ j ∈ js, ∀ s ∈ ss, entry A j s ∈ μ.getD s [] ∧ entry S j s < C.getD j 0 ∧
    (s + 1 < r → entry S j s < entry S j (s + 1)) ∧
    ∀ j' ∈ js, ∀ s' ∈ ss, entry A j s = entry A j' s' →
      (j = j' ∧ s = s') ∨ entry S j s ≠ entry S j' s') ∧
  (∀ q ∈ prs, ∀ s ∈ ss, C.getD q.1 0 ≤ entry S q.2 s) ∧
  R.getD 0 0 = 0 ∧ (∀ j ∈ js, R.getD (j + 1) 0 = R.getD j 0 + C.getD j 0) ∧ R.getD n 0 ≤ K

private def accepts (z : Data) : Prop :=
  Accepts z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
    z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2

private instance instDecidableAccepts (z : Data) : Decidable (accepts z) := by
  unfold accepts Accepts Enumerates
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private def verifier (z : Data) : Bool := decide (accepts z)

attribute [local fun_prop] PolyRaw.le

private theorem verifier_polyRaw : PolyRaw verifier := by
  unfold verifier instDecidableAccepts accepts Accepts Enumerates
  -- Match the two decisions in `instDecidableAnd` instead of synthesizing them again.
  have splitAnd (p q : Prop) [Decidable p] [Decidable q] :
      decide (p ∧ q) = (decide p && decide q) := Bool.decide_and p q
  simp only [↓splitAnd, ↓Bool.decide_or, ↓List.decide_forall_mem, ↓List.decide_exists_mem,
    ↓decide_implies, dite_eq_ite, Bool.ite_true_right, ne_eq, decide_not]
  unfold entry
  fun_prop

/-! ### Reading a schedule from a certificate and conversely -/

-- Running sums that start at `0` and add one completion time per job end at the total.
private theorem running_total {C R js : List ℕ} {n : ℕ} (hjs : Enumerates n js)
    (h0 : R.getD 0 0 = 0) (hs : ∀ j ∈ js, R.getD (j + 1) 0 = R.getD j 0 + C.getD j 0) :
    R.getD n 0 = ∑ j : Fin n, C.getD j 0 := by
  have h : ∀ t ≤ n, R.getD t 0 = ∑ j ∈ Finset.range t, C.getD j 0 := by
    intro t ht
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      rw [hs t ((hjs.mem_iff t).2 (by omega)), ih (by omega), Finset.sum_range_succ]
  rw [h n le_rfl, Fin.sum_univ_eq_sum_range (fun j => C.getD j 0)]

private theorem sound {m : ℕ} {μ jobs : List (List ℕ)} {prs : List (ℕ × ℕ)} {K r n : ℕ}
    {js ss : List ℕ} {S A : List (List ℕ)} {C R : List ℕ}
    (h : Accepts m μ jobs prs K r n js ss S A C R) :
    WellFormed (m, μ, jobs, prs, K) ∧
      MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible (m, μ, jobs, prs, K) := by
  obtain ⟨rfl, hr, rfl, hss, hjs, hM, hinj, hjob, hpr, htr, hsch, hord, hR0, hRs, hRK⟩ := h
  have inS (s : Fin μ.length) : (s : ℕ) ∈ ss := (hss.mem_iff _).2 s.isLt
  have inJ (j : Fin jobs.length) : (j : ℕ) ∈ js := (hjs.mem_iff _).2 j.isLt
  have getμ (s : Fin μ.length) : μ.getD s [] = μ.get s := List.getD_eq_getElem _ _ s.isLt
  have wf : WellFormed (m, μ, jobs, prs, K) := by
    refine ⟨⟨List.ne_nil_of_length_pos hr, fun M hm => (hM M hm).2, ?_⟩,
      fun M hm => List.ne_nil_of_length_pos (hM M hm).1, hjob,
      fun q hq => ⟨(hpr q hq).1, (hpr q hq).2.1⟩, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro s t he
      have hs : (s : ℕ) < μ.length := by simpa using s.isLt
      have ht : (t : ℕ) < μ.length := by simpa using t.isLt
      simp only [List.getElem_map] at he
      have hst (k : ℕ) : k ∈ μ[(s : ℕ)] ↔ k ∈ μ[(t : ℕ)] := by
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp he k
      apply Fin.ext
      apply hinj _ ((hss.mem_iff _).2 hs) _ ((hss.mem_iff _).2 ht)
      · intro k hk
        rw [List.getD_eq_getElem _ _ hs] at hk
        rw [List.getD_eq_getElem _ _ ht]
        exact (hst k).mp hk
      · intro k hk
        rw [List.getD_eq_getElem _ _ ht] at hk
        rw [List.getD_eq_getElem _ _ hs]
        exact (hst k).mpr hk
    · exact
        { irrefl := fun a ha => (hpr _ ha).2.2 rfl
          trans := fun a b c hab hbc => by
            obtain ⟨q, hq, h₁, h₂⟩ := htr _ hab _ hbc rfl
            change ((a : ℕ), (c : ℕ)) ∈ prs
            rw [← show q = ((a : ℕ), (c : ℕ)) from Prod.ext h₁ h₂]
            exact hq }
  refine ⟨wf, fun j s => entry S j s, fun j s => ⟨entry A j s, (hM _ (List.get_mem μ s)).2 _
    (getμ s ▸ (hsch _ (inJ j) _ (inS s)).1)⟩, ⟨⟨fun j s => getμ s ▸ (hsch _ (inJ j) _ (inS s)).1,
    fun j s hs => (hsch _ (inJ j) _ (inS s)).2.2.1 hs, fun j s j' s' hne he => ?_⟩,
    fun j k hjk s => ?_⟩, ?_⟩
  · have hS := ((hsch _ (inJ j) _ (inS s)).2.2.2 _ (inJ j') _ (inS s')
      (congrArg Fin.val he)).resolve_left fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hS
  · exact (Finset.sup_le fun t _ => (hsch _ (inJ j) _ (inS t)).2.1).trans (hord _ hjk s (inS s))
  · calc ∑ j, completionTime (fun _ _ => 1) (fun j s => entry S j s) j
        ≤ ∑ j : Fin jobs.length, C.getD j 0 :=
          Finset.sum_le_sum fun j _ => Finset.sup_le fun t _ => (hsch _ (inJ j) _ (inS t)).2.1
      _ = R.getD jobs.length 0 := (running_total hjs hR0 hRs).symm
      _ ≤ K := hRK

private def tab {n r : ℕ} (f : Fin n → Fin r → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun s => f j s

-- Reading the table of `f` at numbers `j < n` and `s < r`.
private theorem entry_tab {n r : ℕ} (f : Fin n → Fin r → ℕ) {j s : ℕ} (hj : j < n) (hs : s < r) :
    entry (tab f) j s = f ⟨j, hj⟩ ⟨s, hs⟩ := by
  simp only [entry, tab, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, hs, dite_true,
    Option.getD_some]

-- The completion times of a schedule, and their running sums.
private def totals {n r : ℕ} (σ : Fin n → Fin r → ℕ) : List ℕ :=
  List.ofFn fun j => completionTime (fun _ _ => 1) σ j

private def runs (C : List ℕ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun t => ∑ j ∈ Finset.range t, C.getD j 0

private theorem runs_getD (C : List ℕ) {n t : ℕ} (ht : t ≤ n) :
    (runs C n).getD t 0 = ∑ j ∈ Finset.range t, C.getD j 0 := by
  rw [runs, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem totals_getD {n r : ℕ} (σ : Fin n → Fin r → ℕ) {j : ℕ} (hj : j < n) :
    (totals σ).getD j 0 = completionTime (fun _ _ => 1) σ ⟨j, hj⟩ := by
  simp only [totals, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true,
    Option.getD_some]

private theorem complete {m : ℕ} {μ jobs : List (List ℕ)} {prs : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (m, μ, jobs, prs, K)) {σ : Fin jobs.length → Fin μ.length → ℕ}
    {a : Fin jobs.length → Fin μ.length → Fin m} (hs : IsPrecedenceSchedule m μ prs σ a)
    (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ K) :
    Accepts m μ jobs prs K μ.length jobs.length (List.range jobs.length) (List.range μ.length)
      (tab σ) (tab fun j s => (a j s : ℕ)) (totals σ) (runs (totals σ) jobs.length) := by
  obtain ⟨⟨hne, hk, hnd⟩, hM, hjob, hlt, hso⟩ := hw
  obtain ⟨⟨hmem, hstep, hdis⟩, hprec⟩ := hs
  have enum (n : ℕ) : Enumerates n (List.range n) :=
    ⟨fun h => List.mem_range.2 h, fun s hs => ⟨List.mem_range.1 hs, fun h => List.mem_range.2 h⟩⟩
  have le_sup (j : Fin jobs.length) (s : Fin μ.length) :
      σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  have getμ (s : Fin μ.length) : μ.getD s [] = μ.get s := List.getD_eq_getElem _ _ s.isLt
  refine ⟨rfl, List.length_pos_iff.2 hne, rfl, enum _, enum _,
    fun M hM' => ⟨List.length_pos_iff.2 (hM M hM'), hk M hM'⟩, ?_, hjob, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht h₁ h₂
    have hs' := List.mem_range.1 hs
    have ht' := List.mem_range.1 ht
    rw [List.getD_eq_getElem _ _ hs', List.getD_eq_getElem _ _ ht'] at h₁ h₂
    have he : (μ.map List.toFinset)[s]'(by simpa using hs') =
        (μ.map List.toFinset)[t]'(by simpa using ht') := by
      simp only [List.getElem_map]
      ext k
      simp only [List.mem_toFinset]
      exact ⟨h₁ k, h₂ k⟩
    exact (hnd.getElem_inj_iff).1 he
  · intro q hq
    refine ⟨(hlt q hq).1, (hlt q hq).2, fun e => ?_⟩
    have h := hso.irrefl ⟨q.1, (hlt q hq).1⟩
    refine h (show ((q.1, q.1) : ℕ × ℕ) ∈ prs from ?_)
    rw [show ((q.1, q.1) : ℕ × ℕ) = q from Prod.ext rfl e]
    exact hq
  · intro q hq q' hq' e
    have h := hso.trans ⟨q.1, (hlt q hq).1⟩ ⟨q.2, (hlt q hq).2⟩ ⟨q'.2, (hlt q' hq').2⟩
      (by simpa [Prec] using hq) (by simpa [Prec, e] using hq')
    exact ⟨(q.1, q'.2), by simpa [Prec] using h, rfl, rfl⟩
  · intro j hj s hs
    have hj' := List.mem_range.1 hj
    have hs' := List.mem_range.1 hs
    have ej := entry_tab σ hj' hs'
    have ea := entry_tab (fun j s => (a j s : ℕ)) hj' hs'
    refine ⟨?_, ?_, fun h => ?_, fun j' hj'' s' hs'' he => ?_⟩
    · rw [ea, getμ ⟨s, hs'⟩]
      exact hmem _ _
    · rw [ej, totals_getD σ hj']
      exact le_sup _ _
    · rw [ej, entry_tab σ hj' h]
      exact hstep ⟨j, hj'⟩ ⟨s, hs'⟩ h
    · have hj₂ := List.mem_range.1 hj''
      have hs₂ := List.mem_range.1 hs''
      rw [ea, entry_tab (fun j s => (a j s : ℕ)) hj₂ hs₂] at he
      by_cases hc : j = j' ∧ s = s'
      · exact .inl hc
      · right
        rw [ej, entry_tab σ hj₂ hs₂]
        have hd := hdis ⟨j, hj'⟩ ⟨s, hs'⟩ ⟨j', hj₂⟩ ⟨s', hs₂⟩
          (fun e => hc ⟨congrArg (fun x => (x.1 : ℕ)) e, congrArg (fun x => (x.2 : ℕ)) e⟩)
          (Fin.ext he)
        simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hd
  · intro q hq s hs
    have hs' := List.mem_range.1 hs
    have h := hprec ⟨q.1, (hlt q hq).1⟩ ⟨q.2, (hlt q hq).2⟩ (by simpa [Prec] using hq) ⟨s, hs'⟩
    rw [totals_getD σ (hlt q hq).1, entry_tab σ (hlt q hq).2 hs']
    exact h
  · rw [runs_getD _ (Nat.zero_le _)]
    simp
  · intro j hj
    have hj' := List.mem_range.1 hj
    rw [runs_getD _ hj', runs_getD _ hj'.le, Finset.sum_range_succ]
  · rw [runs_getD _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun j => (totals σ).getD j 0)]
    simpa only [totals_getD, Fin.is_lt, Fin.eta] using hK

/-! ### A cubic bound for the witness constructed by `complete` -/

private theorem certificate_bound {m : ℕ} {μ jobs : List (List ℕ)} (prs : List (ℕ × ℕ)) {K : ℕ}
    {σ : Fin jobs.length → Fin μ.length → ℕ} (a : Fin jobs.length → Fin μ.length → Fin m)
    (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ K) :
    (bitEncode ((μ.length, jobs.length, List.range jobs.length, List.range μ.length, tab σ,
      tab (fun j s => (a j s : ℕ)), totals σ, runs (totals σ) jobs.length) : Cert)).length ≤
      80 * ((bitEncode (m, μ, jobs, prs, K)).length + 1) ^ 3 := by
  set y := (bitEncode (m, μ, jobs, prs, K)).length
  have sizes : (bitEncode m).length ≤ y ∧ μ.length ≤ y ∧ jobs.length ≤ y ∧
      (bitEncode K).length ≤ y := by
    have := PolyRaw.length_le_encode_list μ
    have := PolyRaw.length_le_encode_list jobs
    simp only [y, PolyRaw.length_encode_prod]
    omega
  obtain ⟨hm, hr, hn, hKlen⟩ := sizes
  have hlen (k : ℕ) (hk : k ≤ y) : (bitEncode k).length ≤ y := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have hsz (k : ℕ) (hk : k ≤ K) : (bitEncode k).length ≤ y :=
    (PolyRaw.length_encode_nat_mono hk).trans hKlen
  have hC (j : Fin jobs.length) : completionTime (fun _ _ => 1) σ j ≤ K :=
    (Finset.single_le_sum (f := fun j => completionTime (fun _ _ => 1) σ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hσ (j : Fin jobs.length) (s : Fin μ.length) : σ j s ≤ K :=
    ((Nat.le_succ _).trans (Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s))).trans
      (hC j)
  have hrange (k : ℕ) (hk : k ≤ y) : (bitEncode (List.range k)).length ≤ y * (2 * y + 1) := by
    refine (PolyRaw.length_encode_list_le _ y fun c hc => hlen c
      ((List.mem_range.mp hc).le.trans hk)).trans (Nat.mul_le_mul_right _ ?_)
    simpa using hk
  -- A table with one row per job and one entry per stage, each of binary size at most `y`.
  have htab (f : Fin jobs.length → Fin μ.length → ℕ) (hf : ∀ j s, (bitEncode (f j s)).length ≤ y) :
      (bitEncode (tab f)).length ≤ y * (2 * (y * (2 * y + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (y * (2 * y + 1))
      fun row hrow => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hrow
      refine (PolyRaw.length_encode_list_le (List.ofFn fun s => f j s) y fun e he => ?_).trans ?_
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 he
        exact hf j s
      · rw [List.length_ofFn]
        exact Nat.mul_le_mul_right _ hr
    · rw [tab, List.length_ofFn]
      exact Nat.mul_le_mul_right _ hn
  have hS := htab σ fun j s => hsz _ (hσ j s)
  have hA := htab (fun j s => (a j s : ℕ)) fun j s =>
    (PolyRaw.length_encode_nat_mono (a j s).isLt.le).trans hm
  have hT : (bitEncode (totals σ)).length ≤ y * (2 * y + 1) := by
    refine (PolyRaw.length_encode_list_le _ y fun e he => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
      exact hsz _ (hC j)
    · rw [totals, List.length_ofFn]
      exact Nat.mul_le_mul_right _ hn
  have hR : (bitEncode (runs (totals σ) jobs.length)).length ≤ (y + 1) * (2 * y + 1) := by
    refine (PolyRaw.length_encode_list_le _ y fun e he => ?_).trans ?_
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      refine hsz _ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
        (Nat.le_of_lt_succ (List.mem_range.1 ht))) fun _ _ _ => Nat.zero_le _).trans ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun j => (totals σ).getD j 0)]
      simpa only [totals_getD, Fin.is_lt, Fin.eta] using hK
    · rw [runs, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
  simp only [PolyRaw.length_encode_prod]
  linarith only [hlen _ hr, hlen _ hn, hrange _ hn, hrange _ hr, hS, hA, hT, hR,
    Nat.zero_le y, Nat.zero_le (y ^ 2), Nat.zero_le (y ^ 3)]

/-- **`FMPM|prec; p_ij = 1|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopPrecedenceTotalCompletionTime_mem_NP :
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have ci : PolyCanonical Instance := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have di : PolyDecodable Instance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have cc : PolyCanonical Cert := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have dc : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_polyRaw ci di cc dc
    (P := fun i => WellFormed i ∧ MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible i)
    ?_ verifier_polyRaw ?_ (Polynomial.C 80 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;>
      simp [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, hx]
  · rintro ⟨m, μ, jobs, prs, K⟩ ⟨r, n, js, ss, S, A, C, R⟩ h
    rw [verifier, decide_eq_true_eq] at h
    exact sound h
  · rintro ⟨m, μ, jobs, prs, K⟩ ⟨hw, σ, a, hs, hK⟩
    refine ⟨(μ.length, jobs.length, List.range jobs.length, List.range μ.length,
      tab σ, tab (fun j s => (a j s : ℕ)), totals σ, runs (totals σ) jobs.length),
      ?_, ?_⟩
    · rw [verifier, decide_eq_true_eq]
      exact complete hw hs hK
    · simpa using certificate_bound prs a hK

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime
