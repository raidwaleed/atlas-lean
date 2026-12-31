/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Two-machine unit open shop with chains and a bound on the number of late jobs

The certificate is a table listing the two start times of each job, and the verifier is a Boolean
test on the decoded instance and table. In the table of start times, and in the list of precedence
arcs, entries at different positions must differ in both components: this checks machine capacities
for the start times, and excludes repeated arcs, branching and merging for the chains. Strict
increase of start times along the arcs rules out cycles without a separate reachability computation.
The late jobs are counted from the table.

A table passes the test exactly when it has one row per job, the instance is well formed, and the
table is a schedule with at most the allowed number of late jobs (`check_iff`). For completeness,
replace each start time of a feasible schedule by its rank among the occupied slots. This preserves
strict comparisons and cannot delay any operation, so a well-formed feasible instance with `n` jobs
has an accepted table whose entries are all less than `2 n` (`check_complete`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)

private abbrev Table := List (ℕ × ℕ)

/-- The start time of job `j` on machine `m` in the table `t`, or `0` if `t` has no row `j`. -/
private def start (t : Table) (m : Fin 2) (j : ℕ) : ℕ :=
  if m = 0 then (t.getD j (0, 0)).1 else (t.getD j (0, 0)).2

/-- Check that rows at different positions of the table `t` differ in both columns. -/
private def separate (t : Table) : Bool :=
  decide ((t.map Prod.fst).dedup = t.map Prod.fst) &&
    decide ((t.map Prod.snd).dedup = t.map Prod.snd)

/-- The jobs with an operation starting, in the table `t`, at or after their due date in `d`. -/
private def late (d : List ℕ) (t : Table) : List ℕ :=
  (List.range d.length).filter fun j =>
    !(decide (start t 0 j < d.getD j 0) && decide (start t 1 j < d.getD j 0))

/-- Check that `t` has one row per job, that arcs at different positions and rows of `t` at
different positions differ in both columns, that every arc joins two jobs and both operations of the
first start before both of the second, that the two operations of each job start at different times,
and that the number of late jobs is at most the bound of the instance. -/
private def check (i : F3UnitChainsLateJobsInstance) (t : Table) : Bool :=
  decide (t.length = i.1.length) && separate i.2.1 && separate t &&
    (i.2.1.all fun a => decide (a.1 < i.1.length) && decide (a.2 < i.1.length) &&
      decide (start t 0 a.1 < start t 0 a.2) && decide (start t 0 a.1 < start t 1 a.2) &&
      decide (start t 1 a.1 < start t 0 a.2) && decide (start t 1 a.1 < start t 1 a.2)) &&
    ((List.range i.1.length).all fun j => !decide (start t 0 j = start t 1 j)) &&
    decide ((late i.1 t).length ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : F3UnitChainsLateJobsInstance × Table => check z.1 z.2) := by
  simp only [check, separate, late, start, ↓reduceIte, Fin.isValue, one_ne_zero]
  fun_prop

private theorem separate_iff (t : Table) : separate t = true ↔ t.Nodup ∧
    (∀ a ∈ t, ∀ b ∈ t, a.1 = b.1 → a = b) ∧ (∀ a ∈ t, ∀ b ∈ t, a.2 = b.2 → a = b) := by
  simp only [separate, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self]
  exact ⟨fun h => ⟨h.1.of_map _, fun _ ha _ hb => List.inj_on_of_nodup_map h.1 ha hb,
    fun _ ha _ hb => List.inj_on_of_nodup_map h.2 ha hb⟩,
    fun h => ⟨h.1.map_on h.2.1, h.1.map_on h.2.2⟩⟩

private theorem separate_iff_injective {t : Table} {n : ℕ} (ht : t.length = n) :
    separate t = true ↔ ∀ m, Function.Injective fun j : Fin n => start t m j := by
  subst ht
  have h (m : Fin 2) : List.ofFn (fun j : Fin t.length => start t m j) =
      t.map fun p => if m = 0 then p.1 else p.2 :=
    List.ext_getElem (by simp) fun j _ _ => by simp [start]
  simp only [← List.nodup_ofFn, h, Fin.forall_fin_two, separate, Bool.and_eq_true,
    decide_eq_true_eq, List.dedup_eq_self, ↓reduceIte, Fin.isValue, one_ne_zero]

private theorem length_late (d : List ℕ) (t : Table) : (late d t).length =
    (Finset.univ.filter fun j : Fin d.length =>
      d.get j < max (start t 0 j) (start t 1 j) + 1).card := by
  have h : (late d t).length = ((Finset.range d.length).filter fun j =>
      d.getD j 0 < max (start t 0 j) (start t 1 j) + 1).card := by
    refine congrArg List.length (List.filter_congr fun j _ => ?_)
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [h, Finset.card_filter, Finset.sum_range, Finset.card_filter]
  simp

/-- A table passes the check exactly when it has one row per job, the instance is well formed, and
the table is a schedule with at most the allowed number of late jobs. -/
private theorem check_iff {d : List ℕ} {e t : Table} {k : ℕ} :
    check (d, e, k) t = true ↔ t.length = d.length ∧ WellFormed (d, e, k) ∧
      IsUnitOpenShopSchedule 2 d.length e (fun m j => start t m j) ∧
      (Finset.univ.filter fun j : Fin d.length =>
        d.get j < max (start t 0 j) (start t 1 j) + 1).card ≤ k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not, length_late, and_assoc]
  refine and_congr_right fun ht => ?_
  rw [separate_iff_injective ht, separate_iff]
  constructor
  · rintro ⟨⟨hn, hf, hg⟩, hs, ha, hj, hk⟩
    refine ⟨⟨hn, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩, hf, hg, fun _ hc => ?_⟩,
      ⟨hs, fun j a b hab => ?_, fun i j hij a b => ?_⟩, hk⟩
    · have inc : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ e) a b →
          start t 0 a < start t 0 b := by
        intro a b hab
        induction hab with
        | single h => exact (ha _ h).2.2.1
        | tail _ h ih => exact ih.trans (ha _ h).2.2.1
      exact lt_irrefl _ (inc hc)
    · have hne := hj j j.isLt
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
      · rfl
    · obtain ⟨-, -, h₀₀, h₀₁, h₁₀, h₁₁⟩ := ha (i, j) hij
      fin_cases a <;> fin_cases b <;> assumption
  · rintro ⟨⟨hn, hl, hf, hg, -⟩, ⟨hs, hj, ha⟩, hk⟩
    refine ⟨⟨hn, hf, hg⟩, hs, fun a h => ?_, fun j h he => ?_, hk⟩
    · obtain ⟨h₁, h₂⟩ := hl a h
      have hp := ha ⟨a.1, h₁⟩ ⟨a.2, h₂⟩ h
      exact ⟨h₁, h₂, hp 0 0, hp 0 1, hp 1 0, hp 1 1⟩
    · exact absurd (hj ⟨j, h⟩ he) (by decide)

/-! ### Eliminating idle slots -/

private theorem compress {n : ℕ} {e : Table} {σ : Fin 2 → Fin n → ℕ}
    (h : IsUnitOpenShopSchedule 2 n e σ) :
    ∃ τ, IsUnitOpenShopSchedule 2 n e τ ∧ ∀ m j, τ m j ≤ σ m j ∧ τ m j < 2 * n := by
  let s := Finset.univ.image (fun p : Fin 2 × Fin n => σ p.1 p.2)
  let rank := fun x => (s.filter fun y => y < x).card
  have mem (m j) : σ m j ∈ s := Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩
  have strict {x y} (hx : x ∈ s) (hxy : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    exact ⟨Finset.monotone_filter_right _ (fun _ _ hlt => hlt.trans hxy), fun hsub =>
      lt_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, hxy⟩))).2⟩
  have inj : Set.InjOn rank s := by
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun hlt => (strict hy hlt).ne he.symm)
      (le_of_not_gt fun hlt => (strict hx hlt).ne he)
  refine ⟨fun m j => rank (σ m j), ⟨fun m i j he => h.1 m (inj (mem m i) (mem m j) he),
    fun j a b he => h.2.1 j (inj (mem a j) (mem b j) he),
    fun i j hij a b => strict (mem a i) (h.2.2 i j hij a b)⟩, fun m j => ⟨?_, ?_⟩⟩
  · rw [← Finset.card_range (σ m j)]
    exact Finset.card_le_card fun _ hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · have hc : s.card ≤ 2 * n := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 2 × Fin n =>
        σ p.1 p.2))
    exact lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (mem m j))).2⟩) hc

private theorem check_complete {d : List ℕ} {e : Table} {k : ℕ} (hw : WellFormed (d, e, k))
    (hf : O2UnitChainsLateJobsFeasible (d, e, k)) :
    ∃ t, check (d, e, k) t = true ∧ ∀ p ∈ t, p.1 < 2 * d.length ∧ p.2 < 2 * d.length := by
  obtain ⟨σ, hs, hk⟩ := hf
  obtain ⟨τ, ht, hb⟩ := compress hs
  let t : Table := List.ofFn fun j : Fin d.length => (τ 0 j, τ 1 j)
  have hτ : (fun (m : Fin 2) (j : Fin d.length) => start t m j) = τ := by
    funext m j
    fin_cases m <;> simp [start, t]
  refine ⟨t, check_iff.mpr ⟨List.length_ofFn, hw, hτ ▸ ht, le_trans (Finset.card_le_card
    (Finset.monotone_filter_right _ fun j _ h => ?_)) hk⟩, fun p hp => ?_⟩
  · have h₀ : start t 0 j ≤ σ 0 j := congrFun₂ hτ 0 j ▸ (hb 0 j).1
    have h₁ : start t 1 j ≤ σ 1 j := congrFun₂ hτ 1 j ▸ (hb 1 j).1
    exact h.trans_le (Nat.succ_le_succ (max_le_max h₀ h₁))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(hb 0 j).2, (hb 1 j).2⟩

/-- If a table has at most `n` rows and all its entries are less than `2 n`, its canonical encoding
has length at most `n (12 n + 3)`. -/
private theorem length_table_le {t : Table} {n : ℕ} (hn : t.length ≤ n)
    (ht : ∀ p ∈ t, p.1 < 2 * n ∧ p.2 < 2 * n) : (bitEncode t).length ≤ n * (12 * n + 3) := by
  refine (length_bitEncode_list_le (m := 6 * n + 1) fun p hp => ?_).trans
    (Nat.mul_le_mul hn (by omega))
  obtain ⟨h₁, h₂⟩ := ht p hp
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := size_le_self p.1
  have := size_le_self p.2
  omega

/-- **OPEN SHOP `O2|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o2UnitChainsLateJobs_mem_NP :
    o2UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ O2UnitChainsLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod hd polyDecodable_nat))
    hc hd (fun x => ?_) polyCheck (fun i t h => ?_)
    (Polynomial.X * (Polynomial.C 12 * Polynomial.X + Polynomial.C 3)) ?_
  · cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [o2UnitChainsLateJobsDec, hx]
  · obtain ⟨-, hw, hs, hk⟩ := check_iff.mp h
    exact ⟨hw, _, hs, hk⟩
  · rintro ⟨d, e, k⟩ ⟨hw, hf⟩
    obtain ⟨t, ht, hb⟩ := check_complete hw hf
    have hn : d.length ≤ (bitEncode (d, e, k)).length := by
      have := PolyRaw.length_le_encode_list d
      rw [PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
    refine ⟨t, ht, (length_table_le (check_iff.mp ht).1.le hb).trans ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
