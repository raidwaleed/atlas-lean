/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

@[expose] public section

section

namespace MetaMathlibExt

/-- Expansion of symbolic runs into plain parts. -/
private def expandSym (S : List (ℕ × ℕ)) : List ℕ :=
  S.flatMap fun p => List.replicate p.2 p.1

/-- Canonical realization of a count function: take `c p.1` copies from each run. -/
private def canonSym (S : List (ℕ × ℕ)) (c : ℕ → ℕ) : List ℕ :=
  S.flatMap fun p => List.replicate (c p.1) p.1

/-- Count of a value in a run-expansion, as a sum over matching runs. -/
private lemma count_flatMap_replicate (S : List (ℕ × ℕ)) (g : (ℕ × ℕ) → ℕ) (a : ℕ) :
    (S.flatMap fun p => List.replicate (g p) p.1).count a =
      ((S.filter fun p => p.1 == a).map g).sum := by
  induction S with
  | nil => simp
  | cons q S' ih =>
    simp only [List.flatMap_cons, List.count_append, List.filter_cons]
    rw [List.count_replicate, ih]
    by_cases h : (q.1 == a) = true <;> simp [h]

/-- With distinct first components, filtering runs by value `p.1` gives `[p]`. -/
private lemma filter_fst_eq (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup) (p : ℕ × ℕ)
    (hp : p ∈ S) :
    S.filter (fun q => q.1 == p.1) = [p] := by
  symm
  apply List.Sublist.eq_of_length
  · simp [hp]
  · have h := List.count_eq_one_of_mem hN (List.mem_map_of_mem (f := Prod.fst) hp)
    rw [List.count_eq_length_filter, List.filter_map, List.length_map] at h
    exact h.symm

/-- Exact multiplicity of a run value in the expansion (distinct first components). -/
private lemma count_expand_eq (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup) (p : ℕ × ℕ)
    (hp : p ∈ S) :
    (expandSym S).count p.1 = p.2 := by
  change (S.flatMap fun q => List.replicate q.2 q.1).count p.1 = p.2
  rw [count_flatMap_replicate _ Prod.snd, filter_fst_eq S hN p hp]
  simp

/-- Exact multiplicity of a value in the canonical realization. -/
private lemma count_canon_eq (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup) (c : ℕ → ℕ)
    (a : ℕ) (ha : a ∈ S.map Prod.fst) :
    (canonSym S c).count a = c a := by
  change (S.flatMap fun p => List.replicate (c p.1) p.1).count a = c a
  rw [count_flatMap_replicate]
  obtain ⟨p, hpS, hpa⟩ := List.mem_map.mp ha
  have hfil : (S.filter fun q => q.1 == a) = [p] := by
    have h2 : (S.filter fun q => q.1 == p.1) = [p] := filter_fst_eq S hN p hpS
    simp only [hpa] at h2
    exact h2
  rw [hfil]
  simp [hpa]

/-- The canonical realization is a sublist of the expansion. -/
private lemma canon_sublist (S : List (ℕ × ℕ)) (c : ℕ → ℕ) (h : ∀ p ∈ S, c p.1 ≤ p.2) :
    (canonSym S c).Sublist (expandSym S) := by
  change (S.flatMap fun p => List.replicate (c p.1) p.1).Sublist
    (S.flatMap fun p => List.replicate p.2 p.1)
  induction S with
  | nil => simp
  | cons q S' ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append
      ((List.replicate_sublist_replicate _).mpr (h q (by simp)))
      (ih (fun p hp => h p (by simp [hp])))

/-- Every element of `S.flatMap fun p => List.replicate (g p) p.1` is the first component of
some run of `S`. -/
private lemma mem_map_fst_of_mem_flatMap_replicate (S : List (ℕ × ℕ)) (g : (ℕ × ℕ) → ℕ)
    (a : ℕ) (h : a ∈ S.flatMap fun p => List.replicate (g p) p.1) :
    a ∈ S.map Prod.fst := by
  obtain ⟨p, hpS, hpmem⟩ := List.mem_flatMap.mp h
  exact List.mem_map.mpr ⟨p, hpS, (List.mem_replicate.mp hpmem).2.symm⟩

/-- Every sublist of an expansion is the canonical realization of its counts. -/
private lemma canon_count_inverse (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup)
    (D : List ℕ) (hD : D.Sublist (expandSym S)) :
    canonSym S D.count = D := by
  induction S generalizing D with
  | nil =>
    have hDnil : D = [] := List.sublist_nil.mp (by simpa [expandSym] using hD)
    simp [canonSym, hDnil]
  | cons q S' ih =>
    obtain ⟨hq, hN'⟩ := List.nodup_cons.mp hN
    obtain ⟨D₁, D₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp hD
    obtain ⟨n, -, rfl⟩ := List.sublist_replicate_iff.mp h₁
    have hD₂ : D₂.count q.1 = 0 := List.count_eq_zero_of_not_mem fun hmem =>
      hq (mem_map_fst_of_mem_flatMap_replicate S' Prod.snd q.1 (h₂.subset hmem))
    have hS' : canonSym S' (List.replicate n q.1 ++ D₂).count = canonSym S' D₂.count := by
      refine List.flatMap_congr fun p hp => ?_
      have hne : q.1 ≠ p.1 := fun heq => hq (heq ▸ List.mem_map_of_mem hp)
      simp [List.count_replicate, hne]
    have hn : (List.replicate n q.1 ++ D₂).count q.1 = n := by simp [hD₂]
    exact congrArg₂ (· ++ ·) (congrArg (List.replicate · q.1) hn) (hS'.trans (ih hN' D₂ h₂))

/-- Counts of the canonical realization vanish off the support. -/
private lemma count_canon_support (S : List (ℕ × ℕ)) (c : ℕ → ℕ) (a : ℕ)
    (ha : a ∉ S.map Prod.fst) :
    (canonSym S c).count a = 0 := by
  apply List.count_eq_zero_of_not_mem
  exact fun hmem => ha (mem_map_fst_of_mem_flatMap_replicate S (fun p => c p.1) a hmem)

/-- Right inverse: counts of the canonical realization recover `c`. -/
private lemma canon_count_eq_fun (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup)
    (c : ℕ → ℕ)
    (hsup : ∀ a, a ∉ S.map Prod.fst → c a = 0) :
    (fun a => (canonSym S c).count a) = c := by
  funext a
  by_cases ha : a ∈ S.map Prod.fst
  · exact count_canon_eq S hN c a ha
  · rw [count_canon_support S c a ha, hsup a ha]

/-- Elements of the expansion are run values. -/
private lemma mem_expand_map (S : List (ℕ × ℕ)) (a : ℕ) (h : a ∈ expandSym S) :
    a ∈ S.map Prod.fst :=
  mem_map_fst_of_mem_flatMap_replicate S Prod.snd a h

/-- Per-side correspondence: unique sublist witnesses match unique count vectors. -/
private lemma existsUnique_sublist_iff_canon (S : List (ℕ × ℕ)) (hN : (S.map Prod.fst).Nodup)
    (m : ℕ) :
    (∃! D : List ℕ, D.Sublist (expandSym S) ∧ D.sum = m) ↔
    (∃! c : ℕ → ℕ, (∀ a, c a ≤ (expandSym S).count a) ∧
      (∀ a, a ∉ S.map Prod.fst → c a = 0) ∧ (canonSym S c).sum = m) := by
  -- Counts bounded by the expansion counts realize as sublists of the expansion.
  have hcanon_sub : ∀ c : ℕ → ℕ, (∀ a, c a ≤ (expandSym S).count a) →
      (canonSym S c).Sublist (expandSym S) := by
    intro c hc
    apply canon_sublist
    intro p hpS
    calc c p.1 ≤ (expandSym S).count p.1 := hc p.1
      _ = p.2 := count_expand_eq S hN p hpS
  -- The counts of a sublist of the expansion are admissible and realize that sublist.
  have hcount_adm : ∀ D : List ℕ, D.Sublist (expandSym S) →
      (∀ a, D.count a ≤ (expandSym S).count a) ∧
      (∀ a, a ∉ S.map Prod.fst → D.count a = 0) ∧ canonSym S D.count = D := by
    intro D hD
    refine ⟨fun a => List.Sublist.count_le _ hD, ?_, canon_count_inverse S hN D hD⟩
    intro a ha
    exact List.count_eq_zero_of_not_mem
      (fun hmem => ha (mem_expand_map S a (hD.subset hmem)))
  constructor
  · rintro ⟨Dstar, ⟨hsub, hsum⟩, huniq⟩
    obtain ⟨hcD, hsupD, hinv⟩ := hcount_adm Dstar hsub
    refine ⟨Dstar.count, ⟨hcD, hsupD, by rw [hinv]; exact hsum⟩, ?_⟩
    · intro c ⟨hc, hsup, hcsum⟩
      -- c = Dstar.count
      have hRc : canonSym S c = Dstar := huniq _ ⟨hcanon_sub c hc, hcsum⟩
      have hcc : ∀ a, (canonSym S c).count a = Dstar.count a :=
        fun a => congrArg (List.count a) hRc
      have hfun := canon_count_eq_fun S hN c hsup
      have hfin : (fun a => Dstar.count a) = c := by
        funext a
        show Dstar.count a = c a
        rw [← hcc a]
        exact congrFun hfun a
      exact hfin.symm
  · rintro ⟨cstar, ⟨hc, hsup, hcsum⟩, huniq⟩
    refine ⟨canonSym S cstar, ⟨hcanon_sub cstar hc, hcsum⟩, ?_⟩
    · intro D ⟨hDsub, hDsum⟩
      -- D = canonSym S cstar
      obtain ⟨hcD, hsupD, hinv⟩ := hcount_adm D hDsub
      have heq : D.count = cstar := huniq _ ⟨hcD, hsupD, by rw [hinv]; exact hDsum⟩
      calc D = canonSym S D.count := hinv.symm
        _ = canonSym S cstar := by rw [heq]

/-- Transfer of unique-sublist-sum statements along symbolic permutations. -/
private lemma transfer_perfect (S T : List (ℕ × ℕ)) (hNS : (S.map Prod.fst).Nodup)
    (hNT : (T.map Prod.fst).Nodup) (hperm : S.Perm T) (m : ℕ) :
    (∃! D : List ℕ, D.Sublist (expandSym S) ∧ D.sum = m) ↔
    (∃! D : List ℕ, D.Sublist (expandSym T) ∧ D.sum = m) := by
  rw [existsUnique_sublist_iff_canon S hNS m,
    existsUnique_sublist_iff_canon T hNT m]
  have hEperm : (expandSym S).Perm (expandSym T) := hperm.flatMap_right _
  apply existsUnique_congr
  intro c
  have hRperm : (canonSym S c).Perm (canonSym T c) := hperm.flatMap_right _
  simp only [hEperm.count_eq, (hperm.map Prod.fst).mem_iff, hRperm.sum_eq]

/-- A list whose adjacent entries are distinct either has no repeated entry or has a sublist
`[a, b, a]` with `a ≠ b`. -/
private lemma nodup_or_dup_pattern (L : List ℕ) (hL : L.IsChain (· ≠ ·)) :
    L.Nodup ∨ ∃ a b, a ≠ b ∧ [a, b, a].Sublist L := by
  induction L with
  | nil => exact Or.inl List.nodup_nil
  | cons a L ih =>
    by_cases ha : a ∈ L
    · cases L with
      | nil => simp at ha
      | cons b L =>
        have hab : a ≠ b := (List.isChain_cons_cons.mp hL).1
        have haL : a ∈ L := List.mem_of_ne_of_mem hab ha
        exact Or.inr ⟨a, b, hab, ((List.singleton_sublist.mpr haL).cons_cons b).cons_cons a⟩
    · exact (ih hL.tail).imp (fun hN => List.nodup_cons.mpr ⟨ha, hN⟩)
        fun ⟨x, y, hxy, h⟩ => ⟨x, y, hxy, h.cons a⟩

/-- A perfect expansion has globally distinct first components. -/
private lemma perfect_imp_nodup (C : List (ℕ × ℕ))
    (hCpos : ∀ p ∈ C, 0 < p.1 ∧ 0 < p.2)
    (hCadj : (C.map Prod.fst).IsChain (· ≠ ·))
    (hperf : ∀ m : ℕ, 0 < m → m < (expandSym C).sum →
      ∃! D : List ℕ, D.Sublist (expandSym C) ∧ D.sum = m) :
    (C.map Prod.fst).Nodup := by
  refine (nodup_or_dup_pattern _ hCadj).resolve_right ?_
  rintro ⟨a, b, hab, h⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
  have hpos := (hCpos p hp).1
  -- One copy of each run value gives a sublist of the expansion.
  have hE : [p.1, b, p.1].Sublist (expandSym C) := h.trans <| by
    rw [List.map_eq_flatMap]
    exact canon_sublist C (fun _ => 1) fun q hq => (hCpos q hq).2
  obtain ⟨l, hl⟩ := hE.exists_perm_append
  have hsum := hl.sum_eq
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsum
  -- `[p.1, b]` and `[b, p.1]` are different sublists with the same sum.
  have heq := (hperf (p.1 + b) (by omega) (by omega)).unique
    ⟨.trans (List.sublist_append_left [p.1, b] [p.1]) hE, by simp⟩
    ⟨.trans (List.sublist_cons_self p.1 [b, p.1]) hE, by simp [add_comm]⟩
  exact hab (List.cons_eq_cons.mp heq).1

/--
**Perfect compositions are permuted perfect partitions.** Call a list $L$ of positive integers
perfect for $n$ if for every integer $m$ with $0 < m < n$ there is exactly one list of integers
that is a sublist of $L$ (its entries taken in order, not necessarily contiguous) and has sum
$m$. A symbolic part $(a, u)$ with $a, u > 0$ stands for a run of $u$ copies of $a$, and the
expansion of a list of symbolic parts is the concatenation of their runs. Let $n$ be a natural
number and let $C$ be a list of symbolic parts, any two adjacent ones having different values
$a$, whose expansion has sum $n$. Then the expansion of $C$ is perfect for $n$ if and only if
$C$ is a permutation of a list $P$ of symbolic parts $(a, u)$ with $a, u > 0$ and strictly
increasing values $a$ whose expansion has sum $n$ and is perfect for $n$.
-/
theorem perfect_composition_iff_symbolic_parts_perm_perfect_partition_general
    (n : ℕ)
    (C : List (ℕ × ℕ))
    (hCpos : ∀ p ∈ C, 0 < p.1 ∧ 0 < p.2)
    (hCadj : (C.map Prod.fst).IsChain (· ≠ ·))
    (hCsum : (C.flatMap fun p => List.replicate p.2 p.1).foldr (· + ·) 0 = n) :
    let expand : List (ℕ × ℕ) → List ℕ :=
      fun S => S.flatMap fun p => List.replicate p.2 p.1
    let IsPerfect : List (ℕ × ℕ) → ℕ → Prop :=
      fun S k =>
        ∀ m : ℕ, 0 < m → m < k →
          ∃! D : List ℕ, D.Sublist (expand S) ∧ D.foldr (· + ·) 0 = m
    IsPerfect C n ↔
      ∃ P : List (ℕ × ℕ),
        (∀ p ∈ P, 0 < p.1 ∧ 0 < p.2) ∧
        (P.map Prod.fst).Pairwise (· < ·) ∧
        (expand P).foldr (· + ·) 0 = n ∧
        IsPerfect P n ∧ C.Perm P := by
  simp only [← List.sum_eq_foldr] at hCsum ⊢
  have hnsum : (expandSym C).sum = n := hCsum
  refine Iff.intro ?_ ?_
  · -- Forward: sort the runs.
    intro hPerf
    have hNodupC : (C.map Prod.fst).Nodup := by
      apply perfect_imp_nodup C hCpos hCadj
      intro m hm0 hmn
      rw [hnsum] at hmn
      exact hPerf m hm0 hmn
    let P := C.mergeSort fun a b => a.1 ≤ b.1
    have hpermC : P.Perm C := List.mergeSort_perm _ _
    have hNodupP : (P.map Prod.fst).Nodup := (hpermC.map Prod.fst).nodup_iff.mpr hNodupC
    refine ⟨P, fun p hp => hCpos p (hpermC.mem_iff.mp hp), ?_, ?_, ?_, hpermC.symm⟩
    · have hle : (P.map Prod.fst).Pairwise (· ≤ ·) := by
        rw [List.pairwise_map]
        simpa using List.pairwise_mergeSort (le := fun a b : ℕ × ℕ => a.1 ≤ b.1)
          (fun a b c => by simpa using @Nat.le_trans a.1 b.1 c.1)
          (fun a b => by simpa using Nat.le_total a.1 b.1) C
      exact hle.imp₂ (fun _ _ => lt_of_le_of_ne) hNodupP
    · have hEperm : (expandSym P).Perm (expandSym C) := hpermC.flatMap_right _
      exact hEperm.sum_eq.trans hnsum
    · intro m hm0 hmn
      exact (transfer_perfect C P hNodupC hNodupP hpermC.symm m).mp (hPerf m hm0 hmn)
  · -- Reverse: transfer perfectness back along the permutation.
    intro hP
    obtain ⟨P, hPpos, hPpair, hPsum, hPperf, hPperm⟩ := hP
    have hNodupP : (P.map Prod.fst).Nodup := hPpair.nodup
    have hNodupC : (C.map Prod.fst).Nodup :=
      (List.Perm.nodup_iff (hPperm.map Prod.fst)).mpr hNodupP
    intro m hm0 hmn
    exact (transfer_perfect P C hNodupP hNodupC hPperm.symm m).mp (hPperf m hm0 hmn)

set_option linter.unusedVariables false in
/--
**Munagi's theorem on perfect compositions.** Call a list $L$ of positive integers perfect for
$n$ if for every integer $m$ with $0 < m < n$ there is exactly one list of integers that is a
sublist of $L$ (its entries taken in order, not necessarily contiguous) and has sum $m$. A
symbolic part $(a, u)$ with $a, u > 0$ stands for a run of $u$ copies of $a$, and the expansion
of a list of symbolic parts is the concatenation of their runs. Let $n > 0$ and let $C$ be a list
of symbolic parts, any two adjacent ones having different values $a$, whose expansion has sum
$n$. Then the expansion of $C$ is perfect for $n$ if and only if $C$ is a permutation of a list
$P$ of symbolic parts $(a, u)$ with $a, u > 0$ and strictly increasing values $a$ whose
expansion has sum $n$ and is perfect for $n$.

Proves `Wanted` entry `perfect_composition_iff_symbolic_parts_perm_perfect_partition`.

Source: Augustine O. Munagi, "Perfect Compositions of Numbers," Journal of Integer
Sequences 23 (2020), Article 20.5.1, Theorem 1 (label `thm1`), lines 138–140,
<https://cs.uwaterloo.ca/journals/JIS/VOL23/Munagi/munagi13.tex>.
-/
@[nolint unusedArguments]
theorem perfect_composition_iff_symbolic_parts_perm_perfect_partition
    (n : ℕ)
    (hn : 0 < n)
    (C : List (ℕ × ℕ))
    (hCpos : ∀ p ∈ C, 0 < p.1 ∧ 0 < p.2)
    (hCadj : (C.map Prod.fst).IsChain (· ≠ ·))
    (hCsum : (C.flatMap fun p => List.replicate p.2 p.1).foldr (· + ·) 0 = n) :
    let expand : List (ℕ × ℕ) → List ℕ :=
      fun S => S.flatMap fun p => List.replicate p.2 p.1
    let IsPerfect : List (ℕ × ℕ) → ℕ → Prop :=
      fun S k =>
        ∀ m : ℕ, 0 < m → m < k →
          ∃! D : List ℕ, D.Sublist (expand S) ∧ D.foldr (· + ·) 0 = m
    IsPerfect C n ↔
      ∃ P : List (ℕ × ℕ),
        (∀ p ∈ P, 0 < p.1 ∧ 0 < p.2) ∧
        (P.map Prod.fst).Pairwise (· < ·) ∧
        (expand P).foldr (· + ·) 0 = n ∧
        IsPerfect P n ∧ C.Perm P := by
  exact perfect_composition_iff_symbolic_parts_perm_perfect_partition_general n C hCpos hCadj hCsum


end MetaMathlibExt
