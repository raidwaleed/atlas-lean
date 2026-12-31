/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.RelativizedPigeonhole
public import CSLibExt.Logics.Propositional.CNF.ResolutionSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Haken's lower bound for the pigeonhole principle

This module proves
`Cslib.Logic.LegacyPL.Pigeonhole.exists_exponential_resolution_lower_bound`: every resolution
refutation of the ordinary pigeonhole formula for `n + 1` pigeons and `n` holes has at least
`2 ^ (c * n)` clauses, for a fixed constant `c > 0`.

The proof follows the critical-assignment argument of Beame and Pitassi. A critical assignment
matches all pigeons but one to distinct holes. For a partial matching `P` of pigeons to holes, a
set `S` of pigeons *forces* a clause when every critical assignment extending `P` whose missing
pigeon lies outside `S` satisfies the clause. Axioms are forced by at most one pigeon, forcing is
subadditive under resolution, and the empty clause is forced by no small set, so some clause of a
refutation is forced by a set of size between `T` and `2 T` but by none of size at most `T`. A
swapping argument shows that such a clause has at least `2 T ^ 2` monotone pigeon-hole pairs and
that `P` meets none of them. A greedy choice of `P` meets every clause with that many monotone
pairs unless the refutation is exponentially long.

Source: J. Nordström, *Computability and Complexity 2022/23*, Lecture 20 scribe notes
(scribe S. F. de Rezende), Theorem 2.1.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.Pigeonhole

/-- The ordinary pigeonhole CNF for `n + 1` pigeons and `n` holes, with one positive
placement clause per pigeon and one negative exclusion clause per hole and distinct pair
of pigeons. Indices start at zero. -/
def formula (n : ℕ) : CNF :=
  RelativizedPigeonhole.placements (n + 1) n ++ RelativizedPigeonhole.separateP (n + 1) n

section Helpers

open RelativizedPigeonhole

/-- The assignment induced by a partial map from pigeons to holes. -/
private def asg (g : ℕ → Option ℕ) (v : ℕ) : Bool :=
  decide (v.unpair.1 = 0 ∧ g v.unpair.2.unpair.1 = some v.unpair.2.unpair.2)

private theorem asg_pVar (g : ℕ → Option ℕ) (i l : ℕ) :
    asg g (pVar i l) = decide (g i = some l) := by
  simp [asg, pVar, var, Nat.unpair_pair]

private theorem asg_cases {g g' : ℕ → Option ℕ} {v : ℕ} (h : asg g' v ≠ asg g v) :
    ∃ x y, v = pVar x y := by
  by_cases h0 : v.unpair.1 = 0
  · exact ⟨v.unpair.2.unpair.1, v.unpair.2.unpair.2, by
      rw [pVar, var, Nat.pair_unpair, ← h0, Nat.pair_unpair]⟩
  · simp [asg, h0] at h

/-- `g` is a critical assignment with missing pigeon `k` that extends the partial matching `P`. -/
private def Crit (n : ℕ) (P : Finset (ℕ × ℕ)) (k : ℕ) (g : ℕ → Option ℕ) : Prop :=
  k ≤ n ∧ g k = none ∧ (∀ i ≤ n, i ≠ k → ∃ l < n, g i = some l) ∧
    (∀ i ≤ n, ∀ i' ≤ n, ∀ l, g i = some l → g i' = some l → i = i') ∧
    ∀ p ∈ P, g p.1 = some p.2

/-- The pigeon set `S` forces the clause `C` relative to the partial matching `P`. -/
private def Forces (n : ℕ) (P : Finset (ℕ × ℕ)) (S : Finset ℕ) (C : CNFClause) : Prop :=
  ∀ k g, Crit n P k g → k ∉ S → C.Satisfies (asg g)

/-- A partial matching of pigeons `≤ n` to holes `< n`. -/
private def IsMatching (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 ≤ n ∧ p.2 < n) ∧ Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ))

/-- The pigeons left unmatched by `P`. -/
private def free (n : ℕ) (P : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun x => x ∉ P.image Prod.fst)

open Classical in
/-- The monotone pigeon-hole pairs of a clause. -/
private noncomputable def mono (n : ℕ) (C : CNFClause) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range n).filter (fun p =>
    (pVar p.1 p.2, true) ∈ C ∨ ∃ j ∈ Finset.range (n + 1), j ≠ p.1 ∧ (pVar j p.2, false) ∈ C)

private theorem mem_free {n : ℕ} {P : Finset (ℕ × ℕ)} {x : ℕ} :
    x ∈ free n P ↔ x ≤ n ∧ ∀ l, (x, l) ∉ P := by
  simp [free]

private theorem card_free {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) :
    (free n P).card = n + 1 - P.card := by
  have hsub : P.image Prod.fst ⊆ Finset.range (n + 1) := Finset.image_subset_iff.2 fun p hp =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (hP.1 p hp).1)
  rw [free, ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hsub, Finset.card_range,
    Finset.card_image_of_injOn hP.2.1]

/-- Every free pigeon is the missing pigeon of some critical assignment extending `P`. -/
private theorem exists_crit {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) {k : ℕ}
    (hk : k ∈ free n P) : ∃ g, Crit n P k g := by
  classical
  obtain ⟨hkn, hkP⟩ := mem_free.1 hk
  have hf (x : ℕ) : ∃ l, x ∈ P.image Prod.fst → (x, l) ∈ P := by
    by_cases h : x ∈ P.image Prod.fst
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact ⟨p.2, fun _ => hp⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hf
  -- Extend the matching to a bijection of the pigeons other than `k` with the holes.
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := (Finset.range (n + 1)).erase k)
    (t := Finset.range n) (by simp [Nat.lt_succ_of_le hkn])
    (s := Finset.univ.filter fun x => (x : ℕ) ∈ P.image Prod.fst) (f := fun x => f x)
    (Finset.image_subset_iff.2 fun x hx =>
      Finset.mem_range.2 (hP.1 _ (hf x (Finset.mem_filter.1 hx).2)).2)
    fun x hx y hy hxy => Subtype.ext (congrArg Prod.fst (hP.2.2
      (hf x (Finset.mem_filter.1 hx).2) (hf y (Finset.mem_filter.1 hy).2) hxy))
  let g (x : ℕ) : Option ℕ :=
    if hx : x ∈ (Finset.range (n + 1)).erase k then some (e ⟨x, hx⟩) else none
  have hg {i l : ℕ} (h : g i = some l) : ∃ hi, (e ⟨i, hi⟩ : ℕ) = l :=
    Option.dite_none_right_eq_some.1 h |>.imp fun _ => Option.some.inj
  refine ⟨g, hkn, by simp [g], fun i hi hik => ?_, fun i _ i' _ l h h' => ?_, fun p hp => ?_⟩
  · have hi' : i ∈ (Finset.range (n + 1)).erase k :=
      Finset.mem_erase.2 ⟨hik, Finset.mem_range.2 (Nat.lt_succ_of_le hi)⟩
    exact ⟨_, Finset.mem_range.1 (e ⟨i, hi'⟩).2, dite_eq_left hi'⟩
  · obtain ⟨hi, h⟩ := hg h
    obtain ⟨hi', h'⟩ := hg h'
    exact congrArg Subtype.val (e.injective (Subtype.ext (h.trans h'.symm)))
  · have hpi := Finset.mem_image_of_mem Prod.fst hp
    have hp' : p.1 ∈ (Finset.range (n + 1)).erase k := Finset.mem_erase.2
      ⟨fun h => hkP p.2 (h ▸ hp), Finset.mem_range.2 (Nat.lt_succ_of_le (hP.1 p hp).1)⟩
    have := congrArg Prod.snd (hP.2.1 (hf p.1 hpi) hp rfl)
    simp only [g, dite_eq_left hp', he ⟨p.1, hp'⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpi⟩)]
    exact congrArg some this

private theorem forces_mono {n : ℕ} {P : Finset (ℕ × ℕ)} {S S' : Finset ℕ} {C : CNFClause}
    (hSS' : S ⊆ S') (h : Forces n P S C) : Forces n P S' C :=
  fun k g hc hk => h k g hc (fun hkS => hk (hSS' hkS))

private theorem forces_resolvent {n : ℕ} {P : Finset (ℕ × ℕ)} {S₁ S₂ : Finset ℕ}
    {C₁ C₂ : CNFClause} (x : ℕ) (h₁ : Forces n P S₁ C₁) (h₂ : Forces n P S₂ C₂) :
    Forces n P (S₁ ∪ S₂) (CNFClause.resolvent x C₁ C₂) := by
  intro k g hc hk
  exact CNFClause.satisfies_resolvent
    (forces_mono Finset.subset_union_left h₁ k g hc hk)
    (forces_mono Finset.subset_union_right h₂ k g hc hk)

private theorem forces_input {n : ℕ} {P : Finset (ℕ × ℕ)} {C : CNFClause}
    (hC : C ∈ formula n) : ∃ S : Finset ℕ, S.card ≤ 1 ∧ Forces n P S C := by
  simp only [formula, List.mem_append] at hC
  rcases hC with hC | hC
  · simp only [placements, List.mem_map, List.mem_finRange, true_and] at hC
    obtain ⟨u, rfl⟩ := hC
    refine ⟨{(u : ℕ)}, by simp, ?_⟩
    intro k g hc hk
    have huk : (u : ℕ) ≠ k := fun h => hk (by simp [h])
    obtain ⟨l, hl, hgl⟩ := hc.2.2.1 u (Nat.lt_succ_iff.1 u.2) huk
    refine ⟨(pVar u l, true), ?_, ?_⟩
    · simp only [rowP, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨l, hl⟩, rfl⟩
    · simp [CNFLiteral.Satisfies, asg_pVar, hgl]
  · simp only [separateP, List.mem_flatMap] at hC
    obtain ⟨⟨u, u'⟩, hmem, hC⟩ := hC
    simp only [List.mem_map, List.mem_finRange, true_and] at hC
    obtain ⟨v, rfl⟩ := hC
    rw [(List.nodup_finRange _).mem_offDiag] at hmem
    have huu' : (u : ℕ) ≠ u' := fun h => hmem.2.2 (Fin.ext h)
    refine ⟨∅, by simp, ?_⟩
    intro k g hc _
    by_cases hgu : g u = some v
    · refine ⟨(pVar u' v, false), by simp, ?_⟩
      simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
      intro hgu'
      exact huu' (hc.2.2.2.1 u (Nat.lt_succ_iff.1 u.2) u' (Nat.lt_succ_iff.1 u'.2) v hgu hgu')
    · refine ⟨(pVar u v, false), by simp, ?_⟩
      simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
      exact hgu

/-- Either every clause is forced by at most `T` pigeons, or some clause is forced by at most
`2 T` pigeons but by no set of at most `T` pigeons. -/
private theorem descent {n : ℕ} {P : Finset (ℕ × ℕ)} {T : ℕ} (hT : 1 ≤ T)
    {l : List CNFClause} (h : CNF.DAGDerivation (formula n) l) :
    (∀ C ∈ l, ∃ S : Finset ℕ, S.card ≤ T ∧ Forces n P S C) ∨
      ∃ C ∈ l, (∃ S : Finset ℕ, S.card ≤ 2 * T ∧ Forces n P S C) ∧
        ∀ S : Finset ℕ, S.card ≤ T → ¬ Forces n P S C := by
  induction h with
  | nil => left; simp
  | @snoc l C _ hC ih =>
    rcases ih with ih | ⟨C', hC', h1, h2⟩
    · have hC2 : ∃ S : Finset ℕ, S.card ≤ 2 * T ∧ Forces n P S C := by
        rcases hC with hinput | ⟨x, C₁, C₂, h₁, h₂, -, -, rfl⟩
        · obtain ⟨S, hS, hF⟩ := forces_input (P := P) hinput
          exact ⟨S, by omega, hF⟩
        · obtain ⟨S₁, hS₁, hF₁⟩ := ih C₁ h₁
          obtain ⟨S₂, hS₂, hF₂⟩ := ih C₂ h₂
          exact ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (by omega),
            forces_resolvent x hF₁ hF₂⟩
      by_cases hT' : ∃ S : Finset ℕ, S.card ≤ T ∧ Forces n P S C
      · left
        intro D hD
        simp only [List.mem_append, List.mem_singleton] at hD
        rcases hD with hD | rfl
        · exact ih D hD
        · exact hT'
      · right
        exact ⟨C, by simp, hC2, fun S hS hF => hT' ⟨S, hS, hF⟩⟩
    · right
      exact ⟨C', by simp [hC'], h1, h2⟩

private theorem forces_empty_of_hit {n : ℕ} {P : Finset (ℕ × ℕ)} {C : CNFClause}
    (hP : IsMatching n P) {p : ℕ × ℕ} (hm : p ∈ mono n C) (hp : p ∈ P) :
    Forces n P ∅ C := by
  intro k g hc _
  have hgp := hc.2.2.2.2 p hp
  simp only [mono, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
  rcases hm.2 with hpos | ⟨j, hj, hji, hneg⟩
  · exact ⟨_, hpos, by simp [CNFLiteral.Satisfies, asg_pVar, hgp]⟩
  · refine ⟨_, hneg, ?_⟩
    simp only [CNFLiteral.Satisfies, asg_pVar, decide_eq_false_iff_not]
    intro hj'
    exact hji (hc.2.2.2.1 j (by simpa [Nat.lt_succ_iff] using hj) p.1 (hP.1 p hp).1 p.2 hj' hgp)

/-- The swapping step: moving pigeon `i` into the hole of pigeon `j` changes a falsified clause
into a satisfied one, so the clause mentions `(i, l)` positively or `(j, l)` negatively. -/
private theorem swap_literal {n : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset ℕ} {C : CNFClause}
    {i j l : ℕ} {g : ℕ → Option ℕ} (hS : Forces n P S C) (hc : Crit n P i g)
    (hsat : ¬ C.Satisfies (asg g)) (hjn : j ≤ n) (hjP : ∀ m, (j, m) ∉ P) (hjS : j ∉ S)
    (hji : j ≠ i) (hgj : g j = some l) :
    (pVar i l, true) ∈ C ∨ (pVar j l, false) ∈ C := by
  obtain ⟨hin, hgi, htot, hinj, hcons⟩ := hc
  -- Exchange the holes of `i` and `j`.
  have hle (x : ℕ) (hx : x ≤ n) : Equiv.swap i j x ≤ n := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hc' : Crit n P j (g ∘ Equiv.swap i j) := by
    refine ⟨hjn, by simpa using hgi, fun x hx hxj => htot _ (hle x hx) fun h => hxj ?_,
      fun x hx x' hx' m h1 h2 => (Equiv.swap i j).injective
        (hinj _ (hle x hx) _ (hle x' hx') m h1 h2), fun p hp => ?_⟩
    · exact (Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm)
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne, hcons p hp]
      · rintro rfl
        simp [hcons p hp] at hgi
      · rintro rfl
        exact hjP p.2 hp
  obtain ⟨⟨v, b⟩, hmem, hvb⟩ := hS j _ hc' hjS
  have hvb' : asg g v ≠ b := fun h => hsat ⟨(v, b), hmem, h⟩
  change asg _ v = b at hvb
  obtain ⟨x, y, rfl⟩ := asg_cases fun h => hvb' (h ▸ hvb)
  rw [asg_pVar] at hvb hvb'
  rw [Function.comp_apply] at hvb
  by_cases hxi : x = i
  · rw [hxi, Equiv.swap_apply_left, hgj] at hvb
    rw [hxi, hgi, ← hvb] at hvb'
    obtain rfl : l = y := by simpa using hvb'
    exact Or.inl (by simpa [hxi, ← hvb] using hmem)
  · by_cases hxj : x = j
    · rw [hxj, Equiv.swap_apply_right, hgi] at hvb
      rw [hxj, hgj, ← hvb] at hvb'
      obtain rfl : l = y := by simpa using hvb'
      exact Or.inr (by simpa [hxj, ← hvb] using hmem)
    · exact absurd (by rwa [Equiv.swap_apply_of_ne_of_ne hxi hxj] at hvb) hvb'

/-- The width bound: a minimally forced clause has many monotone pairs. -/
private theorem card_mono_ge {n : ℕ} {P : Finset (ℕ × ℕ)} {S : Finset ℕ} {C : CNFClause}
    (hS : Forces n P S C) (hmin : ∀ i ∈ S, ¬ Forces n P (S.erase i) C) :
    S.card * ((free n P).card - S.card) ≤ (mono n C).card := by
  classical
  have hfib : ∀ i ∈ S, ((free n P) \ S).card ≤
      (((mono n C).filter (fun p => p.1 ∈ S)).filter (fun p => p.1 = i)).card := by
    intro i hi
    have : ∃ g, Crit n P i g ∧ ¬ C.Satisfies (asg g) := by
      have h := hmin i hi
      simp only [Forces, not_forall] at h
      obtain ⟨k, g, hc, hk, hsat⟩ := h
      have hki : k = i := by
        by_contra hki
        exact hsat (hS k g hc (fun hkS => hk (Finset.mem_erase.2 ⟨hki, hkS⟩)))
      subst hki
      exact ⟨g, hc, hsat⟩
    obtain ⟨g, hc, hsat⟩ := this
    apply Finset.card_le_card_of_injOn (fun j => (i, (g j).getD 0))
    · intro j hj
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_free] at hj
      obtain ⟨⟨hjn, hjP⟩, hjS⟩ := hj
      have hji : j ≠ i := fun h => hjS (h ▸ hi)
      obtain ⟨l, hl, hgj⟩ := hc.2.2.1 j hjn hji
      have hlit := swap_literal hS hc hsat hjn hjP hjS hji hgj
      simp only [Finset.mem_coe, Finset.mem_filter, hgj, Option.getD_some, and_true]
      refine ⟨?_, hi⟩
      simp only [mono, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Nat.lt_succ_of_le hc.1, hl⟩, ?_⟩
      rcases hlit with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_le hjn, hji, h⟩
    · intro j hj j' hj' hjj'
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_free] at hj hj'
      have hji : j ≠ i := fun h => hj.2 (h ▸ hi)
      have hj'i : j' ≠ i := fun h => hj'.2 (h ▸ hi)
      obtain ⟨l, _, hgj⟩ := hc.2.2.1 j hj.1.1 hji
      obtain ⟨l', _, hgj'⟩ := hc.2.2.1 j' hj'.1.1 hj'i
      simp only [hgj, hgj', Option.getD_some, Prod.mk.injEq, true_and] at hjj'
      subst hjj'
      exact hc.2.2.2.1 j hj.1.1 j' hj'.1.1 l hgj hgj'
  have hsum : ∑ i ∈ S, (((mono n C).filter (fun p => p.1 ∈ S)).filter
      (fun p => p.1 = i)).card = ((mono n C).filter (fun p => p.1 ∈ S)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  calc S.card * ((free n P).card - S.card)
      ≤ S.card * ((free n P) \ S).card :=
        Nat.mul_le_mul_left _ (Finset.le_card_sdiff _ _)
    _ = ∑ _i ∈ S, ((free n P) \ S).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ S, (((mono n C).filter (fun p => p.1 ∈ S)).filter (fun p => p.1 = i)).card :=
        Finset.sum_le_sum hfib
    _ = ((mono n C).filter (fun p => p.1 ∈ S)).card := hsum
    _ ≤ (mono n C).card := Finset.card_filter_le _ _

/-- Some clause of a refutation has at least `2 T ^ 2` monotone pairs, none of them in `P`. -/
private theorem exists_wide_clause {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsMatching n P) {T : ℕ}
    (hT : 1 ≤ T) (hR : 3 * T ≤ (free n P).card) {l : List CNFClause}
    (h : CNF.DAGDerivation (formula n) l) (hnil : [] ∈ l) :
    ∃ C ∈ l, Disjoint (mono n C) P ∧ 2 * T ^ 2 ≤ (mono n C).card := by
  classical
  rcases descent (P := P) hT h with hall | ⟨C, hC, ⟨S, hS, hF⟩, hno⟩
  · obtain ⟨S, hS, hF⟩ := hall [] hnil
    obtain ⟨k, hk, hkS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := free n P)
      (by omega)
    obtain ⟨g, hg⟩ := exists_crit hP hk
    simpa using hF k g hg hkS
  · obtain ⟨S', hS'S, hF', hmin⟩ := exists_minimal_le_of_wellFoundedLT (Forces n P · C) S hF
    refine ⟨C, hC, Finset.disjoint_left.2 fun p hpm hpP =>
      hno ∅ (by simp) (forces_empty_of_hit hP hpm hpP), ?_⟩
    have hcard := card_mono_ge hF' fun i hi h =>
      Finset.notMem_erase i S' (hmin h (Finset.erase_subset i S') hi)
    have h1 : S'.card ≤ 2 * T := (Finset.card_le_card hS'S).trans hS
    have h2 : T < S'.card := not_le.1 fun hle => hno S' hle hF'
    obtain ⟨b, hb⟩ : ∃ b, S'.card + b = 2 * T := ⟨2 * T - S'.card, by omega⟩
    have hrs : T + b ≤ (free n P).card - S'.card := by omega
    have key : 2 * T ^ 2 ≤ S'.card * (T + b) := by nlinarith
    exact key.trans ((Nat.mul_le_mul_left _ hrs).trans hcard)

/-- The fat clauses of `Fs` that the partial matching `P` does not meet. -/
private noncomputable def bad (n W : ℕ) (Fs : Finset CNFClause) (P : Finset (ℕ × ℕ)) :
    Finset CNFClause :=
  Fs.filter (fun C => W ≤ (mono n C).card ∧ Disjoint (mono n C) P)

private theorem exists_popular {α β : Type*} (B : Finset α) (X : Finset β) (r : β → α → Prop)
    [∀ p C, Decidable (r p C)] (a : ℕ) (hB : B.Nonempty) (ha : 0 < a)
    (h : ∀ C ∈ B, a ≤ (X.filter (fun p => r p C)).card) :
    ∃ p ∈ X, B.card * a ≤ X.card * (B.filter (fun C => r p C)).card := by
  by_contra! hcon
  have hX : X.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := hB
    exact (Finset.card_pos.1 (ha.trans_le (h C₀ hC₀))).mono (Finset.filter_subset _ _)
  have hlow := Finset.card_nsmul_le_sum B (fun C => (X.filter fun p => r p C).card) a h
  have hlt := Finset.sum_lt_sum_of_nonempty hX hcon
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
  simp only [Finset.card_filter, smul_eq_mul] at hlow hlt
  rw [Finset.sum_comm] at hlt
  exact absurd (Nat.mul_le_mul_left X.card hlow) (not_le.2 hlt)

private theorem greedy_step {n W a : ℕ} {Fs : Finset CNFClause} {P : Finset (ℕ × ℕ)}
    (hP : IsMatching n P) (ha : 0 < a) (hW : a + P.card * (2 * n + 1) ≤ W)
    (hna : n * (n + 1) ≤ 50 * a) :
    ∃ P', IsMatching n P' ∧ P'.card ≤ P.card + 1 ∧
      50 * (bad n W Fs P').card ≤ 49 * (bad n W Fs P).card := by
  classical
  by_cases hB : (bad n W Fs P).Nonempty
  swap
  · exact ⟨P, hP, Nat.le_succ _, by simp [Finset.not_nonempty_iff_eq_empty.1 hB]⟩
  set X := (Finset.range (n + 1) ×ˢ Finset.range n).filter
    fun p => p.1 ∉ P.image Prod.fst ∧ p.2 ∉ P.image Prod.snd with hX
  have hcov : ∀ C ∈ bad n W Fs P, a ≤ (X.filter fun p => p ∈ mono n C).card := by
    intro C hC
    have hCW := (Finset.mem_filter.1 hC).2.1
    have hsub : mono n C ⊆ X.filter (fun p => p ∈ mono n C) ∪
        (P.image Prod.fst ×ˢ Finset.range n ∪ Finset.range (n + 1) ×ˢ P.image Prod.snd) := by
      intro p hp
      have hpU := hp
      simp only [mono, Finset.mem_filter, Finset.mem_product] at hpU
      simp only [hX, Finset.mem_union, Finset.mem_filter, Finset.mem_product, hpU.1, hp]
      tauto
    have hc := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range] at hc
    have h1 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
    have h2 : (P.image Prod.snd).card ≤ P.card := Finset.card_image_le
    nlinarith
  obtain ⟨p, hpX, hpop⟩ := exists_popular (bad n W Fs P) X (fun p C => p ∈ mono n C) a hB ha hcov
  obtain ⟨hpU, hp1, hp2⟩ := Finset.mem_filter.1 hpX
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpU
  have hpP : p ∉ (P : Set (ℕ × ℕ)) := fun h => hp1 (Finset.mem_image_of_mem _ h)
  refine ⟨insert p P, ⟨fun q hq => ?_, ?_, ?_⟩, Finset.card_insert_le _ _, ?_⟩
  · obtain rfl | hq := Finset.mem_insert.1 hq
    · exact ⟨Nat.lt_succ_iff.1 hpU.1, hpU.2⟩
    · exact hP.1 q hq
  · rw [Finset.coe_insert, Set.injOn_insert hpP, ← Finset.coe_image]
    exact ⟨hP.2.1, hp1⟩
  · rw [Finset.coe_insert, Set.injOn_insert hpP, ← Finset.coe_image]
    exact ⟨hP.2.2, hp2⟩
  · have hsub : bad n W Fs (insert p P) ⊆ (bad n W Fs P).filter fun C => p ∉ mono n C := by
      intro C hC
      obtain ⟨hCF, hCW, hdis⟩ := Finset.mem_filter.1 hC
      rw [Finset.disjoint_insert_right] at hdis
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hCF, hCW, hdis.2⟩, hdis.1⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := bad n W Fs P) fun C => p ∈ mono n C
    have hXcard : X.card ≤ n * (n + 1) := (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm])
    have hBcnt := Nat.le_of_mul_le_mul_right (hpop.trans ((Nat.mul_le_mul_right _
      (hXcard.trans hna)).trans_eq (Nat.mul_right_comm _ _ _))) ha
    have := Finset.card_le_card hsub
    omega

private theorem greedy {n W a q : ℕ} (Fs : Finset CNFClause) (ha : 0 < a)
    (hW : a + q * (2 * n + 1) ≤ W) (hna : n * (n + 1) ≤ 50 * a) :
    ∀ k ≤ q, ∃ P, IsMatching n P ∧ P.card ≤ k ∧
      50 ^ k * (bad n W Fs P).card ≤ 49 ^ k * Fs.card := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, ?_⟩
    simp only [pow_zero, one_mul]
    exact Finset.card_filter_le _ _
  | succ k ih =>
    intro hk
    obtain ⟨P, hP, hPk, hbound⟩ := ih (by omega)
    have hW' : a + P.card * (2 * n + 1) ≤ W :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hW
    obtain ⟨P', hP', hP'card, hstep⟩ := greedy_step (Fs := Fs) hP ha hW' hna
    refine ⟨P', hP', by omega, ?_⟩
    calc 50 ^ (k + 1) * (bad n W Fs P').card = 50 ^ k * (50 * (bad n W Fs P').card) := by ring
      _ ≤ 50 ^ k * (49 * (bad n W Fs P).card) := Nat.mul_le_mul_left _ hstep
      _ = 49 * (50 ^ k * (bad n W Fs P).card) := by ring
      _ ≤ 49 * (49 ^ k * Fs.card) := Nat.mul_le_mul_left _ hbound
      _ = 49 ^ (k + 1) * Fs.card := by ring

private theorem nil_not_mem_formula {n : ℕ} (hn : 1 ≤ n) : ([] : CNFClause) ∉ formula n := by
  intro h
  simp only [formula, List.mem_append, placements, separateP, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at h
  rcases h with ⟨u, hu⟩ | ⟨_, _, _, hv⟩
  · have : (rowP n u).length = 0 := by rw [hu]; rfl
    simp [rowP] at this
    omega
  · simp at hv

private theorem two_le_length {n : ℕ} (hn : 1 ≤ n) {l : List CNFClause}
    (h : CNF.DAGDerivation (formula n) l) (hlast : l.getLast? = some []) : 2 ≤ l.length := by
  cases h with
  | nil => simp at hlast
  | @snoc l C hl hC =>
    cases l with
    | cons => simp
    | nil =>
      obtain rfl : C = [] := by simpa using hlast
      obtain h | ⟨_, _, _, h, _⟩ := hC
      · exact absurd h (nil_not_mem_formula hn)
      · simp at h

end Helpers

set_option linter.unusedVariables false in
/-- Haken's exponential resolution lower bound: there is a real constant `c > 0` such that,
for every `n ≥ 1`, every resolution refutation of the ordinary pigeonhole formula for
`n + 1` pigeons and `n` holes has at least `2 ^ (c * n)` clauses. A refutation is an ordered
sequence ending with the empty clause; each line is an input clause or the resolvent of two
earlier lines. Its length counts all lines, including input clauses, and earlier lines may
be reused.

Source: J. Nordström, *Computability and Complexity 2022/23*, Lecture 20 scribe notes
(scribe S. F. de Rezende), definitions (2.1a)–(2.1b) and Theorem 2.1:
https://jakobnordstrom.se/teaching/CoCo23/lecturenotes/ScribeNotesLec20.pdf. -/
public theorem exists_exponential_resolution_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (clauses : List CNFClause)
        (hderivation : CNF.DAGDerivation (formula n) clauses)
        (hlast : clauses.getLast? = some []),
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (clauses.length : ℝ)
    := by
  refine ⟨1 / 2800, by norm_num, ?_⟩
  intro n hn clauses hderivation hlast
  obtain ⟨q, hq⟩ : ∃ q, q = n / 40 := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hn40 : (n : ℝ) ≤ 40 := by exact_mod_cast (show n ≤ 40 by omega)
    calc (2 : ℝ) ^ (1 / 2800 * (n : ℝ)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
      _ ≤ clauses.length := by exact_mod_cast two_le_length hn hderivation hlast
  · have hnq : n ≤ 40 * q + 39 := by omega
    have hqn : 40 * q ≤ n := by omega
    have hW : 129 * q ^ 2 + q * (2 * n + 1) ≤ 2 * (12 * q) ^ 2 := by nlinarith
    have hna : n * (n + 1) ≤ 50 * (129 * q ^ 2) := by nlinarith
    obtain ⟨P, hP, hPcard, hbad⟩ := greedy clauses.toFinset (by positivity) hW hna q le_rfl
    obtain ⟨C, hC, hdisj, hwide⟩ := exists_wide_clause hP (T := 12 * q) (by omega)
      (by rw [card_free hP]; omega) hderivation (List.mem_of_getLast? hlast)
    have hCbad : C ∈ bad n (2 * (12 * q) ^ 2) clauses.toFinset P :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hC, hwide, hdisj⟩
    have hnat : 50 ^ q ≤ 49 ^ q * clauses.length :=
      (Nat.le_mul_of_pos_right _ (Finset.card_pos.2 ⟨C, hCbad⟩)).trans
        (hbad.trans (Nat.mul_le_mul_left _ (List.toFinset_card_le _)))
    have hn80 : (n : ℝ) ≤ 80 * q := by exact_mod_cast (show n ≤ 80 * q by omega)
    calc (2 : ℝ) ^ (1 / 2800 * (n : ℝ)) ≤ 2 ^ ((35 : ℝ)⁻¹ * q) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 ^ (35 : ℝ)⁻¹) ^ q := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (50 / 49) ^ q := pow_le_pow_left₀ (by positivity)
          ((Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2
            (by norm_num)) q
      _ ≤ clauses.length := by
          rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
          exact_mod_cast hnat

end Cslib.Logic.LegacyPL.Pigeonhole
