/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.RelSeries
public import MathlibExt.GroupTheory.ZassenhausButterfly
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Schreier refinement theorem

## Main statements

* `WantedExt.GroupTheory.SchreierRefinementWanted.schreier_refinement`.
-/

namespace WantedExt.GroupTheory.SchreierRefinementWanted

variable {G : Type*} [Group G]

-- The terms of a series of length `n`, continued by `⊥` past the last term.
private def extend (n : ℕ) (f : Fin (n + 1) → Subgroup G) (i : ℕ) : Subgroup G :=
  if h : i ≤ n then f ⟨i, Nat.lt_succ_of_le h⟩ else ⊥

private theorem extend_of_le {n : ℕ} (f : Fin (n + 1) → Subgroup G) {i : ℕ} (hi : i ≤ n) :
    extend n f i = f ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

private theorem extend_of_lt {n : ℕ} (f : Fin (n + 1) → Subgroup G) {i : ℕ} (hi : n < i) :
    extend n f i = ⊥ :=
  dite_eq_right (by omega)

-- A subnormal series, indexed by the natural numbers, that starts at `⊤` and is `⊥` at `n`.
private abbrev IsSeries (s : ℕ → Subgroup G) (n : ℕ) : Prop :=
  (∀ i, s (i + 1) ≤ s i ∧ ((s (i + 1)).subgroupOf (s i)).Normal) ∧ s 0 = ⊤ ∧ s n = ⊥

private theorem extend_series {n : ℕ} {f : Fin (n + 1) → Subgroup G}
    (hf : ∀ i : Fin n, f i.succ ≤ f i.castSucc ∧ ((f i.succ).subgroupOf (f i.castSucc)).Normal)
    (h0 : f 0 = ⊤) (hn : f (Fin.last n) = ⊥) : IsSeries (extend n f) n := by
  refine ⟨fun i ↦ ?_, (extend_of_le f (Nat.zero_le _)).trans h0, (extend_of_le f le_rfl).trans hn⟩
  by_cases hi : i < n
  · rw [extend_of_le f (by omega : i + 1 ≤ n), extend_of_le f hi.le]
    exact hf ⟨i, hi⟩
  · rw [extend_of_lt f (by omega : n < i + 1), Subgroup.bot_subgroupOf]
    exact ⟨bot_le, inferInstance⟩

private theorem extend_normal {n : ℕ} {f : Fin (n + 1) → Subgroup G} (hf : ∀ i, (f i).Normal)
    (i : ℕ) : (extend n f i).Normal := by
  unfold extend
  split_ifs
  · exact hf _
  · infer_instance

-- The refinement of `s` by `t`: block `a`, of length `m`, runs from `s a` down to `s (a + 1)`
-- through the terms `s (a + 1) ⊔ (s a ⊓ t b)`.
private def refined (s t : ℕ → Subgroup G) (m k : ℕ) : Subgroup G :=
  s (k / m + 1) ⊔ (s (k / m) ⊓ t (k % m))

variable {s t : ℕ → Subgroup G} {m n : ℕ}

private theorem refined_mul (hs : IsSeries s n) (ht : IsSeries t m) (i : ℕ) :
    refined s t m (i * m) = s i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- a series of length zero forces the group to be trivial
    exact (subsingleton_of_bot_eq_top (ht.2.2.symm.trans ht.2.1)).elim _ _
  · rw [refined, Nat.mul_div_cancel i hm, Nat.mul_mod_left, ht.2.1, inf_top_eq,
      sup_eq_right.mpr (hs.1 i).1]

private theorem refined_succ (hm : 0 < m) (hs : IsSeries s n) (ht : IsSeries t m) (k : ℕ) :
    refined s t m (k + 1) = s (k / m + 1) ⊔ (s (k / m) ⊓ t (k % m + 1)) := by
  have hk : k + 1 = (k % m + 1) + m * (k / m) := by
    have := Nat.mod_add_div k m
    omega
  rw [refined, hk, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (k % m + 1) m with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, zero_add]
  · have he : k % m + 1 = m := le_antisymm (Nat.mod_lt k hm) h
    rw [he, Nat.div_self hm, Nat.mod_self, ht.2.1, ht.2.2, inf_top_eq, inf_bot_eq,
      sup_bot_eq, add_comm 1 (k / m), sup_eq_right.mpr (hs.1 _).1]

private theorem refined_step (hm : 0 < m) (hs : IsSeries s n) (ht : IsSeries t m) (k : ℕ) :
    refined s t m (k + 1) ≤ refined s t m k ∧
      ((refined s t m (k + 1)).subgroupOf (refined s t m k)).Normal := by
  rw [refined_succ hm hs ht]
  have := (hs.1 (k / m)).2
  have := (ht.1 (k % m)).2
  exact ⟨sup_le_sup_left (inf_le_inf_left _ (ht.1 _).1) _,
    (Subgroup.zassenhaus_butterfly (hs.1 (k / m)).1 (ht.1 (k % m)).1).choose⟩

private theorem refined_normal (hs : ∀ i, (s i).Normal)
    (ht : ∀ j, (t j).Normal) (m k : ℕ) : (refined s t m k).Normal := by
  have := hs (k / m + 1)
  have := hs (k / m)
  have := ht (k % m)
  unfold refined
  infer_instance

-- Factor `k = a * m + b` of the refinement of `s` by `t` is isomorphic to factor
-- `l = b * n + a` of the refinement of `t` by `s`, by the butterfly lemma.
private theorem refined_factor (hm : 0 < m) (hn : 0 < n) (hs : IsSeries s n) (ht : IsSeries t m)
    {k : ℕ} (hk : k < n * m) {l : ℕ} (hl : l = k / m + n * (k % m))
    (h₁ : ((refined s t m (k + 1)).subgroupOf (refined s t m k)).Normal)
    (h₂ : ((refined t s n (l + 1)).subgroupOf (refined t s n l)).Normal) :
    (Nontrivial (refined s t m k ⧸ (refined s t m (k + 1)).subgroupOf (refined s t m k)) ↔
      Nontrivial (refined t s n l ⧸ (refined t s n (l + 1)).subgroupOf (refined t s n l))) ∧
    Nonempty (refined s t m k ⧸ (refined s t m (k + 1)).subgroupOf (refined s t m k) ≃*
      refined t s n l ⧸ (refined t s n (l + 1)).subgroupOf (refined t s n l)) := by
  have ha : k / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hk
  have hlb : l / n = k % m := by rw [hl, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, zero_add]
  have hla : l % n = k / m := by rw [hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have := (hs.1 (k / m)).2
  have := (ht.1 (k % m)).2
  revert h₁ h₂
  rw [refined_succ hm hs ht k, refined_succ hn ht hs l, refined, refined, hlb, hla,
    inf_comm (t (k % m)), inf_comm (t (k % m))]
  intro _ _
  let e := Subgroup.zassenhausButterflyEquiv (hs.1 (k / m)).1 (ht.1 (k % m)).1
  exact ⟨e.toEquiv.nontrivial_congr, ⟨e⟩⟩

/-- **Schreier refinement theorem.** Let $G$ be a group. A subnormal series is a finite
chain $G = G_0 \supseteq \cdots \supseteq G_n = 1$ with each $G_{i+1}$ normal in $G_i$;
repeated terms are allowed, and its factors are $G_i/G_{i+1}$. A refinement is a subnormal
series containing every original term. Two series are equivalent when there is a bijection
between their nontrivial factor occurrences under which corresponding factors are isomorphic.
Any two subnormal series of $G$ have equivalent refinements. The same holds for normal series,
whose terms are all normal in $G$, with refinements that are normal series.

Sources: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Subnormal Series", p. 87,
https://www.jmilne.org/math/CourseNotes/GT.pdf; R. Gardner, *Modern Algebra*, Section II.8,
Lemma II.8.8 and Theorem II.8.10,
https://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf. -/
public theorem schreier_refinement (G : Type*) [Group G] (normal : Bool) :
    let r : SetRel (Subgroup G) (Subgroup G) :=
      {p | p.2 ≤ p.1 ∧ (p.2.subgroupOf p.1).Normal}
    let Series := {S : RelSeries r // S.head = ⊤ ∧ S.last = ⊥ ∧
      (normal = true → ∀ i : Fin (S.length + 1), (S i).Normal)}
    let factor := fun (S : Series) (i : Fin S.val.length) =>
      S.val i.castSucc ⧸ (S.val i.succ).subgroupOf (S.val i.castSucc)
    let nontrivial := fun (S : Series) =>
      {i : Fin S.val.length // Nontrivial (factor S i)}
    ∀ S T : Series, ∃ S' T' : Series,
      (∀ i : Fin (S.val.length + 1), ∃ j : Fin (S'.val.length + 1), S'.val j = S.val i) ∧
      (∀ i : Fin (T.val.length + 1), ∃ j : Fin (T'.val.length + 1), T'.val j = T.val i) ∧
      ∃ e : nontrivial S' ≃ nontrivial T', ∀ i : nontrivial S',
        letI := (S'.val.step i.val).2
        letI := (T'.val.step (e i).val).2
        Nonempty (factor S' i.val ≃* factor T' (e i).val) := by
  intro r Series factor nontrivial S T
  let s (S : Series) := extend S.val.length ⇑S.val
  have hs (S : Series) : IsSeries (s S) S.val.length :=
    extend_series (fun i ↦ S.val.step i) S.2.1 S.2.2.1
  have pos {a b : ℕ} (k : Fin (a * b)) : 0 < a ∧ 0 < b := by
    simpa [Nat.pos_iff_ne_zero] using k.pos.ne'
  -- The refinement of `S` by `T`, which contains every term of `S`.
  let R (S T : Series) : Series := ⟨⟨S.val.length * T.val.length,
      fun k ↦ refined (s S) (s T) T.val.length k, fun k ↦ refined_step (pos k).2 (hs S) (hs T) k⟩,
    by simp [RelSeries.head, refined, (hs _).2.1], (refined_mul (hs S) (hs T) _).trans (hs S).2.2,
    fun hN k ↦ refined_normal (extend_normal (S.2.2.2 hN)) (extend_normal (T.2.2.2 hN)) _ _⟩
  have hR (S T : Series) (i : Fin (S.val.length + 1)) :
      ∃ j : Fin ((R S T).val.length + 1), (R S T).val j = S.val i :=
    ⟨⟨i * T.val.length, Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2))⟩,
      (refined_mul (hs S) (hs T) i).trans (extend_of_le _ (Nat.le_of_lt_succ i.2))⟩
  let σ : Fin (S.val.length * T.val.length) ≃ Fin (T.val.length * S.val.length) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  have hσ (k) := refined_factor (pos k).2 (pos k).1 (hs S) (hs T) k.2 rfl
    ((R S T).val.step k).2 ((R T S).val.step (σ k)).2
  exact ⟨R S T, R T S, hR S T, hR T S, σ.subtypeEquiv fun k ↦ (hσ k).1, fun i ↦ (hσ i.val).2⟩

end WantedExt.GroupTheory.SchreierRefinementWanted
