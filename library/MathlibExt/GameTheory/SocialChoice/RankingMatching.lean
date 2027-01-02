/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.DominationGraph
import Mathlib.Algebra.Order.Group.Int

/-!
# The ranking-matching lemma

For a finite voter set, a finite nonempty candidate set and a strict total ranking for each voter,
some candidate's domination graph
(`MathlibExt.GameTheory.SocialChoice.MetricDistortion.dominationGraph`) has a perfect matching,
and, for all nonnegative weights on the voters and on the candidates with equal totals, some
candidate admits a fractional perfect matching between voters and candidates that matches each
voter only to candidates the chosen candidate weakly defeats in that voter's ranking.

For zero total take the zero matching and any candidate. Otherwise choose a voter of positive
remaining weight and match it to its last-ranked candidate among those with positive remaining
weight. Subtract the smaller remaining weight from both. Each step removes at least one positive
weight; the last candidate used was available before every step, so every match respects the
required ranking. Taking voter weights one and candidate weights equal to first-choice counts gives
integral matches; pairing the voters assigned to each candidate with the voters ranking it first
then gives the required bijection.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)

variable {V C : Type*}

/-- In a strict total ranking, every nonempty finite set of candidates has a member that is ranked
last. -/
private theorem exists_last (r : StrictTotalOrder C) {T : Finset C} (hT : T.Nonempty) :
    ∃ c ∈ T, ∀ a ∈ T, a = c ∨ r.lt a c := by
  obtain ⟨c, hc, h⟩ := Matching.ManyToOne.exists_greatest
    (StrictTotalOrder.mk (fun a b => r.lt b a) (fun a => r.irrefl a)
      (fun h₁ h₂ => r.trans h₂ h₁) (fun h => (r.total h).symm)) hT
  exact ⟨c, hc, fun a ha => or_iff_not_imp_left.2 fun hne => h a ha hne⟩

/-- For finitely many voters and candidates, nonnegative voter and candidate weights with the same
positive total have a fractional perfect matching for some candidate `a` of positive weight. A
voter `v` sends weight to a candidate `c` only if `a` is `c` or `v` ranks `a` above `c`. -/
private theorem exists_greedy {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    [Fintype V] [Fintype C] (σ : Profile C V) (n : ℕ) (p : V → K) (q : C → K)
    (hn : (Finset.univ.filter fun v => 0 < p v).card + (Finset.univ.filter fun c => 0 < q c).card
      ≤ n)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ c, 0 ≤ q c) (h : ∑ v, p v = ∑ c, q c) (hpos : 0 < ∑ v, p v) :
    ∃ a : C, 0 < q a ∧ ∃ w : V → C → K, (∀ v c, 0 ≤ w v c) ∧
      (∀ v c, w v c ≠ 0 → a = c ∨ (σ v).lt a c) ∧
      (∀ v, ∑ c, w v c = p v) ∧ ∀ c, ∑ v, w v c = q c := by
  classical
  induction n generalizing p q with
  | zero =>
    obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : V => (0 : K))
      (g := p) (by simpa using hpos)
    have : v ∈ Finset.univ.filter fun v => 0 < p v := by simpa using hv
    have := Finset.card_pos.2 ⟨v, this⟩
    omega
  | succ n ih =>
    obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : V => (0 : K))
      (g := p) (by simpa using hpos)
    obtain ⟨d, -, hd⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : C => (0 : K))
      (g := q) (by simpa using h ▸ hpos)
    obtain ⟨c, hc, hlast⟩ := exists_last (σ v) (T := Finset.univ.filter fun c => 0 < q c)
      ⟨d, by simpa using hd⟩
    have hc : 0 < q c := (Finset.mem_filter.1 hc).2
    have hlast : ∀ a, 0 < q a → a = c ∨ (σ v).lt a c := fun a ha =>
      hlast a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
    let t := min (p v) (q c)
    have ht : 0 < t := lt_min hv hc
    let p' : V → K := fun u => p u - if u = v then t else 0
    let q' : C → K := fun e => q e - if e = c then t else 0
    have hp' : ∀ u, 0 ≤ p' u := fun u => by
      by_cases hu : u = v
      · simp only [p', hu, ite_true, sub_nonneg]
        exact min_le_left _ _
      · simpa [p', hu] using hp u
    have hq' : ∀ e, 0 ≤ q' e := fun e => by
      by_cases he : e = c
      · simp only [q', he, ite_true, sub_nonneg]
        exact min_le_right _ _
      · simpa [q', he] using hq e
    have hpp : ∀ u, 0 < p' u → 0 < p u := fun u hu =>
      hu.trans_le (sub_le_self _ (by split_ifs <;> [exact ht.le; exact le_rfl]))
    have hqq : ∀ e, 0 < q' e → 0 < q e := fun e he =>
      he.trans_le (sub_le_self _ (by split_ifs <;> [exact ht.le; exact le_rfl]))
    have h' : ∑ u, p' u = ∑ e, q' e := by
      simp [p', q', Finset.sum_sub_distrib, h]
    -- The weights of the greedy step, added to a matching of the remaining weights.
    have hadd : ∀ (a : C) (w : V → C → K), (a = c ∨ (σ v).lt a c) → (∀ u e, 0 ≤ w u e) →
        (∀ u e, w u e ≠ 0 → a = e ∨ (σ u).lt a e) → (∀ u, ∑ e, w u e = p' u) →
        (∀ e, ∑ u, w u e = q' e) → ∃ w : V → C → K, (∀ u e, 0 ≤ w u e) ∧
          (∀ u e, w u e ≠ 0 → a = e ∨ (σ u).lt a e) ∧ (∀ u, ∑ e, w u e = p u) ∧
          ∀ e, ∑ u, w u e = q e := by
      intro a w ha h₁ h₂ h₃ h₄
      refine ⟨fun u e => w u e + if u = v ∧ e = c then t else 0, fun u e => ?_, fun u e hne => ?_,
        fun u => ?_, fun e => ?_⟩
      · exact add_nonneg (h₁ u e) (by split_ifs <;> [exact ht.le; exact le_rfl])
      · by_cases hue : u = v ∧ e = c
        · rw [hue.1, hue.2]
          exact ha
        · simp only [hue, ite_false, add_zero] at hne
          exact h₂ u e hne
      · rw [Finset.sum_add_distrib, h₃]
        by_cases hu : u = v <;> simp [p', hu]
      · rw [Finset.sum_add_distrib, h₄]
        by_cases he : e = c <;> simp [q', he]
    rcases (Finset.sum_nonneg fun u _ => hp' u).eq_or_lt with h₀ | h₀
    · -- Nothing remains.
      have hp0 : ∀ u, p' u = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hp' u).1 h₀.symm u (Finset.mem_univ _)
      have hq0 : ∀ e, q' e = 0 := fun e =>
        (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hq' e).1 (h' ▸ h₀.symm) e (Finset.mem_univ _)
      exact ⟨c, hc, hadd c (fun _ _ => 0) (Or.inl rfl) (fun _ _ => le_rfl)
        (fun _ _ hne => absurd rfl hne) (fun u => by simp [hp0]) fun e => by simp [hq0]⟩
    · have hcard : (Finset.univ.filter fun u => 0 < p' u).card +
          (Finset.univ.filter fun e => 0 < q' e).card ≤ n := by
        have s₁ : (Finset.univ.filter fun u => 0 < p' u) ⊆ Finset.univ.filter fun u => 0 < p u :=
          Finset.monotone_filter_right _ fun u _ hu => hpp u hu
        have s₂ : (Finset.univ.filter fun e => 0 < q' e) ⊆ Finset.univ.filter fun e => 0 < q e :=
          Finset.monotone_filter_right _ fun e _ he => hqq e he
        have c₁ := Finset.card_le_card s₁
        have c₂ := Finset.card_le_card s₂
        rcases min_choice (p v) (q c) with hm | hm
        · have : (Finset.univ.filter fun u => 0 < p' u).card <
              (Finset.univ.filter fun u => 0 < p u).card :=
            Finset.card_lt_card ⟨s₁, fun hs => by
              have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
              simp [p', t, hm] at this⟩
          omega
        · have : (Finset.univ.filter fun e => 0 < q' e).card <
              (Finset.univ.filter fun e => 0 < q e).card :=
            Finset.card_lt_card ⟨s₂, fun hs => by
              have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)
              simp [q', t, hm] at this⟩
          omega
      obtain ⟨a, ha, w, h₁, h₂, h₃, h₄⟩ := ih p' q' hcard hp' hq' h' h₀
      exact ⟨a, hqq a ha, hadd a w (hlast a (hqq a ha)) h₁ h₂ h₃ h₄⟩

/-- For finitely many voters and finitely many candidates, at least one of them, nonnegative voter
and candidate weights with the same total have a fractional perfect matching for some candidate
`a`. A voter `v` sends weight to a candidate `c` only if `a` is `c` or `v` ranks `a` above `c`. -/
private theorem exists_matching {K : Type*} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] [Fintype V] [Fintype C] [Nonempty C] (σ : Profile C V) (p : V → K)
    (q : C → K) (hp : ∀ v, 0 ≤ p v) (hq : ∀ c, 0 ≤ q c) (h : ∑ v, p v = ∑ c, q c) :
    ∃ a : C, ∃ w : V → C → K, (∀ v c, 0 ≤ w v c) ∧
      (∀ v c, w v c ≠ 0 → a = c ∨ (σ v).lt a c) ∧
      (∀ v, ∑ c, w v c = p v) ∧ ∀ c, ∑ v, w v c = q c := by
  rcases (Finset.sum_nonneg fun v _ => hp v).eq_or_lt with h₀ | h₀
  · have hp0 : ∀ v, p v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hp v).1 h₀.symm v (Finset.mem_univ _)
    have hq0 : ∀ c, q c = 0 := fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hq c).1 (h ▸ h₀.symm) c (Finset.mem_univ _)
    exact ⟨Classical.arbitrary C, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ hne => absurd rfl hne,
      fun v => by simp [hp0], fun c => by simp [hq0]⟩
  · obtain ⟨a, -, ha⟩ := exists_greedy σ _ p q le_rfl hp hq h h₀
    exact ⟨a, ha⟩

/-- **Ranking-matching lemma: some candidate has a perfectly matchable domination graph.** For a
finite type $V$ of voters, finitely many candidates $C$ (at least one) and a ranking profile
$\sigma$, giving each voter $v$ a strict total ranking $\succ_v$ of $C$, write $a \succeq_v c$ for
$a = c$ or $a \succ_v c$, and let $\mathrm{top}(v)$ be the candidate that $v$ ranks first.

1. Some candidate $a$ has a domination graph $G_\sigma(a)$ with a perfect matching, where
   $G_\sigma(a)$ is the bipartite graph on two copies of $V$ with an edge between $v$ on the left
   and $v'$ on the right exactly when $a \succeq_v \mathrm{top}(v')$.
2. For all weights $p : V \to \mathbb{R}$ and $q : C \to \mathbb{R}$, nonnegative, with
   $\sum_{v \in V} p(v) = \sum_{c \in C} q(c)$, some candidate $a$ admits a fractional perfect
   matching between the voters, with weights $p$, and the candidates, with weights $q$, in which
   each voter $v$ is matched only to candidates $c$ with $a \succeq_v c$: there are weights
   $w(v, c) \ge 0$, with $w(v, c) = 0$ unless $a \succeq_v c$, such that
   $\sum_{c \in C} w(v, c) = p(v)$ for every voter $v$ and $\sum_{v \in V} w(v, c) = q(c)$ for
   every candidate $c$.

Source: V. Gkatzelis, D. Halpern and N. Shah, *Resolving the optimal metric distortion
conjecture*, FOCS 2020 (not read; unverified), read in arXiv:2004.07447v2: the second clause is
Lemma 2, the ranking-matching lemma (Section 3, p. 6), with the $(p, q)$-domination graph and its
fractional perfect matchings of Definitions 1 and 2 (Section 3, p. 5), stated there for weights
on the voters and on the candidates that each sum to $1$; the first clause is Corollary 1
(Section 3.1, p. 9), with the integral domination graph of Definition 5 (p. 9). The source states
both for a finite set of voters and a finite set of candidates, and does not prove the second
clause for weights with a common total other than $1$. -/
theorem exists_isPerfectMatching_and_exists_fractionalPerfectMatching [Fintype V]
    [Fintype C] [Nonempty C] (σ : Profile C V) :
    (∃ a : C, ∃ M : (dominationGraph σ a).Subgraph, M.IsPerfectMatching) ∧
      ∀ (p : V → ℝ) (q : C → ℝ), (∀ v, 0 ≤ p v) → (∀ c, 0 ≤ q c) → ∑ v, p v = ∑ c, q c →
        ∃ a : C, ∃ w : V → C → ℝ, (∀ v c, 0 ≤ w v c) ∧
          (∀ v c, w v c ≠ 0 → a = c ∨ (σ v).lt a c) ∧
          (∀ v, ∑ c, w v c = p v) ∧ ∀ c, ∑ v, w v c = q c := by
  classical
  refine ⟨?_, fun p q hp hq h => exists_matching σ p q hp hq h⟩
  -- Weight one for each voter, and for each candidate the number of voters that rank it first.
  have hfib : ∀ f : V → C, ∀ c, ((Finset.univ.filter fun v => f v = c).card : ℤ) =
      ∑ v, if f v = c then 1 else 0 := fun f c => by
    rw [Finset.card_filter]
    push_cast
    rfl
  obtain ⟨a, w, h₁, h₂, h₃, h₄⟩ := exists_matching σ (fun _ => (1 : ℤ))
    (fun c => ((Finset.univ.filter fun v => topChoice σ v = c).card : ℤ)) (fun _ => zero_le_one)
    (fun _ => Int.natCast_nonneg _) (by
      simp only [hfib]
      rw [Finset.sum_comm]
      simp)
  -- Each voter is matched to one candidate, with weight one.
  have hex : ∀ v, ∃ c, ∀ e, w v e = if c = e then 1 else 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : C => (0 : ℤ)) (g := w v) (by simp [h₃])
    have hsum := h₃ v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hsum
    have hrest := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ.erase c) => h₁ v e
    have hzero : ∑ e ∈ Finset.univ.erase c, w v e = 0 := by omega
    refine ⟨c, fun e => ?_⟩
    by_cases he : c = e
    · subst he
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right he]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => h₁ v e).1 hzero e
        (Finset.mem_erase.2 ⟨fun h => he h.symm, Finset.mem_univ _⟩)
  choose f hf using hex
  have hcard : ∀ c, (Finset.univ.filter fun v => f v = c).card =
      (Finset.univ.filter fun v => topChoice σ v = c).card := fun c => by
    have := h₄ c
    simp only [hf] at this
    rw [← hfib] at this
    exact_mod_cast this
  have hequiv : ∀ c, Nonempty ({v // f v = c} ≃ {v // topChoice σ v = c}) := fun c =>
    Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype, hcard])
  let π : V ≃ V := Equiv.ofFiberEquiv fun c => (hequiv c).some
  have hπ : ∀ v, topChoice σ (π v) = f v := fun v => Equiv.ofFiberEquiv_map _ v
  obtain ⟨M, hM, -⟩ := (exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching σ a).2 π
    fun v => by
      rw [hπ]
      exact h₂ v (f v) (by simp [hf])
  exact ⟨a, M, hM⟩

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
