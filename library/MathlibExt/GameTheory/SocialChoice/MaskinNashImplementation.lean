/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.NashImplementation
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Maskin's Nash implementation theorem

Which social choice correspondences are the Nash equilibrium outcomes of some mechanism? For pure
Nash implementation, Maskin monotonicity is necessary. For a finite set of at least three agents
with decidable equality and a nonempty alternative set, it is sufficient together with no veto
power.

* `isMaskinMonotonic_of_isNashImplementable`: for agents with decidable equality, a Nash
  implementable correspondence, on any domain and with messages in any universe, is Maskin
  monotonic.
* `Message`, `maskinOutcome`, `maskinMechanism`: Maskin's mechanism, in which every agent
  announces a profile of the domain, an alternative and a natural number, with its three rules.
* `isNashImplementable_of_isMaskinMonotonic_of_hasNoVetoPower`: for a finite set of at least three
  agents with decidable equality and a nonempty set of alternatives, a Maskin monotonic
  correspondence with no veto power on any domain is Nash implementable, by Maskin's mechanism
  when the domain is nonempty.

**Reading.** For a finite set of at least three agents and a nonempty domain, unanimous truthful
announcements of a chosen alternative form a pure Nash equilibrium: any deviation gives an
alternative weakly below it in the deviator's true order. At a Rule 1 equilibrium the agents
announce the same admissible triple. Deviations test every alternative in its announced lower
contour sets, including ties; these sets are contained in the true lower contour sets, so Maskin
monotonicity applies. At Rule 2 or Rule 3 equilibria, all agents but possibly one can obtain any
alternative by bidding strictly more than every old integer. No veto power then applies. With at
least three agents, the Rule 2 common message and dissenter are unique.

## References

* E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies 66 (1999).
* E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice and Welfare,
  Volume 1, North-Holland (2002).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.NashImplementation

open MathlibExt.Economics (Preference)

universe u v w

/-- **For a set of agents with decidable equality, a set of alternatives and a social choice
correspondence on any domain of profiles of preferences, if the correspondence is Nash
implementable, with messages in any universe, it is Maskin monotonic.**

Source: in substance, E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies
66 (1999); E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice and
Welfare, Volume 1, North-Holland (2002). -/
theorem isMaskinMonotonic_of_isNashImplementable {N : Type v} [DecidableEq N] {A : Type u}
    {D : Set (N → Preference A)} {F : SocialChoiceCorrespondence D}
    (h : IsNashImplementable.{u, v, w} F) : IsMaskinMonotonic F := by
  obtain ⟨Γ, hΓ⟩ := h
  intro R hR R' hR' a ha hL
  rw [← hΓ R hR] at ha
  obtain ⟨m, hm, rfl⟩ := ha
  rw [← hΓ R' hR']
  exact ⟨m, fun i m' => hL i (hm i m'), rfl⟩

variable {N : Type v} [Fintype N] [DecidableEq N] {A : Type u} {D : Set (N → Preference A)}
  (F : SocialChoiceCorrespondence D)

/-- **The messages of Maskin's mechanism are the triples $(R, a, k)$ of a profile $R$ of the domain,
an alternative $a$ and a natural number $k$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
abbrev Message (D : Set (N → Preference A)) : Type (max u v) := {R // R ∈ D} × A × ℕ

open Classical in
/-- **The outcome of Maskin's mechanism follows three rules. If all agents announce the same triple
$(R, a, k)$ with $a \in F(R)$, the outcome is $a$. Otherwise, if all agents but one,
$j$, announce such a
triple and $j$ announces another one, with alternative $a^j$, the outcome is $a^j$ when
$a \mathrel{R_j} a^j$ at the announced profile $R$, and $a$ otherwise. In every other case the
outcome is the alternative announced by an agent who announces the largest integer, and $a_0$ if no
agent does. When the agent $j$, the triple of a rule or the agent with the largest integer is not
unique, for instance with fewer than three agents, one of them is fixed by a choice.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
noncomputable def maskinOutcome (a₀ : A) (m : N → Message D) : A :=
  if h1 : ∃ x : Message D, (∀ i, m i = x) ∧ x.2.1 ∈ F.F x.1.1 then (Classical.choose h1).2.1
  else if h2 : ∃ p : N × Message D, (∀ i, i ≠ p.1 → m i = p.2) ∧ m p.1 ≠ p.2 ∧
      p.2.2.1 ∈ F.F p.2.1.1 then
    if ((Classical.choose h2).2.1.1 (Classical.choose h2).1).R (Classical.choose h2).2.2.1
        (m (Classical.choose h2).1).2.1 then
      (m (Classical.choose h2).1).2.1
    else (Classical.choose h2).2.2.1
  else if h3 : ∃ i : N, ∀ k, (m k).2.2 ≤ (m i).2.2 then (m (Classical.choose h3)).2.1
  else a₀

variable {F}

omit [DecidableEq N] in
-- With at least three agents, two agents and a third one different from both exist.
private theorem exists_ne_ne (hn : 3 ≤ Fintype.card N) (i j : N) : ∃ k, k ≠ i ∧ k ≠ j := by
  apply ENat.exists_ne_ne_of_three_le _ i j
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast hn

omit [DecidableEq N] in
-- At least three agents make a nonempty set of agents.
private theorem nonempty_of_three (hn : 3 ≤ Fintype.card N) : Nonempty N :=
  Fintype.card_pos_iff.1 (by omega)

omit [DecidableEq N] in
-- Rule 1: unanimous messages give their alternative.
private theorem maskinOutcome_of_rule1 (hn : 3 ≤ Fintype.card N) (a₀ : A) {m : N → Message D}
    {x : Message D} (hx : ∀ i, m i = x) (hF : x.2.1 ∈ F.F x.1.1) :
    maskinOutcome F a₀ m = x.2.1 := by
  have h1 : ∃ y : Message D, (∀ i, m i = y) ∧ y.2.1 ∈ F.F y.1.1 := ⟨x, hx, hF⟩
  unfold maskinOutcome
  rw [dite_eq_left_of_eq_true (eq_true h1)]
  have := (Classical.choose_spec h1).1 (nonempty_of_three hn).some
  rw [hx] at this
  rw [← this]

omit [DecidableEq N] in
open Classical in
-- Rule 2: messages unanimous but for one agent give the dissenter's alternative when it is in
-- the dissenter's announced lower contour set.
private theorem maskinOutcome_of_rule2 (hn : 3 ≤ Fintype.card N) (a₀ : A) {m : N → Message D}
    {j : N}
    {x : Message D} (hx : ∀ i, i ≠ j → m i = x) (hj : m j ≠ x) (hF : x.2.1 ∈ F.F x.1.1) :
    maskinOutcome F a₀ m = if (x.1.1 j).R x.2.1 (m j).2.1 then (m j).2.1 else x.2.1 := by
  have hn1 : ¬∃ y : Message D, (∀ i, m i = y) ∧ y.2.1 ∈ F.F y.1.1 := by
    rintro ⟨y, hy, -⟩
    obtain ⟨k, hkj, -⟩ := exists_ne_ne hn j j
    exact hj ((hy j).trans ((hy k).symm.trans (hx k hkj)))
  have h2 : ∃ p : N × Message D, (∀ i, i ≠ p.1 → m i = p.2) ∧ m p.1 ≠ p.2 ∧
      p.2.2.1 ∈ F.F p.2.1.1 := ⟨(j, x), hx, hj, hF⟩
  unfold maskinOutcome
  rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)]
  obtain ⟨hx', hj', -⟩ := Classical.choose_spec h2
  have hjj : (Classical.choose h2).1 = j := by
    by_contra hne
    obtain ⟨k, hkj, hkj'⟩ := exists_ne_ne hn j (Classical.choose h2).1
    exact hj' ((hx _ hne).trans ((hx k hkj).symm.trans (hx' k hkj')))
  have hxx : (Classical.choose h2).2 = x := by
    obtain ⟨k, hkj, -⟩ := exists_ne_ne hn j j
    rw [← hx k hkj, ← hx' k (hjj ▸ hkj)]
  have hp : Classical.choose h2 = (j, x) := Prod.ext hjj hxx
  rw [hp]

omit [DecidableEq N] in
-- Rule 3: otherwise an agent who announces the largest integer, alone, gets the alternative they
-- announce.
private theorem maskinOutcome_of_rule3 (a₀ : A) {m : N → Message D} {i : N}
    (h1 : ¬∃ y : Message D, (∀ k, m k = y) ∧ y.2.1 ∈ F.F y.1.1)
    (h2 : ¬∃ p : N × Message D, (∀ k, k ≠ p.1 → m k = p.2) ∧ m p.1 ≠ p.2 ∧
      p.2.2.1 ∈ F.F p.2.1.1)
    (hi : ∀ k, k ≠ i → (m k).2.2 < (m i).2.2) : maskinOutcome F a₀ m = (m i).2.1 := by
  have h3 : ∃ c : N, ∀ k, (m k).2.2 ≤ (m c).2.2 :=
    ⟨i, fun k => (eq_or_ne k i).elim (fun hk => hk ▸ le_rfl) fun hk => (hi k hk).le⟩
  unfold maskinOutcome
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
    dite_eq_left_of_eq_true (eq_true h3)]
  have hc := Classical.choose_spec h3
  by_contra hne
  have hci : Classical.choose h3 ≠ i := fun h => hne (by rw [h])
  exact absurd (hc i) (not_le.2 (hi _ hci))

-- A deviation to a message with an integer larger than every announced one gives the deviator
-- the alternative of that message, unless the other agents agree on a message whose
-- alternative is chosen at its profile.
private theorem maskinOutcome_update (hn : 3 ≤ Fintype.card N) (a₀ : A) {m : N → Message D} (i : N)
    (r : {R // R ∈ D}) (b : A) {K : ℕ} (hK : ∀ k, (m k).2.2 < K)
    (hH : ∀ y : Message D, (∀ k, k ≠ i → m k = y) → y.2.1 ∈ F.F y.1.1 → False) :
    maskinOutcome F a₀ (Function.update m i (r, b, K)) = b := by
  set m' := Function.update m i (r, b, K)
  have hm'i : m' i = (r, b, K) := Function.update_self _ _ _
  have hm'k : ∀ k, k ≠ i → m' k = m k := fun k hk => Function.update_of_ne hk _ _
  have h1 : ¬∃ y : Message D, (∀ k, m' k = y) ∧ y.2.1 ∈ F.F y.1.1 := by
    rintro ⟨y, hy, -⟩
    obtain ⟨k, hki, -⟩ := exists_ne_ne hn i i
    have h := (hy k).trans (hy i).symm
    rw [hm'k k hki, hm'i] at h
    exact absurd (hK k) (by rw [h]; exact lt_irrefl K)
  have h2 : ¬∃ p : N × Message D, (∀ k, k ≠ p.1 → m' k = p.2) ∧ m' p.1 ≠ p.2 ∧
      p.2.2.1 ∈ F.F p.2.1.1 := by
    rintro ⟨⟨j', y⟩, hy, -, hF⟩
    by_cases hji : j' = i
    · subst hji
      exact hH y (fun k hk => (hm'k k hk).symm.trans (hy k hk)) hF
    · obtain ⟨k, hki, hkj⟩ := exists_ne_ne hn i j'
      have h := (hy k hkj).trans (hy i (Ne.symm hji)).symm
      rw [hm'k k hki, hm'i] at h
      exact absurd (hK k) (by rw [h]; exact lt_irrefl K)
  rw [maskinOutcome_of_rule3 a₀ h1 h2 (i := i) fun k hk => by rw [hm'k k hk, hm'i]; exact hK k,
    hm'i]

/-- **Maskin's mechanism for a social choice correspondence $F$ on a domain, given a profile of the
domain and an alternative $a_0$, gives every agent
the triples of a profile of the domain, an alternative and a natural number as messages, with the
outcome of the three rules for $F$ and $a_0$.**

Source: in substance, E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice
and Welfare, Volume 1, North-Holland (2002). Introduced here as notation. -/
noncomputable def maskinMechanism (F : SocialChoiceCorrespondence D) (a₀ : A)
    (r₀ : {R // R ∈ D}) : Mechanism.{u, v, max u v} N A where
  M _ := Message D
  nonempty _ := ⟨(r₀, a₀, 0)⟩
  g := maskinOutcome F a₀

omit [DecidableEq N] in
-- An integer larger than every integer of a message profile.
private theorem lt_bound (m : N → Message D) (k : N) :
    (m k).2.2 < ∑ l, (m l).2.2 + 1 :=
  Nat.lt_succ_of_le (Finset.single_le_sum (f := fun l => (m l).2.2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k))

/-- **For a finite set of at least three agents with decidable equality, a nonempty set of
alternatives and a social choice correspondence on any domain of profiles of preferences, if the
correspondence is Maskin monotonic and has no veto power, it is Nash implementable, with messages
in the universe of the agents and the alternatives.**

Source: in substance, E. Maskin, Nash equilibrium and welfare optimality, Review of Economic Studies
66 (1999); E. Maskin and T. Sjöström, Implementation theory, in Handbook of Social Choice and
Welfare, Volume 1, North-Holland (2002). -/
theorem isNashImplementable_of_isMaskinMonotonic_of_hasNoVetoPower [Nonempty A]
    (hn : 3 ≤ Fintype.card N) (hmon : IsMaskinMonotonic F) (hveto : HasNoVetoPower F) :
    IsNashImplementable.{u, v, max u v} F := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  rcases D.eq_empty_or_nonempty with hD | ⟨R₀, hR₀⟩
  · refine ⟨⟨fun _ => PUnit, fun _ => ⟨PUnit.unit⟩, fun _ => a₀⟩, fun R hR => ?_⟩
    rw [hD] at hR
    exact hR.elim
  refine ⟨maskinMechanism F a₀ ⟨R₀, hR₀⟩, fun R hR => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    change N → Message D at m
    change maskinOutcome F a₀ m ∈ F.F R
    -- every agent who can obtain any alternative ranks the outcome highest
    have htop : ∀ i, (∀ y : Message D, (∀ k, k ≠ i → m k = y) → y.2.1 ∈ F.F y.1.1 → False) →
        ∀ b, (R i).R (maskinOutcome F a₀ m) b := fun i hH b => by
      have := hm i (⟨R₀, hR₀⟩, b, ∑ l, (m l).2.2 + 1)
      change (R i).R (maskinOutcome F a₀ m)
        (maskinOutcome F a₀ (Function.update m i (⟨R₀, hR₀⟩, b, ∑ l, (m l).2.2 + 1))) at this
      rwa [maskinOutcome_update hn a₀ i _ b (lt_bound m) hH] at this
    by_cases h1 : ∃ y : Message D, (∀ k, m k = y) ∧ y.2.1 ∈ F.F y.1.1
    · -- Rule 1: Maskin monotonicity
      obtain ⟨x, hx, hF⟩ := h1
      rw [maskinOutcome_of_rule1 hn a₀ hx hF]
      refine hmon x.1.1 x.1.2 R hR x.2.1 hF fun j b hb => ?_
      by_cases hba : b = x.2.1
      · rw [hba]
        exact mem_lowerContour_self _ _
      have hdev := hm j (x.1, b, x.2.2)
      change (R j).R (maskinOutcome F a₀ m)
        (maskinOutcome F a₀ (Function.update m j (x.1, b, x.2.2))) at hdev
      have hne : Function.update m j (x.1, b, x.2.2) j ≠ x := by
        rw [Function.update_self]
        intro h
        exact hba (congrArg (fun y : Message D => y.2.1) h)
      rw [maskinOutcome_of_rule1 hn a₀ hx hF, maskinOutcome_of_rule2 hn a₀
        (fun k hk => by rw [Function.update_of_ne hk]; exact hx k) hne hF,
        Function.update_self] at hdev
      change (x.1.1 j).R x.2.1 b at hb
      rw [ite_eq_left hb] at hdev
      exact hdev
    by_cases h2 : ∃ p : N × Message D, (∀ k, k ≠ p.1 → m k = p.2) ∧ m p.1 ≠ p.2 ∧
        p.2.2.1 ∈ F.F p.2.1.1
    · -- Rule 2: every agent but the dissenter can obtain any alternative
      obtain ⟨⟨j, x⟩, hx, hj, -⟩ := h2
      refine hveto R hR _ j fun i hij b => htop i (fun y hy _ => ?_) b
      obtain ⟨k, hki, hkj⟩ := exists_ne_ne hn i j
      exact hj ((hy j (Ne.symm hij)).trans ((hy k hki).symm.trans (hx k hkj)))
    · -- Rule 3: every agent can obtain any alternative
      refine hveto R hR _ (nonempty_of_three hn).some fun i _ b =>
        htop i (fun y hy hF => ?_) b
      by_cases hmi : m i = y
      · exact h1 ⟨y, fun k => (eq_or_ne k i).elim (fun hk => hk ▸ hmi) (hy k), hF⟩
      · exact h2 ⟨(i, y), hy, hmi, hF⟩
  · -- every chosen alternative is a Nash equilibrium outcome of truthful unanimous messages
    intro a ha
    set x : Message D := (⟨R, hR⟩, a, 0)
    refine ⟨fun _ => x, fun j m' => ?_, maskinOutcome_of_rule1 hn a₀ (fun _ => rfl) ha⟩
    change Message D at m'
    change (R j).R (maskinOutcome F a₀ fun _ => x)
      (maskinOutcome F a₀ (Function.update (fun _ => x) j m'))
    rw [maskinOutcome_of_rule1 hn a₀ (fun _ => rfl) ha]
    by_cases hm' : m' = x
    · rw [hm', Function.update_eq_self, maskinOutcome_of_rule1 hn a₀ (fun _ => rfl) ha]
      exact rel_refl (R j) a
    have hne : Function.update (fun _ => x) j m' j ≠ x := by rw [Function.update_self]; exact hm'
    rw [maskinOutcome_of_rule2 hn a₀ (fun k hk => Function.update_of_ne hk _ _) hne ha,
      Function.update_self]
    split_ifs with hrel
    · exact hrel
    · exact rel_refl (R j) a

end MathlibExt.GameTheory.SocialChoice.NashImplementation
