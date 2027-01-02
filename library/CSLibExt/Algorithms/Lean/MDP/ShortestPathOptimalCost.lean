/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ShortestPathCostToGo

/-!
# Optimal costs to go of a stochastic shortest path problem with a termination state

In the setting of `ShortestPathCostToGo`, suppose that some stationary policy with available
actions is proper and that every improper policy has an infinite cost to go from some
state. Then the optimal cost to go $V^*$ is finite, $V^*(\bar s) = 0$, and on the other states
$-V^*$ is the only solution of the Bellman equation over the available actions; the optimal action
costs satisfy $\min_{a \in U(s)} Q^*(s, a) = V^*(s)$. When every policy is proper, some weighted
maximum norm makes the transition probabilities among the states $s \ne \bar s$ contract.

* `optimalCostToGo_spec`: the optimal cost to go and the Bellman equation.
* `optimalCostQ_eq`: the optimal action costs.
* `exists_weights_of_forall_isProperPolicy`: the weights.

## Proof

The actions are first restricted to the finitely many available ones. The extension by copies of
the problem on the states $s \ne \bar s$ then satisfies the hypotheses of `bellman_ssp`: a policy
of the extension is proper if and only if the policy with available actions that copies it is, and
an improper one has unbounded costs. Its fixed point $V$ gives $V^* = -V$: no policy costs less,
by the bound of `bellman_ssp` on every policy's rewards, and a greedy policy attains it. The
weights are those of `forall_proper_iff`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S]

section Finite

variable {p : S → A → S → ℝ} {sbar : S} {U : S → Finset A} [DecidableEq A] {c : S → A → ℝ}
  {a₀ : S → A}

omit [Fintype S] [DecidableEq S] in
-- copying twice is copying once
private theorem copyAction_copyAction (ha₀ : ∀ s, a₀ s ∈ U s) (s : S) (a : A) :
    copyAction U a₀ s (copyAction U a₀ s a) = copyAction U a₀ s a := by
  unfold copyAction
  split_ifs <;> simp_all

-- the policy with available actions that copies a policy of the extended problem
private noncomputable def liftPolicy (a₀ : S → A) (U : S → Finset A) (sbar : S)
    (μ : {s // s ≠ sbar} → A) (x : S) : A :=
  if h : x = sbar then a₀ x else copyAction U a₀ x (μ ⟨x, h⟩)

-- the lift of a policy of the extended problem has available actions, acts as the policy, and
-- is proper if and only if the policy is
private theorem lift_spec (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (ha₀ : ∀ s, a₀ s ∈ U s) (μ : {s // s ≠ sbar} → A) :
    (∀ x, liftPolicy a₀ U sbar μ x ∈ U x) ∧
    policyBellman ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1)) 1
      (fun s ↦ liftPolicy a₀ U sbar μ s.1) =
      policyBellman ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1)) 1 μ ∧
    (((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1)).Proper μ ↔
      IsProperPolicy p sbar (liftPolicy a₀ U sbar μ)) := by
  set M' := (reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1) with hM'
  have hU : ∀ x, liftPolicy a₀ U sbar μ x ∈ U x := by
    intro x
    unfold liftPolicy
    split_ifs with h
    · exact ha₀ x
    · unfold copyAction
      split_ifs with h'
      · exact h'
      · exact ha₀ x
  have hres : (fun s : {s // s ≠ sbar} ↦ liftPolicy a₀ U sbar μ s.1) =
      fun s ↦ copyAction (fun s ↦ U s.1) (fun s ↦ a₀ s.1) s (μ s) :=
    funext fun s ↦ by simp [liftPolicy, s.2, copyAction]
  have hcc : ∀ s : {s // s ≠ sbar}, copyAction (fun s ↦ U s.1) (fun s ↦ a₀ s.1) s
      (copyAction (fun s ↦ U s.1) (fun s ↦ a₀ s.1) s (μ s)) =
      copyAction (fun s ↦ U s.1) (fun s ↦ a₀ s.1) s (μ s) :=
    fun s ↦ copyAction_copyAction (U := fun s ↦ U s.1) (fun s ↦ ha₀ s.1) s (μ s)
  refine ⟨hU, ?_, ?_⟩
  · rw [hres]
    funext V s
    simp only [policyBellman, qValue, hM', MDP.extendByCopies, hcc]
  · rw [isProperPolicy_iff (c := c) hp0 hp1 habs ha₀ hU, hres]
    unfold MDP.Proper
    have hTM : transitionMatrix M' (fun s ↦ copyAction (fun s ↦ U s.1) (fun s ↦ a₀ s.1) s (μ s)) =
        transitionMatrix M' μ := by
      ext s s'
      simp only [transitionMatrix, Matrix.of_apply, hM', MDP.extendByCopies, hcc]
    rw [hTM]

-- the optimal cost to go, for finitely many actions
private theorem optimalCostToGo_eq [Fintype A] [Nonempty A] (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) (ha₀ : ∀ s, a₀ s ∈ U s)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤) :
    ∃ V : {s // s ≠ sbar} → ℝ,
      bellman ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1)) 1 V = V ∧
      (∀ W, bellman ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
        (fun s ↦ a₀ s.1)) 1 W = W → W = V) ∧
      optimalCostToGo p c U sbar = 0 ∧
      ∀ s : {s // s ≠ sbar}, optimalCostToGo p c U s.1 = ((-V s : ℝ) : EReal) := by
  set M' := (reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1) with hM'
  have hM := substochastic_reduced (c := c) (sbar := sbar) hp0 hp1 ha₀
  have hspec := extendByCopies_spec (M := reducedMDP p c sbar) (fun s ↦ ha₀ s.1)
    (fun (s : {s // s ≠ sbar}) a (s' : {s // s ≠ sbar}) ha ↦ hp0 s.1 a s'.1 ha)
    (fun (s : {s // s ≠ sbar}) a ha ↦ hM.2 s a |>.trans_eq' (by
      simp [MDP.extendByCopies, copyAction, ha]))
  -- the lift of a policy of the extended problem
  have hproper : ∃ μ, M'.Proper μ := by
    obtain ⟨π, hπ, hprop⟩ := hsome
    exact ⟨_, (isProperPolicy_iff (c := c) hp0 hp1 habs ha₀ hπ).1 hprop⟩
  have himproper : ∀ μ, ¬ M'.Proper μ →
      ∃ s, ¬ BddBelow (Set.range fun N : ℕ ↦ (policyBellman M' 1 μ)^[N] 0 s) := by
    intro μ hμ
    obtain ⟨hU, hPB, hiff⟩ := lift_spec (c := c) hp0 hp1 habs ha₀ μ
    have hnp : ¬ IsProperPolicy p sbar (liftPolicy a₀ U sbar μ) := fun h ↦ hμ (hiff.2 h)
    obtain ⟨x, hx⟩ := himp _ hU hnp
    have hxs : x ≠ sbar := by
      rintro rfl
      rw [costToGo_sbar hp0 hp1 habs hc hU] at hx
      exact EReal.zero_ne_top hx
    refine ⟨⟨x, hxs⟩, fun ⟨b, hb⟩ ↦ ?_⟩
    have hle : ∀ T : ℕ, ((∑ t ∈ range (T + 1), chainMatrix p (liftPolicy a₀ U sbar μ) ^ t *ᵥ
        fun s' ↦ c s' (liftPolicy a₀ U sbar μ s')) x : EReal) ≤ ((-b : ℝ) : EReal) := by
      intro T
      rw [sum_cost_val (a₀ := a₀) hp0 hp1 habs hc hU T ⟨x, hxs⟩, hPB]
      exact EReal.coe_le_coe_iff.2 (neg_le_neg (hb ⟨T + 1, rfl⟩))
    have := limsup_le_of_le (f := atTop) (by isBoundedDefault) (Eventually.of_forall hle)
    rw [← costToGo, hx] at this
    exact EReal.coe_ne_top _ (top_le_iff.1 this)
  obtain ⟨V, hfix, huniq, -, hfreq, -, hgreedy⟩ := bellman_ssp hM hproper himproper
  refine ⟨V, hfix, huniq, ?_, fun s ↦ ?_⟩
  · apply le_antisymm
    · exact (iInf₂_le a₀ ha₀).trans (costToGo_sbar hp0 hp1 habs hc ha₀).le
    · exact le_iInf₂ fun π hπ ↦ (costToGo_sbar hp0 hp1 habs hc hπ).ge
  apply le_antisymm
  · -- a greedy policy with available actions attains `-V`
    have hex : ∀ x : {s // s ≠ sbar}, ∃ a ∈ U x.1, ∀ b ∈ U x.1,
        qValue (reducedMDP p c sbar) 1 V x b ≤ qValue (reducedMDP p c sbar) 1 V x a :=
      fun x ↦ Finset.exists_max_image (U x.1) _ ⟨a₀ x.1, ha₀ x.1⟩
    choose g hgU hgmax using hex
    set π : S → A := fun x ↦ if h : x = sbar then a₀ x else g ⟨x, h⟩ with hπdef
    have hπ : ∀ x, π x ∈ U x := by
      intro x
      simp only [hπdef]
      split_ifs with h
      · exact ha₀ x
      · exact hgU _
    have hres : (fun s : {s // s ≠ sbar} ↦ π s.1) = g := funext fun s ↦ by simp [hπdef, s.2]
    have hgr : policyBellman M' 1 g V = bellman M' 1 V := by
      funext x
      rw [hspec.2.2.2.1 (fun s ↦ ⟨a₀ s.1, ha₀ s.1⟩) V x]
      have e : qValue M' 1 V x (g x) = qValue (reducedMDP p c sbar) 1 V x (g x) := by
        simp [qValue, hM', MDP.extendByCopies, copyAction, hgU x]
      simp only [policyBellman, e]
      exact le_antisymm (Finset.le_sup' _ (hgU x)) (Finset.sup'_le _ _ fun b hb ↦ hgmax x b hb)
    obtain ⟨hgP, hgV⟩ := (hgreedy g).1 hgr
    have hprop : IsProperPolicy p sbar π :=
      (isProperPolicy_iff (c := c) hp0 hp1 habs ha₀ hπ).2 (by rw [hres]; exact hgP)
    have hcost := (costToGo_of_isProperPolicy hp0 hp1 habs hc ha₀ hπ hprop).2 s
    rw [hres, hgV] at hcost
    exact (iInf₂_le π hπ).trans hcost.le
  · -- every policy with available actions costs at least `-V`
    refine le_iInf₂ fun π hπ ↦ EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    have hz' : z < -V s := EReal.coe_lt_coe_iff.1 hz
    have hf := hfreq (fun s ↦ π s.1) s (-V s - z) (by linarith)
    refine le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop] at hf ⊢
    intro a
    obtain ⟨N, hN, hle⟩ := hf (a + 1)
    refine ⟨N - 1, by omega, ?_⟩
    rw [sum_cost_val (a₀ := a₀) hp0 hp1 habs hc hπ (N - 1) s, show N - 1 + 1 = N by omega]
    exact EReal.coe_le_coe_iff.2 (by linarith)

omit [DecidableEq A] in
-- when every policy with available actions is proper, weights for the weighted maximum norm
private theorem exists_weights_fin [Finite A] [Nonempty A]
    (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s') (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1)
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (ha₀ : ∀ s, a₀ s ∈ U s)
    (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π) :
    ∃ (ξ : {s // s ≠ sbar} → ℝ) (β : ℝ), (∀ s, 0 < ξ s) ∧ β < 1 ∧
      ∀ (s : {s // s ≠ sbar}) (a : A), a ∈ U s.1 → ∑ y, p s.1 a y.1 * ξ y ≤ β * ξ s := by
  classical
  have := Fintype.ofFinite A
  have hM := substochastic_reduced (c := fun _ _ ↦ (0 : ℝ)) (sbar := sbar) hp0 hp1 ha₀
  have hallM : ∀ μ, ((reducedMDP p (fun _ _ ↦ (0 : ℝ)) sbar).extendByCopies (fun s ↦ U s.1)
      (fun s ↦ a₀ s.1)).Proper μ := fun μ ↦
    (lift_spec (c := fun _ _ ↦ (0 : ℝ)) hp0 hp1 habs ha₀ μ).2.2.2
      (hall _ (lift_spec (c := fun _ _ ↦ (0 : ℝ)) hp0 hp1 habs ha₀ μ).1)
  obtain ⟨ξ, β, hξ, hβ, h⟩ := (forall_proper_iff hM).2.1.1 hallM
  refine ⟨ξ, β, hξ, hβ, fun s a ha ↦ ?_⟩
  simpa [MDP.extendByCopies, reducedMDP, copyAction, ha] using h s a

end Finite

section General

variable {p : S → A → S → ℝ} {sbar : S} {U : S → Finset A} {c : S → A → ℝ}

-- the available actions, as a finite type
private abbrev Avail [DecidableEq A] (U : S → Finset A) : Type _ := {a : A // a ∈ univ.biUnion U}

-- an available action as an element of that type
private def toAvail [DecidableEq A] {s : S} {a : A} (h : a ∈ U s) : Avail U :=
  ⟨a, Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, h⟩⟩

-- the available actions at a state, in that type
private def availAt [DecidableEq A] (U : S → Finset A) (s : S) : Finset (Avail U) :=
  univ.filter fun a ↦ a.1 ∈ U s

-- the optimal cost to go does not change when the actions are restricted to the available ones
private theorem optimalCostToGo_avail [DecidableEq A] (s : S) :
    optimalCostToGo (fun s (a : Avail U) s' ↦ p s a.1 s') (fun s (a : Avail U) ↦ c s a.1)
      (availAt U) s = optimalCostToGo p c U s := by
  apply le_antisymm
  · refine le_iInf₂ fun π hπ ↦ ?_
    refine (iInf₂_le (fun x ↦ toAvail (hπ x)) fun x ↦ ?_).trans_eq rfl
    simp [availAt, toAvail, hπ x]
  · refine le_iInf₂ fun π hπ ↦ ?_
    refine (iInf₂_le (fun x ↦ (π x).1) fun x ↦ ?_).trans_eq rfl
    have := hπ x
    simp only [availAt, Finset.mem_filter] at this
    exact this.2

omit [DecidableEq S] in
-- a maximum over the available actions, in that type
private theorem sup'_availAt [DecidableEq A] (s : S) (h : (U s).Nonempty)
    (h' : (availAt U s).Nonempty) (f : A → ℝ) :
    (availAt U s).sup' h' (fun a ↦ f a.1) = (U s).sup' h f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha ↦ Finset.le_sup' f ?_
    simp only [availAt, Finset.mem_filter] at ha
    exact ha.2
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have hm : toAvail ha ∈ availAt U s := by simp [availAt, toAvail, ha]
    exact Finset.le_sup' (fun b : Avail U ↦ f b.1) hm

/-- **Optimal cost to go. Let $S$ be a finite set of states with decidable equality and a state
$\bar s$, $U(s)$ finite nonempty sets of actions, $p(s, a, s')$ transition probabilities,
nonnegative with row sums $1$ at the pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for
$a \in U(\bar s)$, and $\bar c(s, a)$ mean costs with $\bar c(\bar s, a) = 0$ for $a \in U(\bar s)$.
Suppose that some stationary policy with available actions is proper and that every such policy that
is not proper has $V^\pi(s) = +\infty$ for at least one state $s$. Then the equation
$V(s) = \max_{a \in U(s)} (-\bar c(s, a) + \sum_{s' \ne \bar s} p(s, a, s') V(s'))$ on the states
$s \ne \bar s$ has a unique real solution $V$, and the optimal cost to go is $V^*(\bar s) = 0$ and
$V^*(s) = -V(s)$ for $s \ne \bar s$.**

Source: derived here. -/
theorem optimalCostToGo_spec (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) (hU : ∀ s, (U s).Nonempty)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤) :
    ∃ V : {s // s ≠ sbar} → ℝ,
      (∀ s, V s = (U s.1).sup' (hU s.1) (qValue (reducedMDP p c sbar) 1 V s)) ∧
      (∀ W : {s // s ≠ sbar} → ℝ,
        (∀ s, W s = (U s.1).sup' (hU s.1) (qValue (reducedMDP p c sbar) 1 W s)) → W = V) ∧
      optimalCostToGo p c U sbar = 0 ∧
      ∀ s : {s // s ≠ sbar}, optimalCostToGo p c U s.1 = ((-V s : ℝ) : EReal) := by
  classical
  have hmem : ∀ {s : S} {a : Avail U}, a ∈ availAt U s ↔ a.1 ∈ U s := by
    intro s a
    simp [availAt]
  set a₀ : S → Avail U := fun s ↦ toAvail (hU s).choose_spec
  have ha₀ : ∀ s, a₀ s ∈ availAt U s := fun s ↦ hmem.2 (hU s).choose_spec
  have : Nonempty (Avail U) := ⟨a₀ sbar⟩
  obtain ⟨V, hfix, huniq, h0, hV⟩ := optimalCostToGo_eq (p := fun s (a : Avail U) s' ↦ p s a.1 s')
    (c := fun s (a : Avail U) ↦ c s a.1) (U := availAt U) (sbar := sbar) (a₀ := a₀)
    (fun s a s' ha ↦ hp0 s a.1 s' (hmem.1 ha)) (fun s a ha ↦ hp1 s a.1 (hmem.1 ha))
    (fun a ha ↦ habs a.1 (hmem.1 ha)) (fun a ha ↦ hc a.1 (hmem.1 ha)) ha₀
    (by
      obtain ⟨π, hπ, hprop⟩ := hsome
      exact ⟨fun x ↦ toAvail (hπ x), fun x ↦ hmem.2 (hπ x), hprop⟩)
    (fun π hπ hnp ↦ himp (fun x ↦ (π x).1) (fun x ↦ hmem.1 (hπ x)) hnp)
  have hM := substochastic_reduced (p := fun s (a : Avail U) s' ↦ p s a.1 s')
    (c := fun s (a : Avail U) ↦ c s a.1) (sbar := sbar) (U := availAt U)
    (fun s a s' ha ↦ hp0 s a.1 s' (hmem.1 ha)) (fun s a ha ↦ hp1 s a.1 (hmem.1 ha)) ha₀
  have hspec := extendByCopies_spec (M := reducedMDP (fun s (a : Avail U) s' ↦ p s a.1 s')
    (fun s (a : Avail U) ↦ c s a.1) sbar) (fun s ↦ ha₀ s.1)
    (fun (s : {s // s ≠ sbar}) a (s' : {s // s ≠ sbar}) ha ↦ hp0 s.1 a.1 s'.1 (hmem.1 ha))
    (fun (s : {s // s ≠ sbar}) a ha ↦ hM.2 s a |>.trans_eq' (by
      simp [MDP.extendByCopies, copyAction, ha]))
  -- the Bellman operator over all available actions is the maximum over `U`
  have hbell : ∀ (W : {s // s ≠ sbar} → ℝ) (s : {s // s ≠ sbar}),
      bellman ((reducedMDP (fun s (a : Avail U) s' ↦ p s a.1 s') (fun s (a : Avail U) ↦ c s a.1)
        sbar).extendByCopies (fun s ↦ availAt U s.1) (fun s ↦ a₀ s.1)) 1 W s =
        (U s.1).sup' (hU s.1) (qValue (reducedMDP p c sbar) 1 W s) := by
    intro W s
    rw [hspec.2.2.2.1 (fun s ↦ ⟨a₀ s.1, ha₀ s.1⟩) W s]
    exact sup'_availAt s.1 (hU s.1) _ (qValue (reducedMDP p c sbar) 1 W s)
  refine ⟨V, fun s ↦ ?_, fun W hW ↦ huniq W (funext fun s ↦ ?_), ?_, fun s ↦ ?_⟩
  · rw [← hbell, hfix]
  · rw [hbell, ← hW s]
  · rw [← optimalCostToGo_avail]
    exact h0
  · rw [← optimalCostToGo_avail]
    exact hV s

/-- **Optimal action costs. Let $S$ be a finite set of states with decidable equality and a state
$\bar s$, $U(s)$ finite nonempty sets of actions, $p(s, a, s')$ transition probabilities,
nonnegative with row sums $1$ at the pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for
$a \in U(\bar s)$, and $\bar c(s, a)$ mean costs with $\bar c(\bar s, a) = 0$ for $a \in U(\bar s)$.
Let $V$ be a real function on the states $s \ne \bar s$ with $V^*(\bar s) = 0$ and $V^*(s) = -V(s)$
for $s \ne \bar s$. Then $Q^*(\bar s, a) = 0$ for $a \in U(\bar s)$;
$Q^*(s, a) = \bar c(s, a) - \sum_{s' \ne \bar s} p(s, a, s') V(s')$ for $s \ne \bar s$ and every
action $a$; and if
$V(s) = \max_{a \in U(s)} (-\bar c(s, a) + \sum_{s' \ne \bar s} p(s, a, s') V(s'))$ for every
$s \ne \bar s$, then $\min_{a \in U(s)} Q^*(s, a) = -V(s)$ for $s \ne \bar s$.**

Source: derived here. -/
theorem optimalCostQ_eq (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) (hU : ∀ s, (U s).Nonempty) {V : {s // s ≠ sbar} → ℝ}
    (hV0 : optimalCostToGo p c U sbar = 0)
    (hV : ∀ s : {s // s ≠ sbar}, optimalCostToGo p c U s.1 = ((-V s : ℝ) : EReal)) :
    (∀ a ∈ U sbar, optimalCostQ p c U sbar a = 0) ∧
    (∀ (s : {s // s ≠ sbar}) (a : A),
      optimalCostQ p c U s.1 a = -qValue (reducedMDP p c sbar) 1 V s a) ∧
    ((∀ s, V s = (U s.1).sup' (hU s.1) (qValue (reducedMDP p c sbar) 1 V s)) →
      ∀ s : {s // s ≠ sbar}, (U s.1).inf' (hU s.1) (fun a ↦ optimalCostQ p c U s.1 a) = -V s) := by
  have hcomp : ∀ (s : S) (a : A), optimalCostQ p c U s a =
      c s a + ∑ s' : {s // s ≠ sbar}, p s a s'.1 * -V s' := by
    intro s a
    rw [optimalCostQ, Fintype.sum_eq_add_sum_subtype_ne _ sbar, hV0, EReal.toReal_zero,
      mul_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hV y, EReal.toReal_coe]
  have hval : ∀ (s : {s // s ≠ sbar}) (a : A),
      optimalCostQ p c U s.1 a = -qValue (reducedMDP p c sbar) 1 V s a := by
    intro s a
    rw [hcomp, qValue]
    simp only [reducedMDP, one_mul, mul_neg, Finset.sum_neg_distrib]
    ring
  refine ⟨fun a ha ↦ ?_, hval, fun hfix s ↦ ?_⟩
  · rw [hcomp]
    have hc0 : ∀ y : {s // s ≠ sbar}, p sbar a y.1 = 0 := fun y ↦ by
      rw [prob_absorbing_eq hp0 hp1 habs ha y.1]
      simp [y.2]
    simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero]
    exact hc a ha
  · simp_rw [hval]
    rw [hfix s]
    apply le_antisymm
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (U s.1)
        (qValue (reducedMDP p c sbar) 1 V s) (hU s.1)
      refine (Finset.inf'_le _ ha).trans (neg_le_neg ?_)
      exact Finset.sup'_le _ _ hmax
    · exact Finset.le_inf' _ _ fun a ha ↦ neg_le_neg (Finset.le_sup' _ ha)

/-- **Weights when every policy is proper. Let $S$ be a finite set of states with decidable equality
and a state $\bar s$, $U(s)$ finite nonempty sets of actions, $p(s, a, s')$ transition
probabilities, nonnegative with row sums $1$ at the pairs with $a \in U(s)$, with
$p(\bar s, a, \bar s) = 1$ for $a \in U(\bar s)$. If every stationary policy with available actions
is proper, then some weights $\xi(s) > 0$ on the states $s \ne \bar s$ and some $\beta < 1$ satisfy
$\sum_{s' \ne \bar s} p(s, a, s') \xi(s') \le \beta \xi(s)$ for every state $s \ne \bar s$ and every
$a \in U(s)$.**

Source: derived here. -/
theorem exists_weights_of_forall_isProperPolicy (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hU : ∀ s, (U s).Nonempty) (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π) :
    ∃ (ξ : {s // s ≠ sbar} → ℝ) (β : ℝ), (∀ s, 0 < ξ s) ∧ β < 1 ∧
      ∀ (s : {s // s ≠ sbar}) (a : A), a ∈ U s.1 → ∑ y, p s.1 a y.1 * ξ y ≤ β * ξ s := by
  classical
  have hmem : ∀ {s : S} {a : Avail U}, a ∈ availAt U s ↔ a.1 ∈ U s := by
    intro s a
    simp [availAt]
  set a₀ : S → Avail U := fun s ↦ toAvail (hU s).choose_spec
  have ha₀ : ∀ s, a₀ s ∈ availAt U s := fun s ↦ hmem.2 (hU s).choose_spec
  have : Nonempty (Avail U) := ⟨a₀ sbar⟩
  obtain ⟨ξ, β, hξ, hβ, h⟩ := exists_weights_fin (p := fun s (a : Avail U) s' ↦ p s a.1 s')
    (U := availAt U) (sbar := sbar) (a₀ := a₀)
    (fun s a s' ha ↦ hp0 s a.1 s' (hmem.1 ha)) (fun s a ha ↦ hp1 s a.1 (hmem.1 ha))
    (fun a ha ↦ habs a.1 (hmem.1 ha)) ha₀
    (fun π hπ ↦ hall (fun x ↦ (π x).1) (fun x ↦ hmem.1 (hπ x)))
  exact ⟨ξ, β, hξ, hβ, fun s a ha ↦ h s (toAvail ha) (hmem.2 ha)⟩

end General

end Cslib.Algorithms.Lean.MarkovDecision
