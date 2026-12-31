/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.StructuralCausalModel

@[expose] public section

namespace WantedExt.Biology.ExpectedDisablementSufficiencyWanted

open Cslib.MachineLearning.GraphicalModels
open scoped BigOperators

open Classical in
/-- **Expected disablement and sufficiency desiderata.** Consider a binary structural causal
model with risk factors, diseases, and symptoms in three successive layers. An always-on
background parent supplies the leak at each symptom and is not a candidate disease. A symptom
is on exactly when at least one active parent transmits to it. The transmission failures at
each symptom are independent, with failure probability $\lambda_{i,j}$ on the edge from $i$
to $j$. The finite disturbance space makes the counterfactual expectations finite sums.

Let evidence $\mathcal E$ of positive probability fix the values of the queried symptoms,
with $S_+$ present. Disablement counts how many of $S_+$ turn off when $D$ is switched off.
Sufficiency counts how many queried symptoms are on when all parents of $S_+$ other than $D$
are switched off, including the background parent when it belongs to that set. Both counts
are averaged conditional on $\mathcal E$, using the same disturbances in the factual and
counterfactual states.

For each $j\in S_+$, let $A_j$ be its factual set of active parents that transmit. For
disablement let $H_{D,j}$ mean $A_j=\{D\}$; for sufficiency let it mean $D\in A_j$.
Each score is the posterior probability of $D$ times
$\sum_{j\in S_+}P(H_{D,j}\mid\mathcal E,D=1)$, with the factor taken as zero for a null
conditioning event. The score vanishes if every edge from $D$ to a present symptom is absent
or fails with probability one. For either score, one disease ranks strictly above another
exactly when its sum of explanation probabilities $\sum_{j\in S_+}P(H_{D,j}\mid\mathcal E)$
is larger.

Source: J. G. Richens, C. M. Lee, and S. Johri, “Improving the accuracy of medical diagnosis
with causal machine learning,” Nature Communications 11 (2020), Definitions 1–2 and Theorem 1. -/
theorem_wanted expectedDisablement_expectedSufficiency_desiderata
    {n : ℕ} {β : Type*} [_finiteNoise : Fintype β]
    (s : SCM Bool β n) (layer : Fin n → Fin 3) (leak : Fin n)
    (_hLeakLayer : layer leak = 1)
    (_hLayers : ∀ i j, s.toBayesNet.Edge i j →
      (layer i = 0 ∧ layer j = 1 ∧ j ≠ leak) ∨ (layer i = 1 ∧ layer j = 2))
    (_hLeakOn : ∀ z e, s.mech leak z e = true)
    (_hLeakParent : ∀ j, layer j = 2 → s.toBayesNet.Edge leak j)
    (transmits : Fin n → Fin n → β → Bool)
    (failure : Fin n → Fin n → Set.Icc (0 : ℝ) 1)
    (_hOr : ∀ j, layer j = 2 → ∀ (x : Fin n → Bool) (e : β),
      (s.mech j (s.paVal j x) e = true ↔
        ∃ i, s.toBayesNet.Edge i j ∧ x i = true ∧ transmits i j e = true))
    (_hFailures : ∀ j, layer j = 2 → ∀ A : Finset (Fin n),
      (∀ i ∈ A, s.toBayesNet.Edge i j) →
      (∑ e : β, if ∀ i ∈ A, transmits i j e = false then (s.noise j).weights e else 0) =
        ∏ i ∈ A, (failure i j : ℝ))
    (observed : Finset (Fin n)) (value : Fin n → Bool)
    (_hSymptoms : ∀ j ∈ observed, layer j = 2)
    (E : (Fin n → Bool) → Prop)
    (_hObserved : ∀ x, E x → ∀ j ∈ observed, x j = value j)
    (hE : 0 < ∑ x with E x, s.law x) :
    let present := observed.filter (fun j => value j = true)
    let disease := fun d : Fin n => layer d = 1 ∧ d ≠ leak
    let otherParents := fun d : Fin n =>
      (Finset.univ.filter (fun i : Fin n => ∃ j ∈ present, s.toBayesNet.Edge i j)).erase d
    let cf := fun (W : Finset (Fin n)) (y : observed → Bool) =>
      s.cfProb W (fun _ => false) E hE (fun x => ∀ j : observed, x j.val = y j)
    let disablement := fun d : Fin n =>
      ∑ y : observed → Bool,
        ((observed.attach.filter (fun j => value j.val = true ∧ y j = false)).card : ℝ) *
          cf {d} y
    let sufficiency := fun d : Fin n =>
      ∑ y : observed → Bool,
        ((observed.attach.filter (fun j => y j = true)).card : ℝ) * cf (otherParents d) y
    let score := fun (sole : Bool) (d : Fin n) =>
      if sole = true then disablement d else sufficiency d
    let evidenceMass := ∑ x with E x, s.law x
    let diseaseMass := fun d : Fin n => ∑ x with E x ∧ x d = true, s.law x
    let weight := fun u : Fin n → β => ∏ k : Fin n, (s.noise k).weights (u k)
    let active := fun (j : Fin n) (u : Fin n → β) =>
      Finset.univ.filter (fun i : Fin n =>
        s.toBayesNet.Edge i j ∧ s.solve u i = true ∧ transmits i j (u j) = true)
    let creditMass := fun (sole : Bool) (d j : Fin n) =>
      ∑ u : Fin n → β,
        if E (s.solve u) ∧ (if sole = true then active j u = {d} else d ∈ active j u)
        then weight u else 0
    ∀ sole : Bool,
      (∀ d, disease d →
        score sole d = (diseaseMass d / evidenceMass) *
          (∑ j ∈ present, creditMass sole d j / diseaseMass d)) ∧
      (∀ d, disease d →
        (∀ j ∈ present, s.toBayesNet.Edge d j → (failure d j : ℝ) = 1) →
        score sole d = 0) ∧
      (∀ d₁ d₂, disease d₁ → disease d₂ →
        (score sole d₁ < score sole d₂ ↔
          (∑ j ∈ present, creditMass sole d₁ j / evidenceMass) <
          (∑ j ∈ present, creditMass sole d₂ j / evidenceMass)))

end WantedExt.Biology.ExpectedDisablementSufficiencyWanted
