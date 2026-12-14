/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GraphicalModels.BackdoorAdjustment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `joint_backdoor_adjustment`

Positive nonzero verification and genuine negative boundary check on a 3-node confounding DAG
$Z \to A$, $Z \to B$, $A \to B$ (nodes $0 = Z$, $1 = A$, $2 = B$) with binary state spaces:
- With $Z = \{0\}$ (satisfying the back-door criterion), `joint_backdoor_adjustment` yields
  $P^{\mathrm{do}(A = \mathrm{true})}(B = \mathrm{true}) = 3/5 \ne 0$.
- Dropping only the back-door criterion by taking $Z = \emptyset$ (while keeping disjointness,
  nonemptiness, and positivity) gives RHS $= 7/10 \ne 3/5 =$ LHS, showing the back-door
  criterion is genuinely necessary.
-/

namespace WantedExt.Biology.BackdoorAdjustmentWanted.Test

open Cslib.MachineLearning.GraphicalModels Convexity Finset

private def confPa : (k : Fin 3) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {⟨0, Nat.zero_lt_one⟩}
  | ⟨2, _⟩ => {⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩}

private noncomputable def bern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StdSimplex ℝ Bool where
  weights := Finsupp.single true p + Finsupp.single false (1 - p)
  nonneg b := by
    cases b <;> simp <;> linarith
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Finsupp.single_apply]

private noncomputable def confCpt :
    (k : Fin 3) → ((j : confPa k) → Bool) → StdSimplex ℝ Bool
  | ⟨0, _⟩, _ => bern (1 / 2) (by norm_num) (by norm_num)
  | ⟨1, _⟩, u =>
    if u ⟨⟨0, Nat.zero_lt_one⟩, by simp [confPa]⟩ then
      bern (3 / 4) (by norm_num) (by norm_num)
    else
      bern (1 / 4) (by norm_num) (by norm_num)
  | ⟨2, _⟩, u =>
    if u ⟨⟨0, Nat.zero_lt_two⟩, by simp [confPa]⟩ =
        u ⟨⟨1, Nat.one_lt_two⟩, by simp [confPa]⟩ then
      bern (4 / 5) (by norm_num) (by norm_num)
    else
      bern (2 / 5) (by norm_num) (by norm_num)

private lemma sigma_mk_inj_bool (k : Fin 3) :
    Function.Injective (Sigma.mk (β := fun _ : Fin 3 => Bool) k) := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma conf_cpt0_val (x : (k : Fin 3) → Bool) :
    ((taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt).cpt 0
      (fun j => ⟨Fin.castLE (by omega) j.1, x (Fin.castLE (by omega) j.1)⟩)).weights
      ⟨0, x 0⟩ = 1 / 2 := by
  dsimp only [taggedBayesNet]
  rw [dite_eq_left (fun _ => rfl), StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (sigma_mk_inj_bool 0)]
  cases x 0 <;> norm_num [confCpt, bern, Finsupp.single_apply]

private lemma conf_cpt1_val (x : (k : Fin 3) → Bool) :
    ((taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt).cpt 1
      (fun j => ⟨Fin.castLE (by omega) j.1, x (Fin.castLE (by omega) j.1)⟩)).weights
      ⟨1, x 1⟩ =
      if x 0 then (if x 1 then 3 / 4 else 1 / 4) else (if x 1 then 1 / 4 else 3 / 4) := by
  dsimp only [taggedBayesNet]
  rw [dite_eq_left (fun _ => rfl), StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (sigma_mk_inj_bool 1)]
  cases hx0 : x 0 <;> cases x 1 <;>
    simp [confCpt, bern, hx0] <;> norm_num

private lemma conf_cpt2_val (x : (k : Fin 3) → Bool) :
    ((taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt).cpt 2
      (fun j => ⟨Fin.castLE (by omega) j.1, x (Fin.castLE (by omega) j.1)⟩)).weights
      ⟨2, x 2⟩ =
      if x 0 = x 1 then (if x 2 then 4 / 5 else 1 / 5) else (if x 2 then 2 / 5 else 3 / 5) := by
  dsimp only [taggedBayesNet]
  rw [dite_eq_left (fun _ => rfl), StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (sigma_mk_inj_bool 2)]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases x 2 <;>
    simp [confCpt, bern, hx0, hx1] <;> norm_num

private lemma conf_joint_val (x : (k : Fin 3) → Bool) :
    (taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt).joint (fun k => ⟨k, x k⟩) =
      (1 / 2 : ℝ) *
        (if x 0 then (if x 1 then 3 / 4 else 1 / 4) else (if x 1 then 1 / 4 else 3 / 4)) *
        (if x 0 = x 1 then (if x 2 then 4 / 5 else 1 / 5) else (if x 2 then 2 / 5 else 3 / 5)) := by
  rw [BayesNet.joint_eq_prod, Fin.prod_univ_three]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (conf_cpt0_val x) (conf_cpt1_val x))
    (conf_cpt2_val x)

private lemma conf_mutilate_val (x : (k : Fin 3) → Bool)
    (w : Fin 3 → Σ _ : Fin 3, Bool) (hw1 : w 1 = ⟨1, true⟩) :
    ((taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt).mutilateSet
        ({1} : Finset (Fin 3)) w).joint (fun k => ⟨k, x k⟩) =
      (1 / 2 : ℝ) * (if x 1 = true then 1 else 0) *
        (if x 0 = x 1 then (if x 2 then 4 / 5 else 1 / 5) else (if x 2 then 2 / 5 else 3 / 5)) := by
  classical
  rw [BayesNet.joint_mutilateSet, Fin.prod_univ_three]
  have h1 : (if (⟨1, x 1⟩ : Σ _ : Fin 3, Bool) = w 1 then (1 : ℝ) else 0) =
      if x 1 = true then 1 else 0 := by
    rw [hw1]
    cases x 1 <;> simp
  simp only [Finset.mem_singleton, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte, h1]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (conf_cpt0_val x) rfl) (conf_cpt2_val x)

private lemma sum_fin3_bool (f : ((k : Fin 3) → Bool) → ℝ) :
    (∑ x : (k : Fin 3) → Bool, f x) =
      f ![true, true, true] + f ![true, true, false] +
      f ![true, false, true] + f ![true, false, false] +
      f ![false, true, true] + f ![false, true, false] +
      f ![false, false, true] + f ![false, false, false] := by
  let e : (Bool × Bool × Bool) ≃ ((k : Fin 3) → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ => ![b0, b1, b2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Positive nonzero test: on the 3-node confounding DAG $0 \to 1, 0 \to 2, 1 \to 2$ with
$A = \{1\}$, $B = \{2\}$, $Z = \{0\}$, `joint_backdoor_adjustment` holds and gives the nonzero
interventional probability $P^{\mathrm{do}(A = \mathrm{true})}(B = \mathrm{true}) = 3/5 \ne 0$. -/
example :
    let G := taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt
    let P := fun x : (k : Fin 3) → Bool => G.joint (fun k => ⟨k, x k⟩)
    let A : Finset (Fin 3) := {1}
    let B : Finset (Fin 3) := {2}
    let Z : Finset (Fin 3) := {0}
    let a : (k : A) → Bool := fun _ => true
    let b : (k : B) → Bool := fun _ => true
    let w : Fin 3 → Σ _ : Fin 3, Bool := fun k =>
      ⟨k, if h : k ∈ A then a ⟨k, h⟩ else Classical.arbitrary Bool⟩
    (∑ x : (k : Fin 3) → Bool with (fun k : B => x k.1) = b,
      (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) =
        ∑ z : (k : Z) → Bool with
            0 < (∑ x with (fun k : Z => x k.1) = z, P x),
          (∑ x with (fun k : Z => x k.1) = z, P x) *
            ((∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
                (fun k : Z => x k.1) = z, P x) /
              (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)) ∧
    (∑ x : (k : Fin 3) → Bool with (fun k : B => x k.1) = b,
      (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) = 3 / 5 ∧
    (3 / 5 : ℝ) ≠ 0 := by
  intro G P A B Z a b w
  have hAB : Disjoint A B := by decide
  have hAZ : Disjoint A Z := by decide
  have hBZ : Disjoint B Z := by decide
  have hA : A.Nonempty := ⟨1, by simp [A]⟩
  have hB : B.Nonempty := ⟨2, by simp [B]⟩
  have hbackdoor : ∀ i ∈ A, ∀ j ∈ B, G.BackdoorCriterion i j Z := by
    intro i hi j hj
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    have hj2 : j = 2 := Finset.mem_singleton.mp hj
    subst hi1 hj2
    refine ⟨fun z hz hdesc => ?_, fun p hp ⟨hlen, hedge⟩ => ?_⟩
    · have hz0 : z = 0 := Finset.mem_singleton.mp hz
      subst hz0
      have hmono : ∀ {u v : Fin 3}, G.IsDescendant u v → u.val ≤ v.val := by
        intro u v h
        induction h with
        | refl => exact le_rfl
        | tail _ hst ih => exact ih.trans (le_of_lt hst.1)
      have hle := hmono hdesc
      omega
    · obtain ⟨_, _, _, hlast⟩ := hp
      have hp1 : p[1] = 0 := by
        have hlt : p[1].val < (1 : Fin 3).val := hedge.1
        exact Fin.ext (by omega)
      have hlen2 : 2 < p.length := by
        by_contra hle
        have hlen_eq : p.length = 2 := by omega
        have hlast_eq : p[1] = 2 := by
          have := p.getLast?_eq_getElem?
          rw [hlast, List.getElem?_eq_getElem (by omega)] at this
          simpa [hlen_eq] using Option.some.inj this.symm
        exact absurd (hp1.symm.trans hlast_eq) (by decide)
      refine ⟨0, hlen2, Or.inr ⟨fun hc => ?_, by simp [Z, hp1]⟩⟩
      exact absurd hc.1.1 (by rw [hp1]; omega)
  have hpos : ∀ z : (k : Z) → Bool,
      0 < (∑ x with (fun k : Z => x k.1) = z, P x) →
        0 < (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x) := by
    intro z _
    have hzeq : z = fun _ => z ⟨0, by simp [Z]⟩ := by
      funext k
      rcases k with ⟨v, hv⟩
      have hv0 : v = 0 := Finset.mem_singleton.mp hv
      subst hv0
      rfl
    rw [hzeq, Finset.sum_filter, sum_fin3_bool]
    cases z ⟨0, by simp [Z]⟩ <;>
      simp [P, G, conf_joint_val, A, Z, a, funext_iff] <;> norm_num
  have hthm := joint_backdoor_adjustment (fun _ : Fin 3 => Bool) confPa confCpt
    A B Z hAB hAZ hBZ hA hB a hbackdoor
    (fun z hz => by convert hpos z (by convert hz)) b
  have hlhs : (∑ x : (k : Fin 3) → Bool with (fun k : B => x k.1) = b,
      (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) = 3 / 5 := by
    rw [Finset.sum_filter, sum_fin3_bool]
    have hw1 : w 1 = ⟨1, true⟩ := by simp [w, A, a]
    simp [G, A, conf_mutilate_val _ w hw1, B, b, funext_iff]
    norm_num
  exact ⟨by convert hthm, hlhs, by norm_num⟩

/-- Negative boundary test: on the same 3-node confounding DAG with $A = \{1\}$, $B = \{2\}$,
dropping only the back-door criterion by setting $Z = \emptyset$ (disjointness, nonemptiness,
and positivity all hold) makes the adjustment formula fail: LHS $= 3/5 \ne 7/10 =$ RHS. -/
example :
    let G := taggedBayesNet (fun _ : Fin 3 => Bool) confPa confCpt
    let P := fun x : (k : Fin 3) → Bool => G.joint (fun k => ⟨k, x k⟩)
    let A : Finset (Fin 3) := {1}
    let B : Finset (Fin 3) := {2}
    let Z : Finset (Fin 3) := ∅
    let a : (k : A) → Bool := fun _ => true
    let b : (k : B) → Bool := fun _ => true
    let w : Fin 3 → Σ _ : Fin 3, Bool := fun k =>
      ⟨k, if h : k ∈ A then a ⟨k, h⟩ else Classical.arbitrary Bool⟩
    (∀ z : (k : Z) → Bool,
      0 < (∑ x with (fun k : Z => x k.1) = z, P x) →
        0 < (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)) ∧
    (∑ x : (k : Fin 3) → Bool with (fun k : B => x k.1) = b,
      (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) ≠
      ∑ z : (k : Z) → Bool with
          0 < (∑ x with (fun k : Z => x k.1) = z, P x),
        (∑ x with (fun k : Z => x k.1) = z, P x) *
          ((∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
              (fun k : Z => x k.1) = z, P x) /
            (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)) := by
  intro G P A B Z a b w
  have hP_all : (∑ x : (k : Fin 3) → Bool, P x) = 1 := by
    rw [sum_fin3_bool]
    simp [P, G, conf_joint_val]
    norm_num
  have hPA : (∑ x : (k : Fin 3) → Bool with (fun k : A => x k.1) = a, P x) = 1 / 2 := by
    rw [Finset.sum_filter, sum_fin3_bool]
    simp [P, G, conf_joint_val, A, a, funext_iff]
    norm_num
  have hPAB : (∑ x : (k : Fin 3) → Bool with (fun k : A => x k.1) = a ∧
      (fun k : B => x k.1) = b, P x) = 7 / 20 := by
    rw [Finset.sum_filter, sum_fin3_bool]
    simp [P, G, conf_joint_val, A, B, a, b, funext_iff]
    norm_num
  have hlhs : (∑ x : (k : Fin 3) → Bool with (fun k : B => x k.1) = b,
      (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) = 3 / 5 := by
    rw [Finset.sum_filter, sum_fin3_bool]
    have hw1 : w 1 = ⟨1, true⟩ := by simp [w, A, a]
    simp [G, A, conf_mutilate_val _ w hw1, B, b, funext_iff]
    norm_num
  have hZ_eq : ∀ (z : (k : Z) → Bool) (x : (k : Fin 3) → Bool),
      ((fun k : Z => x k.1) = z) ↔ True := fun z x =>
    ⟨fun _ => trivial, fun _ => funext fun k => (Finset.notMem_empty k.1 k.2).elim⟩
  refine ⟨?_, ?_⟩
  · intro z _
    simp only [hZ_eq z, and_true, hPA]
    norm_num
  · rw [hlhs]
    have huniv : (Finset.univ.filter fun z : (k : Z) → Bool =>
        0 < ∑ x with (fun k : Z => x k.1) = z, P x) = Finset.univ := by
      ext z
      simp [hZ_eq z, hP_all]
    rw [huniv]
    have hcard : (Finset.univ : Finset ((k : Z) → Bool)) =
        {fun k => (Finset.notMem_empty k.1 k.2).elim} := by
      ext z
      simp [funext_iff, Z]
    rw [hcard, Finset.sum_singleton]
    simp only [hZ_eq, Finset.filter_true, and_true, hP_all, hPA, hPAB]
    norm_num

end WantedExt.Biology.BackdoorAdjustmentWanted.Test
