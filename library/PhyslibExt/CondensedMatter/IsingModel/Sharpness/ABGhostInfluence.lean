/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.ABFieldDeriv
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.FieldGhostDict

/-!
# Closed pivotal edges and the field derivative

Probabilities of closed pivotal edges, the BK-type bound for connection events, and `∂_h P(o ↔
ghost) = ∑_x P(o ↔ x, o ↮ ghost)` for the ghost field `1 - e^{-h}`.

## i. Overview

An edge `e` is closed pivotal for `A` if it is closed and opening it creates `A`; its probability is
`(1 - p_e)` times the pivotal probability. For a ghost edge `{x, ghost}` and the event `o ↔ ghost`,
closed pivotality means `o ↔ x` and `o ↮ ghost`. With `∂_h (1 - e^{-h}) = e^{-h} = 1 - q`, the field
derivative becomes `∑_x P(o ↔ x, o ↮ ghost)`.

## ii. Key results

- `abgiClosedPivotal` : closed pivotal configurations
- `abgi_probV_closedPivotal` : their probability
- `abgi_closedPivotal_ghost_eq` : closed pivotality of a ghost edge
- `abgi_deriv_field_eq_sum_restricted` : the field derivative

## iii. Table of contents

- A. Closed pivotal edges
- B. Connection events
- C. Ghost edges and the field derivative

## iv. References

- M. Aizenman, D. J. Barsky, "Sharpness of the phase transition in percolation models", Comm. Math.
  Phys. 108 (1987) 489–526

-/

@[expose] public section

open Finset Set SimpleGraph

namespace StatMech
namespace Sharpness

open ConfigSpace
open RandomCurrent

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## A. Closed pivotal edges -/

/-- Configurations in which `e` is closed and pivotal for `A`. -/
def abgiClosedPivotal (e : E) (A : Set (ConfigSpace E)) : Set (ConfigSpace E) :=
  {omega | IsPivotal e A omega ∧ omega e = false}

lemma abgi_probV_closedPivotal (p : E → ℝ) (A : Set (ConfigSpace E)) (e : E) :
    probV p (abgiClosedPivotal e A) = (1 - p e) * pivotalProbV p A e := by
  unfold probV pivotalProbV
  rw [← Equiv.sum_comp (Equiv.funSplitAt e Bool).symm
      (fun omega => (abgiClosedPivotal e A).indicator (fun _ => (1 : ℝ)) omega
        * configWeightV p omega)]
  rw [← Equiv.sum_comp (Equiv.funSplitAt e Bool).symm
      (fun omega => {omega | IsPivotal e A omega}.indicator (fun _ => (1 : ℝ)) omega
        * configWeightV p omega)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro eta _
  let omegaT := (Equiv.funSplitAt e Bool).symm (true, eta)
  let omegaF := (Equiv.funSplitAt e Bool).symm (false, eta)
  have ht : omegaT e = true := by
    simp [omegaT, Equiv.funSplitAt, Equiv.piSplitAt]
  have hf : omegaF e = false := by
    simp [omegaF, Equiv.funSplitAt, Equiv.piSplitAt]
  have hsame : ∀ j, j ≠ e → omegaT j = omegaF j := by
    intro j hj
    simp [omegaT, omegaF, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hpiv : IsPivotal e A omegaT ↔ IsPivotal e A omegaF := isPivotal_congr hsame
  change
    (abgiClosedPivotal e A).indicator (fun _ => (1 : ℝ)) omegaT * configWeightV p omegaT +
        (abgiClosedPivotal e A).indicator (fun _ => (1 : ℝ)) omegaF * configWeightV p omegaF =
      (1 - p e) *
        ({omega | IsPivotal e A omega}.indicator (fun _ => (1 : ℝ)) omegaT *
            configWeightV p omegaT +
          {omega | IsPivotal e A omega}.indicator (fun _ => (1 : ℝ)) omegaF *
            configWeightV p omegaF)
  rw [configWeightV_eq p e omegaT, configWeightV_eq p e omegaF, weightOffV_congr p e hsame]
  by_cases hpf : IsPivotal e A omegaF
  · simp only [abgiClosedPivotal, edgeWeightV, Set.indicator, Set.mem_ofPred_eq, hpiv, hpf, ht, hf,
      true_and, reduceCtorEq, ite_true, ite_false]
    ring
  · simp [abgiClosedPivotal, hpiv, hpf]

lemma abgi_probV_mono (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {A B : Set (ConfigSpace E)} (hAB : A ⊆ B) : probV p A ≤ probV p B := by
  exact Finset.sum_le_sum fun omega _ => mul_le_mul_of_nonneg_right
    (Set.indicator_le_indicator_of_subset hAB (fun _ => zero_le_one) omega)
    (configWeightV_nonneg p hp omega)

lemma abgi_probV_nonneg (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (A : Set (ConfigSpace E)) : 0 ≤ probV p A := by
  exact Finset.sum_nonneg fun omega _ => mul_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) omega) (configWeightV_nonneg p hp omega)

lemma abgi_probV_union_le (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (A B : Set (ConfigSpace E)) : probV p (A ∪ B) ≤ probV p A + probV p B := by
  unfold probV
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro omega _
  have hw := configWeightV_nonneg p hp omega
  by_cases hA : omega ∈ A <;> by_cases hB : omega ∈ B <;>
    simp [Set.indicator, hA, hB, hw]

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ## B. Connection events -/

omit [Fintype W] in
lemma abgi_closedPivotal_conn_subset_oriented
    (H : SimpleGraph W) (D : Set W) (u : W) (B : Set W)
    (x y : W) (hu : u ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    abgiClosedPivotal s(x, y) (connEvent H D u B) ⊆
      ((connEvent H D u {x} ∩ (connEvent H D u B)ᶜ) ∩ connEvent H D y B) ∪
      ((connEvent H D u {y} ∩ (connEvent H D u B)ᶜ) ∩ connEvent H D x B) := by
  intro omega homega
  have hnotA : omega ∉ connEvent H D u B := by
    have hnot := ((isPivotal_iff_of_isIncreasing
      (isIncreasing_connEvent H D u B) omega).mp homega.1).1
    rwa [show setClosed s(x, y) omega = omega from
      Function.update_eq_self_iff.mpr homega.2.symm] at hnot
  rcases sab_pivotal_subset_firstExit H D u B x y hu hx hy homega.1 with hxy | hyx
  · have hinter := disjointOccurrence_subset_inter _ _ hxy
    exact Or.inl ⟨⟨hinter.1, hnotA⟩, hinter.2⟩
  · have hinter := disjointOccurrence_subset_inter _ _ hyx
    exact Or.inr ⟨⟨hinter.1, hnotA⟩, hinter.2⟩

lemma abgi_probV_closedPivotal_conn_le_oriented
    (p : Sym2 W → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (H : SimpleGraph W) (D : Set W) (u : W) (B : Set W)
    (x y : W) (hu : u ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    probV p (abgiClosedPivotal s(x, y) (connEvent H D u B)) ≤
      probV p ((connEvent H D u {x} ∩ (connEvent H D u B)ᶜ) ∩ connEvent H D y B) +
      probV p ((connEvent H D u {y} ∩ (connEvent H D u B)ᶜ) ∩ connEvent H D x B) := by
  exact (abgi_probV_mono p hp (abgi_closedPivotal_conn_subset_oriented H D u B x y hu hx hy)).trans
    (abgi_probV_union_le p hp _ _)

omit [Fintype W] in
private lemma abgi_closedPivotal_conn_eq_of_open
    {H : SimpleGraph W} {u x y : W} {T : Set W} (hy : y ∈ T)
    (hopen : ∀ ω : ConfigSpace (Sym2 W), ω ∈ connEvent H Set.univ u {x} →
      ω s(x, y) = true → ω ∈ connEvent H Set.univ u T) :
    abgiClosedPivotal s(x, y) (connEvent H Set.univ u T) =
      connEvent H Set.univ u {x} ∩ (connEvent H Set.univ u T)ᶜ := by
  ext ω
  constructor
  · intro h
    rcases abgi_closedPivotal_conn_subset_oriented H Set.univ u T x y
        (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) h with hxy | hyx
    · exact hxy.1
    · obtain ⟨hu, z, hzU, hz, hconn⟩ := hyx.1.1
      exact (hyx.1.2 ⟨hu, z, hzU, Set.singleton_subset_iff.mpr hy hz, hconn⟩).elim
  · rintro ⟨hx, hnot⟩
    let e := s(x, y)
    have hclosed : ω e = false := Bool.eq_false_iff.mpr fun he => hnot (hopen ω hx he)
    have hclosedCfg : setClosed e ω = ω := Function.update_eq_self_iff.mpr hclosed.symm
    have hmono := setClosed_le_setOpen e ω
    rw [hclosedCfg] at hmono
    have hxOpen := isIncreasing_connEvent H Set.univ u {x} hmono hx
    refine ⟨?_, hclosed⟩
    exact (isPivotal_iff_of_isIncreasing (isIncreasing_connEvent H Set.univ u T) ω).mpr
      ⟨by rwa [hclosedCfg], hopen _ hxOpen (setOpen_self e ω)⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## C. Ghost edges and the field derivative -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma abgi_conn_target_of_conn_x_open (o x : V)
    (T : Set (Option V)) (hghost : none ∈ T)
    (omega : ConfigSpace (Sym2 (Option V)))
    (hox : omega ∈ connEvent (withGhost G) Set.univ (some o) {some x})
    (hxg : omega s(some x, none) = true) :
    omega ∈ connEvent (withGhost G) Set.univ (some o) T := by
  obtain ⟨ho, z, hzU, hz, hconn⟩ := hox
  simp only [Set.mem_singleton_iff] at hz
  subst z
  have hadj : ((openSub (withGhost G) omega).induce Set.univ).Adj
      ⟨some x, Set.mem_univ _⟩ ⟨none, Set.mem_univ _⟩ :=
    ⟨withGhost_adj_some_ghost G x, hxg⟩
  exact ⟨ho, none, Set.mem_univ _, hghost, hconn.trans hadj.reachable⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma abgi_closedPivotal_ghost_eq_target (o x : V)
    (T : Set (Option V)) (hghost : none ∈ T) :
    abgiClosedPivotal s(some x, none)
        (connEvent (withGhost G) Set.univ (some o) T) =
      connEvent (withGhost G) Set.univ (some o) {some x} ∩
        (connEvent (withGhost G) Set.univ (some o) T)ᶜ := by
  exact abgi_closedPivotal_conn_eq_of_open hghost (abgi_conn_target_of_conn_x_open G o x T hghost)

omit [Fintype V] [DecidableRel G.Adj] in
lemma abgi_closedPivotal_ghost_eq (o x : V) :
    abgiClosedPivotal s(some x, none)
        (connEvent (withGhost G) Set.univ (some o) {none}) =
      connEvent (withGhost G) Set.univ (some o) {some x} ∩
        (connEvent (withGhost G) Set.univ (some o) {none})ᶜ :=
  abgi_closedPivotal_ghost_eq_target G o x _ (Set.mem_singleton _)

omit [DecidableRel G.Adj] in
private lemma abgi_ghostInfluence_eq_restricted_target (p : Sym2 (Option V) → ℝ) (q : ℝ)
    (o x : V) (T : Set (Option V)) (hghost : none ∈ T) :
    (1 - q) * pivotalProbV
        (paramOn (FieldGhostDict.ghostEdges V) q p)
        (connEvent (withGhost G) Set.univ (some o) T) s(some x, none) =
      probV (paramOn (FieldGhostDict.ghostEdges V) q p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) T)ᶜ) := by
  rw [← abgi_closedPivotal_ghost_eq_target G o x T hghost, abgi_probV_closedPivotal]
  simp [paramOn, FieldGhostDict.ghostEdges]

omit [DecidableRel G.Adj] in
lemma abgi_ghostInfluence_eq_restricted (p : Sym2 (Option V) → ℝ) (q : ℝ)
    (o x : V) :
    (1 - q) * pivotalProbV
        (paramOn (FieldGhostDict.ghostEdges V) q p)
        (connEvent (withGhost G) Set.univ (some o) {none}) s(some x, none) =
      probV (paramOn (FieldGhostDict.ghostEdges V) q p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) {none})ᶜ) :=
  abgi_ghostInfluence_eq_restricted_target G p q o x _ (Set.mem_singleton _)

omit [DecidableRel G.Adj] in
lemma abgi_ghostInfluence_exp_eq_restricted_target
    (p : Sym2 (Option V) → ℝ) (h : ℝ) (o x : V)
    (T : Set (Option V)) (hghost : none ∈ T) :
    pivotalProbV (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) T) s(some x, none) *
        Real.exp (-h) =
      probV (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) T)ᶜ) := by
  rw [mul_comm, ← show (1 - qField h) = Real.exp (-h) by simp [qField]]
  exact abgi_ghostInfluence_eq_restricted_target G p (qField h) o x T hghost

omit [DecidableRel G.Adj] in
lemma abgi_ghostInfluence_exp_eq_restricted (p : Sym2 (Option V) → ℝ)
    (h : ℝ) (o x : V) :
    pivotalProbV (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) {none}) s(some x, none) *
        Real.exp (-h) =
      probV (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) {none})ᶜ) :=
  abgi_ghostInfluence_exp_eq_restricted_target G p h o x _ (Set.mem_singleton _)

omit [Fintype V] [DecidableEq V] in
private lemma abgi_ghostEdge_injective :
    Function.Injective (fun x : V => s(some x, none)) := by
  intro x y hxy
  simpa using hxy

omit [DecidableRel G.Adj] in
lemma abgi_deriv_field_eq_sum_restricted_target
    (p : Sym2 (Option V) → ℝ) (h : ℝ) (o : V)
    (T : Set (Option V)) (hghost : none ∈ T) :
    deriv (fun t => probV
        (paramOn (FieldGhostDict.ghostEdges V) (qField t) p)
        (connEvent (withGhost G) Set.univ (some o) T)) h =
      ∑ x : V, probV
        (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) T)ᶜ) := by
  rw [deriv_field_profile _ _ _
    (isIncreasing_connEvent (withGhost G) Set.univ (some o) T) h]
  unfold FieldGhostDict.ghostEdges
  rw [Finset.sum_image (fun _ _ _ _ hxy => abgi_ghostEdge_injective hxy)]
  apply Finset.sum_congr rfl
  intro x _
  exact abgi_ghostInfluence_exp_eq_restricted_target G p h o x T hghost

omit [DecidableRel G.Adj] in
lemma abgi_deriv_field_eq_sum_restricted (p : Sym2 (Option V) → ℝ)
    (h : ℝ) (o : V) :
    deriv (fun t => probV
        (paramOn (FieldGhostDict.ghostEdges V) (qField t) p)
        (connEvent (withGhost G) Set.univ (some o) {none})) h =
      ∑ x : V, probV
        (paramOn (FieldGhostDict.ghostEdges V) (qField h) p)
        (connEvent (withGhost G) Set.univ (some o) {some x} ∩
          (connEvent (withGhost G) Set.univ (some o) {none})ᶜ) :=
  abgi_deriv_field_eq_sum_restricted_target G p h o _ (Set.mem_singleton _)

end Sharpness
end StatMech
