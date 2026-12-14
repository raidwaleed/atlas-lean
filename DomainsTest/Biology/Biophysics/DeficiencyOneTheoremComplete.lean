/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.DeficiencyOneTheoremComplete
public import Mathlib.Analysis.Real.Sqrt
import Domains.Biology.Dynamics.DeficiencyOne

/-!
# Tests for `Domains.Biology.Biophysics.DeficiencyOneTheoremComplete`

Focused nonzero positive tests for `eq_of_pos_steadyState` and
`existsUnique_pos_steadyState_of_isWeaklyReversible` on the genuinely deficiency-one,
weakly reversible network $0 \rightleftharpoons A \rightleftharpoons 2A$ (with unique positive
non-complex-balanced steady state $x_A = \sqrt{2}$), plus a negative boundary test on the
Schlögl bistable network $0 \rightleftharpoons A \rightleftharpoons 2A \rightleftharpoons 3A$
showing that dropping only $\delta_\theta \le 1$ (having $\delta_\theta = 2$) allows multiple
distinct positive steady states ($x_A = 1$ and $x_A = 2$) in the same compatibility class.
-/

set_option autoImplicit false

@[expose] public section

namespace DomainsTest.Biology.Biophysics.DeficiencyOneTheoremComplete

open Finset Module
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

/-! ### Positive nonzero tests: `0 ⇌ A ⇌ 2A` (`δ = δ_θ = 1`, unique steady state `√2`) -/

/-- The deficiency-one weakly reversible network $0 \rightleftharpoons A \rightleftharpoons 2A$. -/
def defOneNet : ReactionNetwork Unit (Fin 4) where
  src
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun _ => 1
    | ⟨2, _⟩ => fun _ => 1
    | ⟨3, _⟩ => fun _ => 2
  prod
    | ⟨0, _⟩ => fun _ => 1
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun _ => 2
    | ⟨3, _⟩ => fun _ => 1

private lemma defOneNet_wr : defOneNet.IsWeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨1, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨3, rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨2, rfl, rfl⟩

private lemma defOneNet_complexes_eq :
    defOneNet.complexes = {(fun _ => 0), (fun _ => 1), (fun _ => 2)} := by
  ext c
  simp only [ReactionNetwork.mem_complexes_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, hr | hr⟩ <;> fin_cases r <;> simp [defOneNet] at hr <;> simp [hr.symm]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨2, Or.inr rfl⟩

private lemma defOneNet_card_complexes : Nat.card defOneNet.complexes = 3 := by
  classical
  rw [defOneNet_complexes_eq]
  have h01 : (fun _ : Unit => (0 : ℕ)) ≠ (fun _ => 1) := fun h => by
    have := congrFun h (); simp at this
  have h02 : (fun _ : Unit => (0 : ℕ)) ≠ (fun _ => 2) := fun h => by
    have := congrFun h (); simp at this
  have h12 : (fun _ : Unit => (1 : ℕ)) ≠ (fun _ => 2) := fun h => by
    have := congrFun h (); simp at this
  have hfin : ({(fun _ : Unit => (0 : ℕ)), (fun _ => 1), (fun _ => 2)} : Set (Unit → ℕ)) =
      ↑({(fun _ : Unit => (0 : ℕ)), (fun _ => 1), (fun _ => 2)} : Finset (Unit → ℕ)) := by
    simp
  rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma defOneNet_connected : defOneNet.linkageGraph.Connected := by
  have h0_mem : (fun _ : Unit => (0 : ℕ)) ∈ defOneNet.complexes := ⟨0, rfl⟩ |> Or.inl
  have h1_mem : (fun _ : Unit => (1 : ℕ)) ∈ defOneNet.complexes := ⟨0, rfl⟩ |> Or.inr
  have h2_mem : (fun _ : Unit => (2 : ℕ)) ∈ defOneNet.complexes := ⟨2, rfl⟩ |> Or.inr
  let c0 : defOneNet.complexes := ⟨fun _ => 0, h0_mem⟩
  let c1 : defOneNet.complexes := ⟨fun _ => 1, h1_mem⟩
  let c2 : defOneNet.complexes := ⟨fun _ => 2, h2_mem⟩
  have h01 : defOneNet.linkageGraph.Adj c0 c1 := by
    rw [ReactionNetwork.linkageGraph_adj]
    exact ⟨fun h => by have := congrFun (congrArg Subtype.val h) (); simp [c0, c1] at this,
      Or.inl ⟨0, rfl, rfl⟩⟩
  have h12 : defOneNet.linkageGraph.Adj c1 c2 := by
    rw [ReactionNetwork.linkageGraph_adj]
    exact ⟨fun h => by have := congrFun (congrArg Subtype.val h) (); simp [c1, c2] at this,
      Or.inl ⟨2, rfl, rfl⟩⟩
  have : Nonempty defOneNet.complexes := ⟨c0⟩
  refine ⟨fun a b => ?_⟩
  have hto1 : ∀ c : defOneNet.complexes, defOneNet.linkageGraph.Reachable c c1 := by
    intro c
    have hc : c.1 ∈ ({(fun _ => 0), (fun _ => 1), (fun _ => 2)} : Set (Unit → ℕ)) :=
      defOneNet_complexes_eq ▸ c.2
    rcases hc with h | h | h
    · have : c = c0 := Subtype.ext h; rw [this]; exact h01.reachable
    · have : c = c1 := Subtype.ext h; rw [this]
    · have : c = c2 := Subtype.ext h; rw [this]; exact h12.symm.reachable
  exact (hto1 a).trans (hto1 b).symm

private lemma defOneNet_stoich_top : defOneNet.stoichiometricSubspace = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hgen : (fun _ : Unit => (1 : ℝ)) ∈ defOneNet.stoichiometricSubspace := by
    have : (fun s : Unit => (defOneNet.prod 0 s : ℝ) - defOneNet.src 0 s) =
        (fun _ : Unit => (1 : ℝ)) := by funext _; simp [defOneNet]
    rw [← this]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hv : v = v () • (fun _ : Unit => (1 : ℝ)) := by funext u; cases u; simp
  rw [hv]
  exact Submodule.smul_mem _ _ hgen

private noncomputable instance : Fintype defOneNet.linkageGraph.ConnectedComponent :=
  Fintype.ofFinite _

private lemma defOneNet_hypotheses :
    OneTerminalClassPerLinkageClass defOneNet ∧
    (∀ θ : defOneNet.linkageGraph.ConnectedComponent, defOneNet.linkageClassDeficiency θ ≤ 1) ∧
    (∑ θ : defOneNet.linkageGraph.ConnectedComponent, defOneNet.linkageClassDeficiency θ =
      defOneNet.deficiency) := by
  classical
  have hconn := defOneNet_connected
  have : Subsingleton defOneNet.linkageGraph.ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have : Unique defOneNet.linkageGraph.ConnectedComponent :=
    ⟨⟨defOneNet.linkageGraph.connectedComponentMk hconn.nonempty.some⟩,
      fun θ => Subsingleton.elim θ _⟩
  have hT : OneTerminalClassPerLinkageClass defOneNet := by
    intro θ
    have hterm : ∀ c : Unit → ℕ, IsTerminalComplex defOneNet c := fun c c' hpath => by
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨r, rfl, rfl⟩ := hstep
        exact Relation.ReflTransGen.trans (defOneNet_wr r) ih
    refine ⟨⟨hconn.nonempty.some, Subsingleton.elim _ _, hterm _⟩,
      fun c _ c' _ _ _ => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected c c'
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v _ hadj _ ih =>
      rw [ReactionNetwork.linkageGraph_adj] at hadj
      have huv : Relation.ReflTransGen defOneNet.Reacts u.1 v.1 := by
        rcases hadj with ⟨_, ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩⟩
        · exact Relation.ReflTransGen.single ⟨r, hr1, hr2⟩
        · rw [← hr2, ← hr1]; exact defOneNet_wr r
      exact Relation.ReflTransGen.trans huv
        (ih (Subsingleton.elim _ _) (Subsingleton.elim _ _) (hterm _) (hterm _))
  have hdef : defOneNet.deficiency = 1 := by
    unfold ReactionNetwork.deficiency ReactionNetwork.numLinkageClasses
    rw [defOneNet_card_complexes, Nat.card_unique, defOneNet_stoich_top, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
    norm_num
  have hsum : ∑ θ : defOneNet.linkageGraph.ConnectedComponent,
      defOneNet.linkageClassDeficiency θ = defOneNet.deficiency := by
    rw [ReactionNetwork.sum_linkageClassDeficiency_eq_iff]
    intro θ
    rw [Submodule.disjoint_def]
    intro x _ hx
    have hbot : (⨆ (j : defOneNet.linkageGraph.ConnectedComponent) (_ : j ≠ θ),
        defOneNet.linkageClassStoichiometricSubspace j) = ⊥ := by
      refine iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hne => ?_
      exact absurd (Subsingleton.elim j θ) hne
    rw [hbot] at hx
    exact hx
  refine ⟨hT, fun θ => ?_, hsum⟩
  have hle := defOneNet.linkageClassDeficiency_le_deficiency θ
  omega

/-- Positive nonzero test for `existsUnique_pos_steadyState_of_isWeaklyReversible` and
`eq_of_pos_steadyState` on the deficiency-one network $0 \rightleftharpoons A \rightleftharpoons 2A$
with rates $(2, 1, 1, 1)$: the unique positive steady state is $x_A = \sqrt{2} > 0$. -/
theorem test_deficiency_one_positive_sqrt_two :
    let k : Fin 4 → ℝ := ![2, 1, 1, 1]
    (∃! x : Unit → ℝ, (∀ s, 0 < x s) ∧ x - (fun _ => 1) ∈ defOneNet.stoichiometricSubspace ∧
      defOneNet.massActionField k x = 0) ∧
    (∀ x : Unit → ℝ, (∀ s, 0 < x s) → defOneNet.massActionField k x = 0 →
      x () = Real.sqrt 2) := by
  classical
  intro k
  obtain ⟨hT, hδ, hsum⟩ := defOneNet_hypotheses
  have hk : ∀ r : Fin 4, 0 < k r := fun r => by fin_cases r <;> norm_num [k]
  have hexu := existsUnique_pos_steadyState_of_isWeaklyReversible defOneNet hT hδ hsum
    defOneNet_wr hk (x₀ := fun _ => 1) (fun _ => one_pos)
  have hsqrt : defOneNet.massActionField k (fun _ => Real.sqrt 2) = 0 := by
    funext u; cases u
    simp only [ReactionNetwork.massActionField, Fin.sum_univ_four, defOneNet, k,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fintype.prod_unique, pow_zero, pow_one, Pi.zero_apply]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num [hsq]
  refine ⟨hexu, fun x hx hxe => ?_⟩
  have heq := eq_of_pos_steadyState defOneNet hT hδ hsum hk hx
    (fun _ => Real.sqrt_pos.mpr two_pos)
    (by rw [defOneNet_stoich_top]; trivial) hxe hsqrt
  exact congrFun heq ()

/-! ### Negative boundary test: Schlögl bistable network (`δ = δ_θ = 2` breaks uniqueness) -/

/-- The weakly reversible Schlögl network $0 \rightleftharpoons A \rightleftharpoons 2A
\rightleftharpoons 3A$, which has $\delta = \delta_\theta = 2 > 1$. -/
def schloglNet : ReactionNetwork Unit (Fin 6) where
  src
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun _ => 1
    | ⟨2, _⟩ => fun _ => 1
    | ⟨3, _⟩ => fun _ => 2
    | ⟨4, _⟩ => fun _ => 2
    | ⟨5, _⟩ => fun _ => 3
  prod
    | ⟨0, _⟩ => fun _ => 1
    | ⟨1, _⟩ => fun _ => 0
    | ⟨2, _⟩ => fun _ => 2
    | ⟨3, _⟩ => fun _ => 1
    | ⟨4, _⟩ => fun _ => 3
    | ⟨5, _⟩ => fun _ => 2

/-- Negative boundary test: dropping only `δ_θ ≤ 1` (the weakly reversible Schlögl network has a
single linkage class with $\delta_\theta = \delta = 2$ and a unique terminal strong linkage class)
allows two distinct positive steady states $x_A = 1$ and $x_A = 2$ in the same stoichiometric
compatibility class for positive rate constants $k = (6, 12, 1, 1, 7, 1)$. -/
theorem test_boundary_deficiency_two_breaks_uniqueness :
    let k : Fin 6 → ℝ := ![6, 12, 1, 1, 7, 1]
    let x : Unit → ℝ := fun _ => 1
    let y : Unit → ℝ := fun _ => 2
    schloglNet.IsWeaklyReversible ∧
    (∀ r, 0 < k r) ∧
    (∀ s, 0 < x s) ∧ (∀ s, 0 < y s) ∧
    x - y ∈ schloglNet.stoichiometricSubspace ∧
    schloglNet.massActionField k x = 0 ∧
    schloglNet.massActionField k y = 0 ∧
    x ≠ y := by
  intro k x y
  have hwr : schloglNet.IsWeaklyReversible := fun r => by
    fin_cases r
    · exact Relation.ReflTransGen.single ⟨1, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨0, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨3, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨2, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨5, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨4, rfl, rfl⟩
  have hk : ∀ r : Fin 6, 0 < k r := fun r => by fin_cases r <;> norm_num [k]
  have hxy : x - y ∈ schloglNet.stoichiometricSubspace := by
    have h1 : (fun _ : Unit => (1 : ℝ)) ∈ schloglNet.stoichiometricSubspace := by
      have : (fun s : Unit => (schloglNet.prod 0 s : ℝ) - schloglNet.src 0 s) =
          (fun _ : Unit => (1 : ℝ)) := by funext _; simp [schloglNet]
      rw [← this]
      exact Submodule.subset_span ⟨0, rfl⟩
    have heq : x - y = (-1 : ℝ) • (fun _ : Unit => (1 : ℝ)) := by
      funext u; cases u; norm_num [x, y]
    rw [heq]
    exact Submodule.smul_mem _ _ h1
  have hxe : schloglNet.massActionField k x = 0 := by
    funext u; cases u
    simp only [ReactionNetwork.massActionField, Fin.sum_univ_six, schloglNet, k, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fintype.prod_unique, Pi.zero_apply]
    norm_num
  have hye : schloglNet.massActionField k y = 0 := by
    funext u; cases u
    simp only [ReactionNetwork.massActionField, Fin.sum_univ_six, schloglNet, k, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fintype.prod_unique, Pi.zero_apply]
    norm_num
  have hne : x ≠ y := fun h => by
    have := congrFun h ()
    norm_num [x, y] at this
  exact ⟨hwr, hk, fun _ => one_pos, fun _ => two_pos, hxy, hxe, hye, hne⟩

end DomainsTest.Biology.Biophysics.DeficiencyOneTheoremComplete
