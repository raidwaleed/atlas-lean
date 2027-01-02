/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.MixedTreeContraction

/-!
# **Two-label trees with arbitrary label names.**

A bijection of label sets transports each edit, with its inverse transporting the edit back.
Consequently, over any alphabet of cardinality two, the greedy star cost holds for mixed trees;
for a mixed tree of odd diameter with at least two non-reference leaves, either final label can
be attained optimally; and the factor-two bound holds for every pair of trees on the same leaves.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1, Lemmas 4, 6–7 and Theorems 1–2) (not read; unverified)][briand2020labeledRF].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TwoLabelTreeEdits

open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds (Tree)
open WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds.Tree (editGraph δ)
open Domains.Biology.Phylogenetics.MixedTreeContraction
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open scoped ENat

variable {X Λ Γ : Type} {L : Finset X}

/-- **Renaming the internal labels.** A bijection $e:\Lambda\to\Gamma$ acts by
$(H,\lambda)\mapsto(H,e\circ\lambda)$ on present labels, leaving absent labels absent.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Definition 1) (not read; unverified)][briand2020labeledRF]; equivariance derived here. -/
def recode (e : Λ ≃ Γ) (T : Tree L Λ) : Tree L Γ where
  clusters := T.clusters
  hierarchy := T.hierarchy
  label C := e.optionCongr (T.label C)
  labeled C := by
    change e.optionCongr (T.label C) ≠ e.optionCongr none ↔ _
    rw [e.optionCongr.injective.ne_iff, T.labeled]

private theorem ext_labels {A B : Tree L Λ} (top : A.clusters = B.clusters)
    (labs : A.label = B.label) : A = B := by
  cases A
  cases B
  simp_all only

private theorem cancel (e : Λ ≃ Γ) (T : Tree L Λ) : recode e.symm (recode e T) = T := by
  apply ext_labels (A := recode e.symm (recode e T)) (B := T) rfl
  funext C
  exact e.optionCongr.symm_apply_apply (T.label C)

private theorem rename_flip (e : Λ ≃ Γ) {A B : Tree L Λ} (fl : A.Flips B) :
    (recode e A).Flips (recode e B) := by
  obtain ⟨top, C, diff, uniq⟩ := fl
  exact ⟨top, C, e.optionCongr.injective.ne diff,
    fun D hd => uniq D (fun h => hd (congrArg e.optionCongr h))⟩

variable [DecidableEq X]

private theorem rename_drop (e : Λ ≃ Γ) {A B : Tree L Λ} {C : Finset X} (s : A.Contracts C B) :
    (recode e A).Contracts C (recode e B) := by
  obtain ⟨hi, ⟨P, par, lab⟩, top, rest⟩ := s
  exact ⟨hi, ⟨P, par, congrArg e.optionCongr lab⟩, top,
    fun D hd => congrArg e.optionCongr (rest D hd)⟩

private def renameHom (e : Λ ≃ Γ) : editGraph L Λ →g editGraph L Γ where
  toFun := recode e
  map_rel' {A B} adj := by
    refine ⟨fun h => adj.1
      ((cancel e A).symm.trans ((congrArg (recode e.symm) h).trans (cancel e B))), ?_⟩
    rcases adj.2 with (⟨C, con⟩ | fl) | (⟨C, ext⟩ | fl)
    · exact Or.inl (Or.inl ⟨C, rename_drop e con⟩)
    · exact Or.inl (Or.inr (rename_flip e fl))
    · exact Or.inr (Or.inl ⟨C, rename_drop e ext⟩)
    · exact Or.inr (Or.inr (rename_flip e fl))

private theorem rename_distance (e : Λ ≃ Γ) (T U : Tree L Λ) :
    δ (recode e T) (recode e U) = δ T U := by
  apply le_antisymm ((renameHom e).edist_le T U)
  have back := (renameHom e.symm).edist_le (recode e T) (recode e U)
  change δ (recode e.symm (recode e T)) (recode e.symm (recode e U)) ≤ _ at back
  rwa [cancel, cancel] at back

private theorem rename_reduction (e : Λ ≃ Γ) {T U : Tree L Λ} {f c : ℕ} (r : Reduction T U f c) :
    Reduction (recode e T) (recode e U) f c := by
  induction r with
  | nil => exact .nil _
  | flip step _ ih => exact .flip (rename_flip e step) ih
  | contract step _ ih => exact .contract (rename_drop e step) ih

private theorem rename_greedy (e : Λ ≃ Γ) {T U : Tree L Λ} {f c : ℕ} (r : ContractTree T U f c) :
    ContractTree (recode e T) (recode e U) f c := by
  induction r with
  | star h => exact .star h
  | round ctr near fl ne con era _ ih =>
    exact .round ctr near (rename_flip e fl) (e.optionCongr.injective.ne ne)
      (rename_reduction e con) era ih

private theorem rename_inside (e : Λ ≃ Γ) (K : TreeCut L) (T : Tree L Λ)
    (ht : K.branch ∈ T.clusters) :
    recode e (K.inside T ht) = K.inside (recode e T) ht := by
  apply ext_labels (A := recode e (K.inside T ht)) (B := K.inside (recode e T) ht) rfl
  funext D
  unfold recode TreeCut.inside
  by_cases sub : D ⊆ K.branch <;> simp [sub]

private theorem rename_outside (e : Λ ≃ Γ) (K : TreeCut L) (T : Tree L Λ)
    (ht : K.branch ∈ T.clusters) :
    recode e (K.outside T ht) = K.outside (recode e T) ht := by
  apply ext_labels (A := recode e (K.outside T ht)) (B := K.outside (recode e T) ht) rfl
  funext D
  change e.optionCongr (if D ⊆ K.leaves ∧ D ≠ {K.anchor} then T.label (K.expand D) else none) =
    (if D ⊆ K.leaves ∧ D ≠ {K.anchor} then e.optionCongr (T.label (K.expand D)) else none)
  by_cases keep : D ⊆ K.leaves ∧ D ≠ {K.anchor}
  · rw [ite_eq_left keep, ite_eq_left keep]
  · rw [ite_eq_right keep, ite_eq_right keep]
    rfl

private theorem rename_schedule (e : Λ ≃ Γ) {T U : Tree L Λ} {d : ℕ}
    {pairs : Finset (Finset (Finset X) × Finset (Finset X))}
    (s : PairedSchedule T U pairs d) : PairedSchedule (recode e T) (recode e U) pairs d := by
  induction s with
  | @piece R T U A B k m f g s hl hr left right join =>
    apply PairedSchedule.piece (T := recode e T) (U := recode e U) hl hr
      (rename_greedy e left) (rename_greedy e right)
    exact join.elim (fun h => Or.inl ⟨congrArg _ h.1, h.2⟩)
      (fun h => Or.inr ⟨rename_flip e h.1, h.2⟩)
  | separate K ht hu _ _ ihI ihO =>
    rw [rename_inside, rename_inside] at ihI
    rw [rename_outside, rename_outside] at ihO
    exact .separate K ht hu ihI ihO

private theorem renamed_bad (e : Λ ≃ Γ) (T U : Tree L Λ) :
    monochromeBad (recode e T) (recode e U) = monochromeBad T U := by
  classical
  ext D
  unfold monochromeBad
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  change (∃ P ∈ T.clusters, parentOf T D P ∧
    e.optionCongr (T.label D) = e.optionCongr (T.label P)) ↔ _
  simp only [Equiv.apply_eq_iff_eq]

private theorem renamed_mix (e : Λ ≃ Γ) {T : Tree L Λ} (m : Mixed T) : Mixed (recode e T) :=
  fun D hi P hp par => e.optionCongr.injective.ne (m D hi P hp par)

private theorem rename_mixed_bad (e : Λ ≃ Γ) {T U : Tree L Λ} (m : BadMixed T U) :
    BadMixed (recode e T) (recode e U) := fun C bad P parent =>
  e.optionCongr.injective.ne (m C bad P parent)

private noncomputable def toBool [Fintype Λ] (two : Fintype.card Λ = 2) : Λ ≃ Bool :=
  Fintype.equivOfCardEq (by simpa using two)

/-- **Optimal contraction over a two-element alphabet.** For any two label names and a mixed
tree, the minimum flip count is $\lceil\operatorname{diam}(T)/2\rceil-1$. A greedy trace
realizes it with exactly one contraction for each initial internal edge.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7 and Theorem 1) (not read; unverified)][briand2020labeledRF]. -/
theorem optimal_contraction_two_labels [Fintype Λ] (two : Fintype.card Λ = 2)
    (T : Tree L Λ) (mix : Mixed T) :
    IsLeast {f | ∃ U c, Reduction T U f c ∧ internalClusters L U.clusters = ∅}
      ((diameter T + 1) / 2 - 1) ∧
      ∃ U, ContractTree T U ((diameter T + 1) / 2 - 1) (internalClusters L T.clusters).card := by
  let e := toBool two
  obtain ⟨B, greedy⟩ := (optimal_contraction (recode e T) (renamed_mix e mix)).2
  have back := rename_greedy e.symm greedy
  rw [cancel] at back
  obtain ⟨r, star, _⟩ := greedy_edits back
  refine ⟨⟨⟨_, _, r, star⟩, ?_⟩, _, back⟩
  rintro f ⟨U, c, path, ready⟩
  exact diameter_flip_lower_bound mix path ready

/-- **Odd-diameter label choice over any two-element alphabet.** For a mixed tree with odd
diameter and at least two non-reference leaves, there are exactly two differently labeled
centers, and either label can be realized by an optimal greedy trace of
$\lceil\operatorname{diam}(T)/2\rceil-1$ flips.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 6–7 and Theorem 1) (not read; unverified)][briand2020labeledRF]. -/
theorem odd_two_labels [Fintype Λ] (two : Fintype.card Λ = 2) (T : Tree L Λ) (mix : Mixed T)
    (leaves : 2 ≤ L.card) (odd : diameter T % 2 = 1) :
    (∃ u v, centers T = {u,v} ∧ T.label u ≠ T.label v) ∧ ∀ b : Λ, ∃ U,
      ContractTree T U ((diameter T + 1) / 2 - 1) (internalClusters L T.clusters).card ∧
        U.label L = some b := by
  let e := toBool two
  obtain ⟨u, v, roots, diff⟩ := odd_centers (renamed_mix e mix) leaves odd
  refine ⟨⟨u, v, roots, fun h => diff (congrArg e.optionCongr h)⟩, ?_⟩
  intro b
  obtain ⟨B, run, color⟩ := odd_star_label (renamed_mix e mix) leaves odd (e b)
  have back := rename_greedy e.symm run
  rw [cancel] at back
  refine ⟨recode e.symm B, back, ?_⟩
  change e.symm.optionCongr (B.label L) = some b
  rw [color]
  exact congrArg some (e.symm_apply_apply b)

/-- **Exact decrease for arbitrary two-label names.** If contracting a monochromatic bad edge
of $T$ yields $V$, then $\delta(T,U)=\delta(V,U)+1$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemma 4) (not read; unverified)][briand2020labeledRF]. -/
theorem exact_bad_contraction [Fintype Λ] (two : Fintype.card Λ = 2) {T U V : Tree L Λ}
    {C : Finset X}
    (bad : C ∈ T.badEdges U) (drop : T.Contracts C V) : δ T U = δ V U + 1 := by
  let e := toBool two
  have eqn := monochrome_bad_distance (U := recode e U) bad (rename_drop e drop)
  rwa [rename_distance, rename_distance] at eqn

/-- **Paired-subtree approximation over any two-element alphabet.** Contract every initially
monochromatic bad edge in both trees, then apply center contractions on their matched maximal
bad subtrees. Matching and reversing the second side gives a walk from $T$ to $U$ of length
$d\le2\delta(T,U)$ in the original alphabet. The initial contractions are included in $d$.

Source: [S. Briand et al., *A generalized Robinson–Foulds distance for labeled trees*
(Lemmas 4, 6–7 and Theorems 1–2) (not read; unverified)][briand2020labeledRF]. -/
theorem two_approximation [Fintype Λ] (two : Fintype.card Λ = 2) (T U : Tree L Λ) : ∃ V W n,
    Reduction T V 0 (monochromeBad T U).card ∧ Reduction U W 0 (monochromeBad U T).card ∧
    V.clusters = T.clusters \ monochromeBad T U ∧ W.clusters = U.clusters \ monochromeBad U T ∧
    V.clusters ∩ W.clusters = T.clusters ∩ U.clusters ∧ BadMixed V W ∧ BadMixed W V ∧
    δ T U = δ V W + (monochromeBad T U).card + (monochromeBad U T).card ∧
    PairedSchedule V W (componentPairs V W) n ∧ ∃ w : (editGraph L Λ).Walk T U,
      w.length = (monochromeBad T U).card + (monochromeBad U T).card + n ∧
        (w.length : ℕ∞) ≤ 2 * δ T U := by
  let e := toBool two
  obtain ⟨V, W, n, left, right, lv, rwc, common, mv, mw, cost, sched, w, len, bound⟩ :=
    labeled_edit_two_approx (recode e T) (recode e U)
  simp only [renamed_bad, rename_distance] at left right lv rwc cost len bound
  have a := rename_reduction e.symm left
  have b := rename_reduction e.symm right
  rw [cancel] at a b
  let walk := (w.map (renameHom e.symm)).copy (cancel e T) (cancel e U)
  have wl : walk.length = w.length :=
    (SimpleGraph.Walk.length_copy ..).trans (SimpleGraph.Walk.length_map _ _)
  exact ⟨recode e.symm V, recode e.symm W, n, a, b, lv, rwc, common, rename_mixed_bad e.symm mv,
    rename_mixed_bad e.symm mw, by rwa [rename_distance],
    rename_schedule e.symm sched, walk, wl.trans len, wl ▸ bound⟩

end Domains.Biology.Phylogenetics.TwoLabelTreeEdits
