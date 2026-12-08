/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.GraphTheory.CutConductance

open EndpointMapMultigraph

private lemma mem_cut_iff {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (X : Finset V) (e : E) :
    e ∈ EndpointMapMultigraph.cut end₁ end₂ X ↔
      (end₁ e ∈ X ∧ end₂ e ∉ X) ∨ (end₁ e ∉ X ∧ end₂ e ∈ X) := by
  classical
  unfold EndpointMapMultigraph.cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : end₁ e ∈ X <;> by_cases h2 : end₂ e ∈ X <;> simp [h1, h2]

private lemma degree_eq_card_incident (G : FiniteMultigraph) (v : G.Vertex) :
    G.degree v =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ) := by
  classical
  simp only [FiniteMultigraph.degree, EndpointMapMultigraph.weightedDegree,
    FiniteMultigraph.loopOnceWeight, EndpointMapMultigraph.incident]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : G.end₁ e = v <;> by_cases h2 : G.end₂ e = v
  · simp [h1, h2]
    norm_num
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma boundaryDegree_add_induce_card (G : FiniteMultigraph)
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S) :
    G.boundaryDegree S v +
      (EndpointMapMultigraph.incident (G.induce S).end₁ (G.induce S).end₂
        ⟨v, hv⟩ Finset.univ).card =
      (EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card := by
  classical
  let A := EndpointMapMultigraph.incident G.end₁ G.end₂ v
    (EndpointMapMultigraph.cut G.end₁ G.end₂ S)
  let B := (EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).filter
    (fun e => G.end₁ e ∈ S ∧ G.end₂ e ∈ S)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    simp only [A, B, EndpointMapMultigraph.mem_incident, EndpointMapMultigraph.cut,
      Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
    have h1 : G.end₁ e ∈ S := heB.2.1
    have h2 : G.end₂ e ∈ S := heB.2.2
    simp [h1, h2] at heA
  have hunion : A ∪ B = EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ := by
    ext e
    simp only [Finset.mem_union, A, B, EndpointMapMultigraph.mem_incident,
      EndpointMapMultigraph.cut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hinc⟩ | ⟨hinc, _⟩) <;> exact hinc
    · intro hinc
      by_cases h1 : G.end₁ e ∈ S <;> by_cases h2 : G.end₂ e ∈ S
      · exact Or.inr ⟨hinc, h1, h2⟩
      · exact Or.inl ⟨by simp [h1, h2], hinc⟩
      · exact Or.inl ⟨by simp [h1, h2], hinc⟩
      · rcases hinc with rfl | rfl
        · exact (h1 hv).elim
        · exact (h2 hv).elim
  have hBcard :
      (EndpointMapMultigraph.incident (G.induce S).end₁ (G.induce S).end₂
        ⟨v, hv⟩ Finset.univ).card = B.card := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      have hinc : (G.induce S).end₁ e = ⟨v, hv⟩ ∨ (G.induce S).end₂ e = ⟨v, hv⟩ :=
        ((EndpointMapMultigraph.mem_incident _ _ _ _ _).mp he).2
      have hinc' : G.end₁ e.val = v ∨ G.end₂ e.val = v := by
        simpa [FiniteMultigraph.induce, Subtype.mk.injEq] using hinc
      simp only [B, Finset.mem_filter, EndpointMapMultigraph.mem_incident,
        Finset.mem_univ, true_and]
      exact ⟨hinc', e.property⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro e he
      simp only [B, Finset.mem_filter, EndpointMapMultigraph.mem_incident,
        Finset.mem_univ, true_and] at he
      refine ⟨⟨e, he.2⟩, ?_, rfl⟩
      refine (EndpointMapMultigraph.mem_incident _ _ _ _ _).mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [FiniteMultigraph.induce, Subtype.mk.injEq] using he.1
  rw [FiniteMultigraph.boundaryDegree, hBcard, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma boundaryDegree_eq_sub (G : FiniteMultigraph)
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S) :
    (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩ := by
  rw [degree_eq_card_incident G v, degree_eq_card_incident (G.induce S) ⟨v, hv⟩]
  have h := boundaryDegree_add_induce_card G S v hv
  have hR : (G.boundaryDegree S v : ℝ) +
      ((EndpointMapMultigraph.incident (G.induce S).end₁ (G.induce S).end₂
        ⟨v, hv⟩ Finset.univ).card : ℝ) =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ) := by
    exact_mod_cast h
  linarith

private lemma degreePreservingInduce_degree_eq (G : FiniteMultigraph)
    (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S) :
    (G.degreePreservingInduce S).degree ⟨v, hv⟩ = G.degree v := by
  classical
  rw [degree_eq_card_incident (G.degreePreservingInduce S) ⟨v, hv⟩, degree_eq_card_incident G v]
  let H := G.induce S
  let H' := G.degreePreservingInduce S
  let I := EndpointMapMultigraph.incident H'.end₁ H'.end₂ ⟨v, hv⟩ Finset.univ
  let I₁ := EndpointMapMultigraph.incident H.end₁ H.end₂ ⟨v, hv⟩ Finset.univ
  let I₂ := (Finset.univ : Finset (Fin (G.boundaryDegree S v)))
  have hcard : I.card = I₁.card + I₂.card := by
    let f1 : H.Edge → H'.Edge := Sum.inl
    let f2 : Fin (G.boundaryDegree S v) → H'.Edge := fun i => Sum.inr ⟨⟨v, hv⟩, i⟩
    have hsplit : I = (I₁.image f1) ∪ (I₂.image f2) := by
      ext e
      rcases e with e | ⟨w, i⟩
      · constructor
        · intro he
          have hinc : H.end₁ e = ⟨v, hv⟩ ∨ H.end₂ e = ⟨v, hv⟩ :=
            ((EndpointMapMultigraph.mem_incident _ _ _ _ _).mp he).2
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨e, (EndpointMapMultigraph.mem_incident _ _ _ _ _).mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩)
        · intro he
          rcases Finset.mem_union.mp he with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e', he', heq⟩
            cases heq
            have hinc := ((EndpointMapMultigraph.mem_incident _ _ _ _ _).mp he').2
            exact (EndpointMapMultigraph.mem_incident _ _ _ _ _).mpr ⟨Finset.mem_univ _, hinc⟩
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            cases h
      · constructor
        · intro he
          have hinc : w = ⟨v, hv⟩ ∨ w = ⟨v, hv⟩ :=
            ((EndpointMapMultigraph.mem_incident _ _ _ _ _).mp he).2
          have hw : w = ⟨v, hv⟩ := hinc.elim id id
          subst hw
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · intro he
          rcases Finset.mem_union.mp he with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
            cases h
          · rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
            cases heq
            exact (EndpointMapMultigraph.mem_incident _ _ _ _ _).mpr
              ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hdisj : Disjoint (I₁.image f1) (I₂.image f2) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨_, _, h⟩
      cases h
    have hf1 : Function.Injective f1 := fun _ _ h => Sum.inl_injective h
    have hf2 : Function.Injective f2 := fun _ _ h => by
      cases h
      rfl
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective I₁ hf1,
      Finset.card_image_of_injective I₂ hf2]
  have hI₂ : I₂.card = G.boundaryDegree S v := by simp [I₂]
  have hsum : I.card = (EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card := by
    rw [hcard, hI₂, add_comm]
    exact boundaryDegree_add_induce_card G S v hv
  exact_mod_cast hsum

private lemma cutSize_le_volume (G : FiniteMultigraph) (T : Finset G.Vertex) :
    (G.cutSize T : ℝ) ≤ G.volume T := by
  classical
  have hvol : G.volume T =
      ∑ v ∈ T, ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ) := by
    simp only [FiniteMultigraph.volume, EndpointMapMultigraph.volume]
    refine Finset.sum_congr rfl fun v _ => degree_eq_card_incident G v
  rw [hvol]
  have hnat : G.cutSize T ≤
      ∑ v ∈ T, (EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card := by
    rw [FiniteMultigraph.cutSize]
    have hsub : EndpointMapMultigraph.cut G.end₁ G.end₂ T ⊆
        T.biUnion (fun v => EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ) := by
      intro e he
      simp only [EndpointMapMultigraph.cut, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_biUnion, EndpointMapMultigraph.mem_incident, Finset.mem_univ, true_and]
      by_cases h1 : G.end₁ e ∈ T
      · exact ⟨G.end₁ e, h1, Or.inl rfl⟩
      · by_cases h2 : G.end₂ e ∈ T
        · exact ⟨G.end₂ e, h2, Or.inr rfl⟩
        · simp [h1, h2] at he
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hnat

private lemma cutSize_compl (G : FiniteMultigraph) (T : Finset G.Vertex) :
    G.cutSize (Finset.univ \ T) = G.cutSize T := by
  classical
  simp only [FiniteMultigraph.cutSize, EndpointMapMultigraph.cut]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases h1 : G.end₁ e ∈ T <;> by_cases h2 : G.end₂ e ∈ T <;> simp [h1, h2]

private lemma cutConductance_le_one (G : FiniteMultigraph) (T : Finset G.Vertex)
    (hT : G.IsAdmissibleCut T) : G.cutConductance T hT ≤ 1 := by
  rw [FiniteMultigraph.cutConductance, div_le_one (lt_min hT.1 hT.2)]
  refine le_min (cutSize_le_volume G T) ?_
  rw [← cutSize_compl G T]
  exact cutSize_le_volume G (Finset.univ \ T)

private lemma degreePreservingInduce_cutSize_eq (G : FiniteMultigraph)
    (S : Finset G.Vertex) (T : Finset (G.induce S).Vertex) :
    (G.degreePreservingInduce S).cutSize T = (G.induce S).cutSize T := by
  classical
  let E' := (G.induce S).Edge ⊕
    (Σ v : {v : G.Vertex // v ∈ S}, Fin (G.boundaryDegree S v.val))
  let C₁ : Finset E' := EndpointMapMultigraph.cut (G.degreePreservingInduce S).end₁
    (G.degreePreservingInduce S).end₂ T
  let C₂ : Finset (G.induce S).Edge :=
    EndpointMapMultigraph.cut (G.induce S).end₁ (G.induce S).end₂ T
  have hEq : C₁ = C₂.image Sum.inl := by
    ext e
    rcases e with e' | p
    · constructor
      · intro h
        have h' := (mem_cut_iff (G.degreePreservingInduce S).end₁
          (G.degreePreservingInduce S).end₂ T (Sum.inl e')).mp h
        exact Finset.mem_image.mpr
          ⟨e', (mem_cut_iff (G.induce S).end₁ (G.induce S).end₂ T e').mpr h', rfl⟩
      · intro h
        rcases Finset.mem_image.mp h with ⟨e'', he'', heq⟩
        cases heq
        have h' := (mem_cut_iff (G.induce S).end₁ (G.induce S).end₂ T e').mp he''
        exact (mem_cut_iff (G.degreePreservingInduce S).end₁
          (G.degreePreservingInduce S).end₂ T (Sum.inl e')).mpr h'
    · constructor
      · intro h
        have h' := (mem_cut_iff (G.degreePreservingInduce S).end₁
          (G.degreePreservingInduce S).end₂ T (Sum.inr p)).mp h
        rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (h2 h1).elim
        · exact (h1 h2).elim
      · intro h
        rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
        cases heq
  change C₁.card = C₂.card
  rw [hEq, Finset.card_image_of_injective C₂ Sum.inl_injective]

private lemma induce_volume_le_degreePreservingInduce (G : FiniteMultigraph)
    (S : Finset G.Vertex) (T : Finset (G.induce S).Vertex) :
    (G.induce S).volume T ≤ (G.degreePreservingInduce S).volume T := by
  simp only [FiniteMultigraph.volume, EndpointMapMultigraph.volume]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 : (G.degreePreservingInduce S).degree v = G.degree v.val :=
    degreePreservingInduce_degree_eq G S v.val v.property
  have h2 : (G.boundaryDegree S v.val : ℝ) = G.degree v.val - (G.induce S).degree v :=
    boundaryDegree_eq_sub G S v.val v.property
  have h3 : (0 : ℝ) ≤ (G.boundaryDegree S v.val : ℝ) := Nat.cast_nonneg _
  change (G.induce S).degree v ≤ (G.degreePreservingInduce S).degree v
  linarith

private lemma degreePreservingInduce_conductance_le (G : FiniteMultigraph)
    (S : Finset G.Vertex) :
    (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance := by
  classical
  let H := G.induce S
  let H' := G.degreePreservingInduce S
  change H'.conductance ≤ H.conductance
  simp only [FiniteMultigraph.conductance]
  split_ifs with hH' hH hH
  · -- Both `H'` and `H` have admissible cuts.
    have hmin_mem := Finset.min'_mem _ hH
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmin_mem
    obtain ⟨T, hTfilt, hTeq⟩ := hmin_mem
    have hT : H.IsAdmissibleCut T := (Finset.mem_filter.mp hTfilt).2
    have hT' : H'.IsAdmissibleCut T :=
      ⟨lt_of_lt_of_le hT.1 (induce_volume_le_degreePreservingInduce G S T),
       lt_of_lt_of_le hT.2 (induce_volume_le_degreePreservingInduce G S (Finset.univ \ T))⟩
    have hmem' : H'.cutConductance T hT' ∈
        ((Finset.univ.filter H'.IsAdmissibleCut).attach.image fun U =>
          H'.cutConductance U.val (Finset.mem_filter.mp U.property).2) := by
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT'⟩, rfl⟩
    refine (Finset.min'_le _ _ hmem').trans ?_
    rw [← hTeq]
    simp only [FiniteMultigraph.cutConductance]
    rw [degreePreservingInduce_cutSize_eq G S T]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (lt_min hT.1 hT.2)
      (min_le_min (induce_volume_le_degreePreservingInduce G S T)
        (induce_volume_le_degreePreservingInduce G S (Finset.univ \ T)))
  · -- `H'` has an admissible cut, `H` does not (`H.conductance = 1`).
    have hmin_mem := Finset.min'_mem _ hH'
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmin_mem
    obtain ⟨T, hTfilt, hTeq⟩ := hmin_mem
    rw [← hTeq]
    exact cutConductance_le_one H' T (Finset.mem_filter.mp hTfilt).2
  · -- Impossible: `H` has an admissible cut, so `H'` must too.
    exfalso
    obtain ⟨val, hval⟩ := hH
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hval
    obtain ⟨T, hTfilt, _⟩ := hval
    have hT : H.IsAdmissibleCut T := (Finset.mem_filter.mp hTfilt).2
    have hT' : H'.IsAdmissibleCut T :=
      ⟨lt_of_lt_of_le hT.1 (induce_volume_le_degreePreservingInduce G S T),
       lt_of_lt_of_le hT.2 (induce_volume_le_degreePreservingInduce G S (Finset.univ \ T))⟩
    exact hH' ⟨H'.cutConductance T hT', by
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT'⟩, rfl⟩⟩
  · exact le_rfl

/-- **Cut conductance and degree-preserving induced subgraphs.** For every finite multigraph `G`:
* every vertex `v` has degree equal to the number of edges incident to `v`, a self-loop counted
  once;
* for every vertex set `S` and `v ∈ S`, writing `deg_G(v)` for the degree of `v` in `G` and
  `deg_{G[S]}(v)` for its degree in the induced graph `G[S]`,
  `boundaryDegree S v = deg_G(v) - deg_{G[S]}(v)`;
* for every vertex set `S` and `v ∈ S`, the degree of `v` in the degree-preserving induced graph
  `G{S}` equals `deg_G(v)`;
* for every vertex set `S`, the conductance of `G{S}` is at most that of `G[S]`.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2. -/
public theorem cutConductanceAndDegreePreservingInducedSubgraphs
    (G : FiniteMultigraph) :
    (∀ v : G.Vertex, G.degree v =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ)) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.degreePreservingInduce S).degree ⟨v, hv⟩ = G.degree v) ∧
    (∀ S : Finset G.Vertex,
      (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance) :=
  ⟨degree_eq_card_incident G, boundaryDegree_eq_sub G,
   degreePreservingInduce_degree_eq G, degreePreservingInduce_conductance_le G⟩

end WantedExt.GraphTheory.CutConductance
