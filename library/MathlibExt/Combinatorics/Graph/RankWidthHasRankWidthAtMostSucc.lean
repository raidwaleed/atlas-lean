/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMost
public import MathlibExt.Combinatorics.SimpleGraph.RankWidth
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition


/-!
# Rank-width and tree-width

A finite graph of tree-width at most `k` has rank-width at most `k + 1`.
Choose a bag containing each vertex and recursively partition the decomposition tree
into branches. Merge these groups into a binary tree; every cut is separated by one bag.
Factoring its cut matrix through that bag bounds its rank by the bag's cardinality.
Suppressing the binary tree's root yields the required rank-decomposition.

## References

* S. Oum, *Rank-width is less than or equal to branch-width*, J. Graph Theory 57 (2008)
  239–244, source of the theorem; the separator argument is proved here.
* S. Oum, *Rank-width: algorithmic and structural results*, Discrete Appl. Math. 231 (2017)
  15–24, arXiv:1601.03800v2, Section 4.2.
-/

@[expose] public section

namespace SimpleGraph.HasTreewidthAtMost

open SimpleGraph.HasCliqueWidthAtMost

attribute [local instance] SimpleGraph.HasCliqueWidthAtMost.nodesFintype

private theorem cutRank_le_separator {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S B : Set V) (hB : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x ∈ B ∨ y ∈ B) :
    G.cutRank S ≤ B.ncard := by
  classical
  let A := G.adjMatrix (ZMod 2)
  let L : Matrix S B (ZMod 2) := fun x b =>
    if x.val ∈ B then if x.val = b.val then 1 else 0
    else if b.val ∈ S then 0 else A x b
  let R : Matrix B ↥Sᶜ (ZMod 2) := fun b y =>
    if b.val ∈ S then A b y else if b.val = y.val then 1 else 0
  have hmat : A.submatrix (fun x : S => x.val) (fun y : ↥Sᶜ => y.val) = L * R := by
    ext x y
    change A x y = ∑ b : B, L x b * R b y
    by_cases hx : x.val ∈ B
    · rw [Finset.sum_eq_single (⟨x, hx⟩ : B)]
      · simp [L, R, hx, x.property]
      · intro b _ hb
        have hne : x.val ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [L, hx, hne]
      · simp
    · by_cases hy : y.val ∈ B
      · rw [Finset.sum_eq_single (⟨y, hy⟩ : B)]
        · have hyS : y.val ∉ S := y.property
          simp [L, R, hx, hyS]
        · intro b _ hb
          by_cases hbS : b.val ∈ S
          · simp [L, hx, hbS]
          · have hne : b.val ≠ y.val := fun h => hb (Subtype.ext h)
            simp [R, hbS, hne]
        · simp
      · have hxy : ¬ G.Adj x y := fun h => (hB x x.property y y.property h).elim hx hy
        rw [Finset.sum_eq_zero]
        · simp [A, adjMatrix_apply, hxy]
        · intro b _
          by_cases hbS : b.val ∈ S
          · simp [L, hx, hbS]
          · have hne : b.val ≠ y.val := fun h => hy (h ▸ b.property)
            simp [R, hbS, hne]
  change (A.submatrix (fun x : S => x.val) (fun y : ↥Sᶜ => y.val)).rank ≤ B.ncard
  rw [hmat]
  have hcard : Fintype.card B = B.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans_eq hcard)

private def Hierarchy {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (S : Set V) : Prop :=
  S = ∅ ∨ ∃ t : Shape, ∃ e : Leaves t ≃ S,
    ∀ i, G.cutRank ((fun x => (e x).val) '' part t i) ≤ k

private theorem hierarchy_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) {k : ℕ} (hk : 1 ≤ k) : Hierarchy G k {v} := by
  classical
  let e : Leaves .tip ≃ ↥({v} : Set V) := Equiv.ofUnique _ _
  refine Or.inr ⟨.tip, e, fun i => ?_⟩
  have himage : (fun x => (e x).val) '' part .tip i = {v} := by
    change (Subtype.val ∘ e) '' Set.univ = {v}
    rw [Set.image_univ, EquivLike.range_comp, Subtype.range_val]
  rw [himage]
  exact (cutRank_le_separator G {v} {v} (fun _ hx _ _ _ => Or.inl hx)).trans
    (by simpa using hk)

private theorem hierarchy_union {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S U : Set V} (hS : Hierarchy G k S) (hU : Hierarchy G k U)
    (hd : Disjoint S U) (hcut : G.cutRank (S ∪ U) ≤ k) : Hierarchy G k (S ∪ U) := by
  classical
  rcases hS with rfl | ⟨a, e, ha⟩
  · simpa using hU
  rcases hU with rfl | ⟨b, f, hb⟩
  · rw [Set.union_empty]
    exact Or.inr ⟨a, e, ha⟩
  let ef : Leaves (.fork a b) ≃ ↥(S ∪ U) :=
    (Equiv.sumCongr e f).trans (Equiv.Set.union hd).symm
  refine Or.inr ⟨.fork a b, ef, ?_⟩
  rintro ((u | i) | j)
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inl (.inl u)) = S ∪ U := by
      change (Subtype.val ∘ ef) '' Set.univ = S ∪ U
      rw [Set.image_univ, EquivLike.range_comp, Subtype.range_val]
    simpa only [himage] using hcut
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inl (.inr i)) =
        (fun x => (e x).val) '' part a i := by
      rw [part, Set.image_image]
      rfl
    simpa only [himage] using ha i
  · have himage : (fun x => (ef x).val) '' part (.fork a b) (.inr j) =
        (fun x => (f x).val) '' part b j := by
      rw [part, Set.image_image]
      rfl
    simpa only [himage] using hb j

private def Branch {A : Type*} (T : SimpleGraph A) (c t : A) : Set A :=
  {x | (T.deleteEdges {s(c, t)}).Reachable c x}

private def ConstOff {A : Type*} (T : SimpleGraph A) (t : A) (U : Set A) : Prop :=
  ∀ u v, T.Adj u v → u ≠ t → v ≠ t → (u ∈ U ↔ v ∈ U)

/-- `Branch T c t` is constant along every edge of `T` avoiding `x`, where `x` is one of the
endpoints `c`, `t` of the deleted edge `s(c, t)`. -/
private theorem constOff_branch {A : Type*} (T : SimpleGraph A) (c t x : A)
    (hx : x = c ∨ x = t) : ConstOff T x (Branch T c t) := by
  intro u v huv hux hvx
  have he : s(u, v) ≠ s(c, t) := by
    intro h
    have hmem : x ∈ s(u, v) := h ▸ Sym2.mem_iff.mpr hx
    exact (Sym2.mem_iff.mp hmem).elim hux.symm hvx.symm
  have hadj : (T.deleteEdges {s(c, t)}).Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
  change (T.deleteEdges {s(c, t)}).Reachable c u ↔ (T.deleteEdges {s(c, t)}).Reachable c v
  rw [← ConnectedComponent.eq, ← ConnectedComponent.eq,
    ConnectedComponent.connectedComponentMk_eq_of_adj hadj]

private theorem constOff_branch_right {A : Type*} (T : SimpleGraph A) (c t : A) :
    ConstOff T t (Branch T c t) :=
  constOff_branch T c t t (Or.inr rfl)

private theorem constOff_branch_left {A : Type*} (T : SimpleGraph A) (c t : A) :
    ConstOff T c (Branch T c t) :=
  constOff_branch T c t c (Or.inl rfl)

private theorem walk_mem_iff_constOff {A : Type*} {T : SimpleGraph A} {t : A} {U : Set A}
    (hU : ConstOff T t U) {u v : A} (p : T.Walk u v)
    (hp : ∀ x ∈ p.support, x ≠ t) : u ∈ U ↔ v ∈ U := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    have hp' : ∀ x ∈ p.support, x ≠ t := fun x hx => hp x (by simp [hx])
    exact (hU u v huv (hp u (by simp)) (hp' v p.start_mem_support)).trans (ih hp')

private def Uniform {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (t : D.ι) (S : Set V) : Prop :=
  ∀ x y, G.Adj x y → x ∉ D.bag t → y ∉ D.bag t → (x ∈ S ↔ y ∈ S)

private theorem uniform_preimage {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (f : V → D.ι) (hf : ∀ v, v ∈ D.bag (f v)) (t : D.ι) (U : Set D.ι)
    (hU : ConstOff D.T t U) : Uniform D t (f ⁻¹' U) := by
  intro x y hxy hx hy
  obtain ⟨z, hxz, hyz⟩ := D.edge_mem x y hxy
  obtain ⟨p, hp, _⟩ := D.isTree.existsUnique_path (f x) z
  obtain ⟨q, hq, _⟩ := D.isTree.existsUnique_path z (f y)
  have hpt : ∀ s ∈ p.support, s ≠ t := by
    intro s hs hst
    subst s
    exact hx (D.coherent (f x) z t p hp hs ⟨hf x, hxz⟩)
  have hqt : ∀ s ∈ q.support, s ≠ t := by
    intro s hs hst
    subst s
    exact hy (D.coherent z (f y) t q hq hs ⟨hyz, hf y⟩)
  exact (walk_mem_iff_constOff hU p hpt).trans (walk_mem_iff_constOff hU q hqt)

private theorem uniform_union {V : Type*} {G : SimpleGraph V} {D : G.TreeDecomposition}
    {t : D.ι} {S U : Set V} (hS : Uniform D t S) (hU : Uniform D t U) :
    Uniform D t (S ∪ U) := by
  intro x y hxy hx hy
  exact or_congr (hS x y hxy hx hy) (hU x y hxy hx hy)

private theorem uniform_empty {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    (t : D.ι) : Uniform D t ∅ := by
  intro x y _ _ _
  simp

private theorem uniform_singleton {V : Type*} {G : SimpleGraph V} (D : G.TreeDecomposition)
    {t : D.ι} {v : V} (hv : v ∈ D.bag t) : Uniform D t {v} := by
  intro x y _ hx hy
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hyv : y ≠ v := fun h => hy (h ▸ hv)
  simp [hxv, hyv]

private theorem uniform_cutRank {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k) {t : D.ι} {S : Set V}
    (hS : Uniform D t S) : G.cutRank S ≤ k + 1 := by
  apply (cutRank_le_separator G S (D.bag t) ?_).trans
    (Set.encard_le_coe_iff_finite_ncard_le.mp (hD t)).2
  intro x hx y hy hxy
  by_cases hxt : x ∈ D.bag t
  · exact Or.inl hxt
  by_cases hyt : y ∈ D.bag t
  · exact Or.inr hyt
  exact False.elim (hy ((hS x y hxy hxt hyt).mp hx))

private theorem branch_not_parent {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {c t : A} (hct : T.Adj c t) : t ∉ Branch T c t := by
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hct))

private theorem branch_region_iff {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c x : A} {U : Set A} (hU : ConstOff T t U) (hct : T.Adj c t)
    (hx : x ∈ Branch T c t) : c ∈ U ↔ x ∈ U := by
  classical
  obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hx
  have hpt : ∀ s ∈ p.support, s ≠ t := by
    intro s hs hst
    subst s
    exact branch_not_parent hT hct (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p.takeUntil t hs, fun he => hp (p.edges_takeUntil_subset_edges hs he)⟩)
  exact walk_mem_iff_constOff hU p hpt

private theorem branch_subset_region {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c : A} {U : Set A} (hU : ConstOff T t U) (hc : c ∈ U) (hct : T.Adj c t) :
    Branch T c t ⊆ U :=
  fun _ hx => (branch_region_iff hT hU hct hx).mp hc

private theorem exists_branch {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t x : A} (hxt : x ≠ t) : ∃ c, T.Adj t c ∧ x ∈ Branch T c t := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path t x
  obtain ⟨c, htc, q, rfl⟩ := p.exists_eq_cons_of_ne hxt.symm
  refine ⟨c, htc, reachable_deleteEdges_iff_exists_walk.mpr ⟨q, ?_⟩⟩
  have ht := hp.isTrail.edges_nodup
  rw [Walk.edges_cons] at ht
  rw [Sym2.eq_swap]
  exact (List.nodup_cons.mp ht).1

private theorem branch_not_sibling {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c d : A} (htc : T.Adj t c) (htd : T.Adj t d) (hcd : c ≠ d) :
    c ∉ Branch T d t := by
  intro hc
  have he : s(c, t) ≠ s(d, t) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hcd h
    · exact htc.symm.ne h
  have hadj : (T.deleteEdges {s(d, t)}).Adj c t := deleteEdges_adj.mpr ⟨htc.symm, he⟩
  exact branch_not_parent hT htd.symm (hc.trans hadj.reachable)

private theorem branches_disjoint {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {t c d : A} (htc : T.Adj t c) (htd : T.Adj t d) (hcd : c ≠ d) :
    Disjoint (Branch T c t) (Branch T d t) := by
  apply Set.disjoint_left.mpr
  intro x hxc hxd
  exact branch_not_sibling hT htc htd hcd
    ((branch_region_iff hT (constOff_branch_right T d t) htc.symm hxc).mpr hxd)

private theorem hierarchy_finset_union {V I : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k) (t : D.ι)
    (S : I → Set V) (K : Finset I)
    (hS : ∀ i, Hierarchy G (k + 1) (S i) ∧ Uniform D t (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Hierarchy G (k + 1) (⋃ i ∈ K, S i) ∧ Uniform D t (⋃ i ∈ K, S i) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [Hierarchy, uniform_empty]
  | insert a K ha ih =>
    rw [Finset.set_biUnion_insert]
    have hU := uniform_union (hS a).2 ih.2
    exact ⟨hierarchy_union (hS a).1 ih.1 (Set.disjoint_iUnion₂_right.mpr fun i hi =>
      hd a i fun h => ha (h ▸ hi)) (uniform_cutRank D hD hU), hU⟩

private theorem hierarchy_region {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : G.TreeDecomposition) {k : ℕ} (hD : D.HasWidthAtMost k)
    (f : V → D.ι) (hf : ∀ v, v ∈ D.bag (f v))
    (U : Set D.ι) (t : D.ι) (ht : t ∈ U) (hU : ConstOff D.T t U) :
    Hierarchy G (k + 1) (f ⁻¹' U) := by
  classical
  have := D.finite
  have := Fintype.ofFinite D.ι
  induction U using WellFoundedLT.induction generalizing t with
  | ind U ih =>
    let S : V ⊕ D.ι → Set V
      | .inl v => if f v = t then {v} else ∅
      | .inr c => if D.T.Adj t c ∧ c ∈ U then f ⁻¹' Branch D.T c t else ∅
    have hS : ∀ i, Hierarchy G (k + 1) (S i) ∧ Uniform D t (S i) := by
      rintro (v | c) <;> dsimp only [S] <;> split_ifs with h
      · exact ⟨hierarchy_singleton G v (by omega), uniform_singleton D (h ▸ hf v)⟩
      · exact ⟨Or.inl rfl, uniform_empty D t⟩
      · have hlt : Branch D.T c t ⊂ U :=
          (Set.ssubset_iff_of_subset (branch_subset_region D.isTree hU h.2 h.1.symm)).mpr
            ⟨t, ht, branch_not_parent D.isTree h.1.symm⟩
        exact ⟨ih _ hlt c Reachable.rfl (constOff_branch_left D.T c t),
          uniform_preimage D f hf t _ (constOff_branch_right D.T c t)⟩
      · exact ⟨Or.inl rfl, uniform_empty D t⟩
    have hvc {v : V} {c : D.ι} (hv : f v = t) (hc : D.T.Adj t c) :
        v ∉ f ⁻¹' Branch D.T c t := fun h => branch_not_parent D.isTree hc.symm (hv ▸ h)
    have hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
      rintro (v | c) (w | d) hij <;> dsimp only [S] <;> split_ifs with h h' <;>
        try simp only [Set.disjoint_empty, Set.empty_disjoint]
      · exact Set.disjoint_singleton.mpr fun he => hij (congrArg Sum.inl he)
      · exact (Set.disjoint_singleton_right.mpr (hvc h h'.1)).symm
      · exact Set.disjoint_singleton_right.mpr (hvc h' h.1)
      · exact (branches_disjoint D.isTree h.1 h'.1 fun he => hij (congrArg Sum.inr he)).preimage f
    have hcover : (⋃ i, S i) = f ⁻¹' U := by
      refine (Set.iUnion_subset ?_).antisymm fun x hx => Set.mem_iUnion.mpr ?_
      · rintro (v | c) <;> dsimp only [S] <;> split_ifs with h
        · simpa [h] using ht
        · exact Set.empty_subset _
        · exact Set.preimage_mono (branch_subset_region D.isTree hU h.2 h.1.symm)
        · exact Set.empty_subset _
      · by_cases hxt : f x = t
        · exact ⟨.inl x, by simp [S, hxt]⟩
        · obtain ⟨c, htc, hxc⟩ := exists_branch D.isTree hxt
          have hcU := (branch_region_iff D.isTree hU htc.symm hxc).mpr hx
          exact ⟨.inr c, by simpa [S, htc, hcU] using hxc⟩
    simpa [hcover] using (hierarchy_finset_union D hD t S Finset.univ hS hdis).1

private theorem hierarchy_hasRankWidthAtMost {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (h : Hierarchy G k Set.univ) : G.HasRankWidthAtMost k := by
  classical
  rcases h with he | ⟨t, e, ht⟩
  · have : IsEmpty V := ⟨fun v => Set.notMem_empty v (he ▸ Set.mem_univ v)⟩
    exact Or.inl (by simp)
  let eV : Leaves t ≃ V := e.trans (Equiv.Set.univ V)
  cases t with
  | nil => exact Or.inl (by simpa using (Fintype.card_congr eV.symm).le)
  | node _ a b =>
    refine Or.inr ⟨decomposition a b eV, ?_⟩
    have hr (x : Nodes a ⊕ Nodes b) : G.cutRank (eV '' finalPart a b x) ≤ k := by
      cases x with
      | inl x => exact ht (.inl (.inr x))
      | inr x => exact ht (.inr x)
    intro i j hij
    change (finalTree a b).Adj i j at hij
    rcases final_boundary a b hij with hi | hj
    · rw [decomposition_side a b eV hi]
      exact hr i
    · rw [decomposition_side_compl a b eV hj, cutRank_compl,
        decomposition_side a b eV hj]
      exact hr j

/-- **Rank-width is at most tree-width plus one.** A finite graph of tree-width at most `k` has
rank-width at most `k + 1` (Oum, *Rank-width: algorithmic and structural results*,
arXiv:1601.03800v2, Section 4.2, citing S. Oum, *Rank-width is less than or equal to
branch-width*, J. Graph Theory, 2008). The converse fails: complete graphs have rank-width at
most one (`SimpleGraph.cutRank_top_le_one`) but unbounded tree-width
(`SimpleGraph.hasTreewidthAtMost_top_iff`). -/
public theorem hasRankWidthAtMost_succ {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthAtMost k) : G.HasRankWidthAtMost (k + 1) := by
  classical
  obtain ⟨D, hD⟩ := h
  let f (v : V) : D.ι := (D.cover v).choose
  have hf : ∀ v, v ∈ D.bag (f v) := fun v => (D.cover v).choose_spec
  obtain ⟨t⟩ := D.isTree.connected.nonempty
  apply hierarchy_hasRankWidthAtMost
  have hU : ConstOff D.T t Set.univ := by intro u v _ _ _; rfl
  simpa only [Set.preimage_univ] using
    hierarchy_region D hD f hf Set.univ t (Set.mem_univ t) hU

end SimpleGraph.HasTreewidthAtMost
