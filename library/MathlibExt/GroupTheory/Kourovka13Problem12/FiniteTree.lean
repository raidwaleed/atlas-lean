/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Weight
public import MathlibExt.Combinatorics.SimpleGraph.GraphAction
import MathlibExt.GroupTheory.Kourovka13Problem12.TreeBound
import MathlibExt.GroupTheory.Kourovka13Problem12.Hull
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Cocompact trees with finite edge stabilizers
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

universe u

/- A simplicial tree with finite edge stabilizers and a cocompact action without inversions. -/
structure FiniteTree (G : Type u) [Group G] where
  X : Type u
  [act : MulAction G X]
  T : SimpleGraph X
  [gact : GraphAction G T]
  tree : T.IsTree
  noinv : ∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x
  finite_edge : ∀ d : T.Dart, Finite (stabilizer G d)
  finite_vertices : Finite (orbitRel.Quotient G X)
  finite_darts : Finite (orbitRel.Quotient G T.Dart)

attribute [instance] FiniteTree.act FiniteTree.gact FiniteTree.finite_edge
  FiniteTree.finite_vertices FiniteTree.finite_darts

namespace FiniteTree

variable {G H : Type u} [Group G] [Group H]

/- The weighted number of edge orbits minus the weighted number of vertex orbits. -/
noncomputable def kappa (T : FiniteTree G) : ℝ := weight G T.T.Dart / 2 - weight G T.X

/- The number `kappa` is bounded by the number of generators of the group. -/
theorem kappa_le (T : FiniteTree G) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    T.kappa ≤ S.card := by
  have := tree_weight_le T.tree T.noinv S hS
  unfold kappa
  linarith

variable (G) in
/- The tree with a single vertex. -/
def point : FiniteTree G :=
  letI : MulAction G PUnit :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : GraphAction G (⊥ : SimpleGraph PUnit) := ⟨fun _ _ _ h => h.elim⟩
  { X := PUnit
    T := ⊥
    tree := IsTree.of_subsingleton
    noinv := fun _ _ h => h.elim
    finite_edge := fun d => d.adj.elim
    finite_vertices := Quotient.finite _
    finite_darts :=
      have : IsEmpty (⊥ : SimpleGraph PUnit.{u + 1}).Dart := ⟨fun d => d.adj.elim⟩
      Quotient.finite _ }

/- The number `kappa` of the tree with a single vertex. -/
theorem kappa_point : (point G).kappa = - (Nat.card G : ℝ)⁻¹ := by
  have : IsEmpty (point G).T.Dart := ⟨fun d => d.adj.elim⟩
  let _ : Unique (point G).X := inferInstanceAs (Unique PUnit)
  have h : weight G (point G).X = (Nat.card G : ℝ)⁻¹ := weight_unique
  rw [kappa, weight_empty, h]
  simp

/- Transport of the action along an isomorphism. -/
def map (e : G ≃* H) (T : FiniteTree G) : FiniteTree H :=
  letI act : MulAction H T.X := MulAction.compHom T.X e.symm.toMonoidHom
  letI gact : GraphAction H T.T := ⟨fun h => GraphAction.smul_adj (e.symm h)⟩
  { X := T.X
    T := T.T
    tree := T.tree
    noinv x y h g := T.noinv x y h (e.symm g)
    finite_edge d := by
      have := T.finite_edge d
      refine Finite.of_injective (fun h : stabilizer H d =>
        (⟨e.symm h.val, h.property⟩ : stabilizer G d)) fun a b h => ?_
      exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    finite_vertices := by
      refine Finite.of_surjective (Quotient.map' id (by
        rintro _ b ⟨g, rfl⟩
        exact ⟨e g, congrArg (· • b) (e.symm_apply_apply g)⟩) :
          orbitRel.Quotient G T.X → orbitRel.Quotient H T.X) fun ω => ?_
      induction ω using Quotient.inductionOn' with | h x => exact ⟨Quotient.mk'' x, rfl⟩
    finite_darts := by
      refine Finite.of_surjective (Quotient.map' id (by
        rintro _ b ⟨g, rfl⟩
        exact ⟨e g, congrArg (· • b) (e.symm_apply_apply g)⟩) :
          orbitRel.Quotient G T.T.Dart → orbitRel.Quotient H T.T.Dart) fun ω => ?_
      induction ω using Quotient.inductionOn' with | h x => exact ⟨Quotient.mk'' x, rfl⟩ }

/- The number `kappa` is preserved by transport along an isomorphism. -/
theorem kappa_map (e : G ≃* H) (T : FiniteTree G) : (T.map e).kappa = T.kappa := by
  have h₁ : weight G T.X = weight H (T.map e).X :=
    weight_equiv e (Equiv.refl _) fun g x => congrArg (· • x) (e.symm_apply_apply g).symm
  have h₂ : weight G T.T.Dart = weight H (T.map e).T.Dart :=
    weight_equiv e (Equiv.refl _) fun g x => congrArg (· • x) (e.symm_apply_apply g).symm
  rw [kappa, kappa, h₁, h₂]

/- Orders of a finite subgroup and of a larger subgroup, compared through their inverses. -/
private theorem inv_card_gap {A B : Subgroup G} (h : A ≤ B) [Finite A] (hne : A ≠ B) {M : ℕ}
    (hM : Nat.card A ≤ M) : 1 / (2 * M : ℝ) + (Nat.card B : ℝ)⁻¹ ≤ (Nat.card A : ℝ)⁻¹ := by
  have ha : (0 : ℝ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
  have h₁ : 1 / (2 * M : ℝ) ≤ (Nat.card A : ℝ)⁻¹ / 2 := by
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (Nat.cast_le.mpr hM)) (by norm_num)
  have h₂ : (Nat.card B : ℝ)⁻¹ ≤ (Nat.card A : ℝ)⁻¹ / 2 := by
    rcases finite_or_infinite B with hB | hB
    · obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le h
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have hB' := Nat.card_pos (α := B)
        interval_cases k
        · omega
        · exact hne (Subgroup.eq_of_le_of_card_ge h (by omega))
      rw [hk, Nat.cast_mul, mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) (inv_nonneg.mpr ha.le)
      exact_mod_cast hk2
    · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]
      positivity
  linarith

/- The number `kappa` is bounded below when some infinite vertex stabilizer is proper. -/
theorem kappa_pos (T : FiniteTree G) {M : ℕ} (hM : ∀ d : T.T.Dart, Nat.card (stabilizer G d) ≤ M)
    (x : T.X) (hx : Infinite (stabilizer G x)) (hg : ∃ g : G, g • x ≠ x) :
    1 / (2 * M : ℝ) ≤ T.kappa := by
  classical
  -- distance to the orbit of `x`
  let D (y : T.X) : ℕ := sInf {n | ∃ g : G, T.T.dist y (g • x) = n}
  have D_le (y) (g : G) : D y ≤ T.T.dist y (g • x) := Nat.sInf_le ⟨g, rfl⟩
  have D_spec (y) : ∃ g : G, T.T.dist y (g • x) = D y :=
    Nat.sInf_mem (s := {n | ∃ g : G, T.T.dist y (g • x) = n}) ⟨_, 1, rfl⟩
  have D_smul (k : G) (y) : D (k • y) = D y := by
    have key (k : G) (y) : D (k • y) ≤ D y := by
      obtain ⟨g, hg⟩ := D_spec y
      rw [← hg, ← TreeSides.dist_smul (T := T.T) k, ← mul_smul]
      exact D_le _ _
    exact le_antisymm (key k y) (by simpa using key k⁻¹ (k • y))
  have D_adj {a b} (h : T.T.Adj a b) : D a ≤ D b + 1 := by
    obtain ⟨g, hg⟩ := D_spec b
    have h₁ := D_le a g
    have h₂ := T.tree.connected.dist_triangle (u := a) (v := b) (w := g • x)
    rw [dist_eq_one_iff_adj.mpr h] at h₂
    omega
  have D_zero {y} (h : D y = 0) : ∃ g : G, g • x = y := by
    obtain ⟨g, hg⟩ := D_spec y
    exact ⟨g, (T.tree.connected.dist_eq_zero_iff.mp (hg.trans h)).symm⟩
  have D_down {y} (h : D y ≠ 0) : ∃ z, T.T.Adj y z ∧ D z < D y := by
    obtain ⟨g, hg⟩ := D_spec y
    have hne : y ≠ g • x := fun he => h (by rw [← hg, he, dist_self])
    obtain ⟨z, hz, hd⟩ := exists_parent T.tree.connected hne
    rw [T.T.dist_comm (u := g • x), T.T.dist_comm (u := g • x)] at hd
    exact ⟨z, hz, by have := D_le z g; omega⟩
  let _ := Fintype.ofFinite (orbitRel.Quotient G T.X)
  let _ := Fintype.ofFinite (orbitRel.Quotient G T.T.Dart)
  let I := {ω : orbitRel.Quotient G T.X // D ω.out ≠ 0}
  have hI (i : I) : ∃ d : T.T.Dart, d.fst = i.val.out ∧ D d.snd < D d.fst := by
    obtain ⟨z, hz, hd⟩ := D_down i.property
    exact ⟨⟨(_, z), hz⟩, rfl, hd⟩
  choose e he₁ he₂ using hI
  let j : I ⊕ I → orbitRel.Quotient G T.T.Dart :=
    Sum.elim (fun i => Quotient.mk'' (e i)) (fun i => Quotient.mk'' (e i).symm)
  have mk_fst {d d' : T.T.Dart}
      (h : (Quotient.mk'' d : orbitRel.Quotient G T.T.Dart) = Quotient.mk'' d') :
      ∃ k : G, k • d' = d := Quotient.exact h
  have idx {d : T.T.Dart} {i : I} {k : G} (h : k • e i = d) :
      (Quotient.mk'' d.fst : orbitRel.Quotient G T.X) = i.val := by
    rw [← h, ← Quotient.out_eq i.val]
    refine Quotient.sound ⟨k, ?_⟩
    change k • i.val.out = k • (e i).fst
    rw [he₁]
  have hj : Function.Injective j := by
    have cross (i i' : I) (h : (Quotient.mk'' (e i) : orbitRel.Quotient G T.T.Dart) =
        Quotient.mk'' (e i').symm) : False := by
      obtain ⟨k, hk⟩ := mk_fst h
      have h₁ : D (e i).fst = D (e i').snd := by rw [← hk]; exact D_smul k _
      have h₂ : D (e i).snd = D (e i').fst := by rw [← hk]; exact D_smul k _
      have := he₂ i
      have := he₂ i'
      omega
    have same (i i' : I) (h : (Quotient.mk'' (e i) : orbitRel.Quotient G T.T.Dart) =
        Quotient.mk'' (e i')) : i = i' := by
      obtain ⟨k, hk⟩ := mk_fst h
      have h₁ := idx hk
      have h₂ := idx (one_smul G (e i))
      exact Subtype.ext (h₂.symm.trans h₁)
    rintro (i | i) (i' | i') h
    · exact congrArg Sum.inl (same i i' h)
    · exact (cross i i' h).elim
    · exact (cross i' i h.symm).elim
    · refine congrArg Sum.inr (same i i' ?_)
      obtain ⟨k, hk⟩ := mk_fst h
      exact Quotient.sound ⟨k, congrArg Dart.symm hk⟩
  let c (q : orbitRel.Quotient G T.T.Dart) : ℝ := (Nat.card (stabilizer G q.out) : ℝ)⁻¹
  let w (ω : orbitRel.Quotient G T.X) : ℝ := (Nat.card (stabilizer G ω.out) : ℝ)⁻¹
  let ce (i : I) : ℝ := (Nat.card (stabilizer G (e i)) : ℝ)⁻¹
  have hc (d : T.T.Dart) : c (Quotient.mk'' d) = (Nat.card (stabilizer G d) : ℝ)⁻¹ := by
    unfold c
    rw [card_stabilizer_out]
  have c0 (q) : 0 ≤ c q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have cM (q) : 1 / (M : ℝ) ≤ c q := by
    rw [one_div]
    exact inv_anti₀ (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (hM _))
  have hw : weight G T.X = ∑ i : I, w i.val := by
    rw [weight, finsum_eq_sum_of_fintype,
      ← Fintype.sum_subtype_add_sum_subtype (fun ω : orbitRel.Quotient G T.X => D ω.out ≠ 0),
      add_eq_left]
    refine Finset.sum_eq_zero fun ω _ => ?_
    obtain ⟨g, hg⟩ := D_zero (not_not.mp ω.property)
    rw [← hg, card_stabilizer_smul_eq, Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero]
  have hd : weight G T.T.Dart = ∑ q, c q := finsum_eq_sum_of_fintype _
  have hsum : ∑ t, c (j t) = 2 * ∑ i, ce i := by
    rw [Fintype.sum_sum_type, two_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => hc (e i))
      (Finset.sum_congr rfl fun i _ => ?_)
    have h : stabilizer G (e i).symm = stabilizer G (e i) := by
      ext g
      exact ⟨fun h => Dart.symm_involutive.injective h, fun h => congrArg Dart.symm h⟩
    exact (hc (e i).symm).trans (by rw [h])
  have himg : ∑ q ∈ Finset.univ.image j, c q = ∑ t, c (j t) :=
    Finset.sum_image fun a _ b _ h => hj h
  have hle : ∑ t, c (j t) ≤ ∑ q, c q := by
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => c0 q
  have gap (i : I) (hne : stabilizer G (e i) ≠ stabilizer G i.val.out) :
      1 / (2 * M : ℝ) + w i.val ≤ ce i := by
    refine inv_card_gap ?_ hne (hM _)
    rw [← he₁ i]
    exact stabilizer_dart_le T.T (e i)
  have hM0 : (0 : ℝ) ≤ 1 / (2 * M : ℝ) := by positivity
  have hterm (i : I) : 0 ≤ ce i - w i.val := by
    by_cases hne : stabilizer G (e i) = stabilizer G i.val.out
    · change 0 ≤ (Nat.card (stabilizer G (e i)) : ℝ)⁻¹ - (Nat.card (stabilizer G i.val.out) : ℝ)⁻¹
      rw [hne, sub_self]
    · linarith [gap i hne]
  have hkap : T.kappa = (∑ q, c q) / 2 - ∑ i : I, w i.val := by rw [kappa, hw, hd]
  have hsub : ∑ i, (ce i - w i.val) = ∑ i, ce i - ∑ i : I, w i.val := Finset.sum_sub_distrib _ _
  have hnn : 0 ≤ ∑ i, (ce i - w i.val) := Finset.sum_nonneg fun i _ => hterm i
  by_contra! hlt
  have surj (q) : ∃ t, j t = q := by
    by_contra! hq
    have hq' : q ∉ Finset.univ.image j := by simpa using hq
    have h₁ : c q + ∑ t, c (j t) ≤ ∑ q, c q := by
      rw [← himg, ← Finset.sum_insert hq']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => c0 q
    have h₂ := cM q
    have h₃ : 1 / (2 * M : ℝ) = 1 / (M : ℝ) / 2 := by
      rw [one_div, one_div, mul_inv, mul_comm, div_eq_mul_inv]
    linarith
  have eqst (i : I) : stabilizer G (e i) = stabilizer G i.val.out := by
    by_contra hne
    have h₁ := gap i hne
    have h₂ := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i)
    linarith
  have down {d : T.T.Dart} (h : D d.snd < D d.fst) : ∃ (i : I) (k : G), k • e i = d := by
    obtain ⟨i | i, hi⟩ := surj (Quotient.mk'' d)
    · obtain ⟨k, hk⟩ := mk_fst hi.symm
      exact ⟨i, k, hk⟩
    · obtain ⟨k, hk⟩ := mk_fst hi.symm
      have h₁ : D d.fst = D (e i).snd := by rw [← hk]; exact D_smul k _
      have h₂ : D d.snd = D (e i).fst := by rw [← hk]; exact D_smul k _
      have := he₂ i
      omega
  have unique {y z z'} (hz : T.T.Adj y z) (hz' : T.T.Adj y z') (h : D z < D y) (h' : D z' < D y) :
      z = z' := by
    obtain ⟨i, k, hk⟩ := down (d := ⟨(y, z), hz⟩) h
    obtain ⟨i', k', hk'⟩ := down (d := ⟨(y, z'), hz'⟩) h'
    have hi : (Quotient.mk'' y : orbitRel.Quotient G T.X) = i.val := idx hk
    have hi' : (Quotient.mk'' y : orbitRel.Quotient G T.X) = i'.val := idx hk'
    obtain rfl : i = i' := Subtype.ext (hi.symm.trans hi')
    have h₁ : k • (e i).fst = y := congrArg (fun d : T.T.Dart => d.fst) hk
    have h₂ : k' • (e i).fst = y := congrArg (fun d : T.T.Dart => d.fst) hk'
    have hm : k⁻¹ * k' ∈ stabilizer G (e i) := by
      rw [eqst, ← he₁, mem_stabilizer_iff, mul_smul, h₂, ← h₁, inv_smul_smul]
    have h₃ : k' • e i = k • e i := by
      rw [← inv_smul_eq_iff, ← mul_smul]; exact hm
    rw [hk, hk'] at h₃
    exact (congrArg (fun d : T.T.Dart => d.snd) h₃).symm
  have ne {a b} (h : T.T.Adj a b) : D a ≠ D b := by
    intro heq
    obtain ⟨i | i, hi⟩ := surj (Quotient.mk'' ⟨(a, b), h⟩)
    · obtain ⟨k, hk⟩ := mk_fst hi
      have h₁ : D (e i).fst = D a := by rw [← hk]; exact D_smul k _
      have h₂ : D (e i).snd = D b := by rw [← hk]; exact D_smul k _
      have := he₂ i
      omega
    · obtain ⟨k, hk⟩ := mk_fst hi
      have h₁ : D (e i).snd = D a := by
        have : (e i).symm.fst = k • a := by rw [← hk]; rfl
        rw [show (e i).snd = k • a from this]; exact D_smul k _
      have h₂ : D (e i).fst = D b := by
        have : (e i).symm.snd = k • b := by rw [← hk]; rfl
        rw [show (e i).fst = k • b from this]; exact D_smul k _
      have := he₂ i
      omega
  have hD (n : ℕ) : ∀ y, T.T.dist y x = n → D y = n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hy
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := D_le y 1
        rw [one_smul, hy] at this
        omega
      have hyx : y ≠ x := fun he => by rw [he, dist_self] at hy; omega
      obtain ⟨z, hz, hdz⟩ := exists_parent T.tree.connected hyx
      rw [T.T.dist_comm (u := x), T.T.dist_comm (u := x)] at hdz
      have hDz := ih (n - 1) (by omega) z (by omega)
      have h₁ := D_adj hz
      have h₂ := D_adj hz.symm
      have h₃ := ne hz
      by_contra hne
      have hDy : D y + 1 = D z := by omega
      have hzx : z ≠ x := fun he => by rw [he, dist_self] at hdz; omega
      obtain ⟨u, hu, hdu⟩ := exists_parent T.tree.connected hzx
      rw [T.T.dist_comm (u := x), T.T.dist_comm (u := x)] at hdu
      have hDu := ih (n - 2) (by omega) u (by omega)
      have := congrArg (T.T.dist · x) (unique hz.symm hu (by omega) (by omega))
      omega
  obtain ⟨g, hg⟩ := hg
  apply hg
  have h₁ : D (g • x) = 0 := by
    have := D_le (g • x) g
    rw [dist_self] at this
    omega
  rw [hD _ _ rfl] at h₁
  exact T.tree.connected.dist_eq_zero_iff.mp h₁

end FiniteTree

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
