/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Centralizer
public import MathlibExt.GroupTheory.Kourovka13Problem12.Elementary
public import MathlibExt.Combinatorics.SimpleGraph.GraphAction
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Rify

/-!
# Quasiconvex subgroups and stabilizers of vertices of simplicial trees

Quasiconvex subgroups of hyperbolic groups are treated by M. Coornaert, T. Delzant and
A. Papadopoulos, *Géométrie et théorie des groupes*, Lecture Notes in Math. 1441 (1990), Chapter 10.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup MulAction CerednikDrinfeld.Mumford SimpleGraph

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)
  {δ : ℝ} (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
  {c : ℕ} (hc : 2 * δ ≤ c)

private lemma bounded_conjugates (H : Subgroup G) (a : H) [(zpowers a).FiniteIndex] (n : ℕ) :
    ∃ C : ℕ, ∀ x : H, wd P x.val (a.val ^ n * x.val) ≤ C := by
  classical
  let r : (H ⧸ zpowers a) → H := Quotient.out
  let f (q : H ⧸ zpowers a) := P.wordLength ((r q).val * (a.val ^ n * (r q).val⁻¹))
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨C, fun x => ?_⟩
  let q : H ⧸ zpowers a := QuotientGroup.mk x⁻¹
  have he : (QuotientGroup.mk (r q) : H ⧸ zpowers a) = QuotientGroup.mk x⁻¹ :=
    Quotient.out_eq q
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
  have hcomm : Commute ((r q).val⁻¹ * x.val⁻¹) (a.val ^ n) := by
    have e := congrArg Subtype.val hk
    simp only [coe_zpow, coe_mul, coe_inv] at e
    rw [← e]
    exact ((Commute.refl _).zpow_left k).pow_right n
  have e : x.val⁻¹ * (a.val ^ n * x.val) = (r q).val * (a.val ^ n * (r q).val⁻¹) := by
    calc _ = (r q).val * (((r q).val⁻¹ * x.val⁻¹) * a.val ^ n) * x.val := by group
      _ = _ := by rw [hcomm.eq]; group
  rw [wd, e]
  exact hC ⟨q, rfl⟩

include hδ hc in
/- Virtually cyclic subgroups are quasiconvex in a hyperbolic word metric. -/
theorem virtuallyCyclic_segment [Finite ι] (H : Subgroup G) [Group.IsVirtuallyCyclic H] :
    ∃ B : ℕ, SegmentBound P H B := by
  obtain ⟨K, hk, hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex H
  obtain ⟨a, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hk
  by_cases ha : IsOfFinOrder a
  · have : Finite H := Nat.finite_of_card_ne_zero (by
      rw [← card_mul_index (zpowers a), Nat.card_zpowers]
      exact mul_ne_zero ha.orderOf_pos.ne' (zpowers a).index_ne_zero)
    obtain ⟨B, hb⟩ := (Set.finite_range fun h : H => wd P 1 h.val).bddAbove
    refine ⟨B, fun x p hp => ⟨1, ?_⟩⟩
    rw [coe_one, wd_comm]
    exact (Nat.le_add_right _ _).trans (hp.le.trans (hb ⟨x, rfl⟩))
  obtain ⟨B, hB⟩ := power_segment_displacement P hδ hc a.val
  have hu : (Set.range fun n : ℕ => a.val ^ n).Infinite := by
    apply Set.infinite_range_of_injective
    intro i j hij
    exact injective_pow_iff_not_isOfFinOrder.mpr ha (Subtype.ext (by simpa using hij))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 * B + 6 * c + 2 < P.wordLength (a.val ^ n) := by
    by_contra! h
    apply hu
    exact (ball_finite P _).subset (Set.range_subset_iff.mpr h)
  obtain ⟨C, hC⟩ := bounded_conjugates P H a n
  let w := a.val ^ n
  refine ⟨P.wordLength w + (P.wordLength w + C + c), fun x p hp => ?_⟩
  obtain ⟨k, hk⟩ := near_orbit_of_displacement P hδ hc (x := p) (hB n) hn
  refine ⟨(a ^ n) ^ k, ?_⟩
  rw [coe_zpow, coe_pow, wd_comm]
  refine hk.trans (Nat.add_le_add_left ?_ _)
  have ht := wd_triangle P 1 w (w * p)
  have hs := wd_triangle P x.val (w * x.val) (w * p)
  rw [show wd P 1 w = P.wordLength w by simp [wd],
    show wd P w (w * p) = wd P 1 p by simp [wd]] at ht
  rw [wd_mul_left, wd_comm P x.val p] at hs
  have hx : wd P x.val (w * x.val) ≤ C := hC x
  have hf := four_point P hδ hc 1 p x.val (w * p)
  change wd P p (w * p) ≤ _
  omega

include hδ hc in
/- A geodesic bound extends to paths of bounded excess with an additive error. -/
theorem near_of_excess {H : Subgroup G} {B E : ℕ} (hb : SegmentBound P H B)
    (h : H) (p : G) (hp : wd P 1 p + wd P p h.val ≤ wd P 1 h.val + E) :
    ∃ y : H, wd P p y.val ≤ E + c + B := by
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 h.val
  let i := min (wd P 1 p) (wd P 1 h.val)
  have hi : i ≤ wd P 1 h.val := min_le_right _ _
  have hl : wd P 1 (σ i) = i := by
    simpa only [h0, Nat.sub_zero] using hσ 0 i (Nat.zero_le _) hi
  have hr : wd P (σ i) h.val = wd P 1 h.val - i := by
    simpa only [h1] using hσ i (wd P 1 h.val) hi le_rfl
  obtain ⟨y, hy⟩ := hb h (σ i) (by omega)
  refine ⟨y, (wd_triangle P p (σ i) y.val).trans (Nat.add_le_add ?_ hy)⟩
  have hf := four_point P hδ hc 1 p h.val (σ i)
  rw [wd_comm P h.val (σ i)] at hf
  unfold i at *
  omega

include hδ hc in
private lemma near_segment {H : Subgroup G} {B R : ℕ} (hb : SegmentBound P H B)
    (p x : G) (h : H) (hp : wd P 1 p + wd P p x = wd P 1 x) (hx : wd P x h.val ≤ R) :
    ∃ y : H, wd P p y.val ≤ 2 * R + c + B := by
  apply near_of_excess P hδ hc hb h p
  have ht := wd_triangle P 1 h.val x
  rw [wd_comm P h.val x] at ht
  have hu := wd_triangle P p x h.val
  omega

private lemma bounded_choices {I A : Type*} [Finite I] (f : A → ℕ) (r : I → A → Prop) :
    ∃ B : ℕ, ∀ i, (∃ a, r i a) → ∃ a, r i a ∧ f a ≤ B := by
  let J := {i : I // ∃ a, r i a}
  choose g hg using fun i : J => i.property
  obtain ⟨B, hb⟩ := (Set.finite_range fun i : J => f (g i)).bddAbove
  exact ⟨B, fun i hi => ⟨g ⟨i, hi⟩, hg ⟨i, hi⟩, hb ⟨⟨i, hi⟩, rfl⟩⟩⟩

section Tree

variable {X : Type*} [MulAction G X] {T : SimpleGraph X} [GraphAction G T]

private lemma separating_edge {Y : Type*} {U : SimpleGraph Y} (hU : U.IsTree)
    {x z : Y} (hne : x ≠ z) : ∃ y, U.Adj x y ∧ ¬ (U.deleteEdges {s(x, y)}).Reachable x z := by
  obtain ⟨p, hp⟩ := hU.connected.exists_isPath x z
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons a b d h q =>
    refine ⟨b, h, fun he => ?_⟩
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hU.isAcyclic h
    have ht : (U.deleteEdges {s(x, b)}).Reachable b z := by
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm => ?_⟩
      have hd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hd
      exact hd.1 (q.fst_mem_support_of_mem_edges hm)
    exact isBridge_iff.mp hbr (he.trans ht.symm)

private lemma step_window [Finite ι] (hT : T.IsTree) (x : X) :
    ∃ F : Set X, F.Finite ∧ ∀ (a b : G) (y : X), wd P a b ≤ 1 →
      ¬ (T.deleteEdges {s(x, y)}).Reachable (a • x) (b • x) →
        a⁻¹ • x ∈ F ∧ a⁻¹ • y ∈ F := by
  let D := {g : G | P.wordLength g ≤ 1}
  have : Finite D := (ball_finite P 1).to_subtype
  choose w _ using fun d : D => hT.connected.exists_isPath x (d.val • x)
  let F := ⋃ d : D, {v | v ∈ (w d).support}
  refine ⟨F, Set.finite_iUnion fun _ => List.finite_toSet _, ?_⟩
  intro a b y hab hn
  let d : D := ⟨a⁻¹ * b, hab⟩
  let q := (w d).map (smulHom a)
  have hq : s(x, y) ∈ q.edges := by
    apply q.mem_edges_of_not_reachable_deleteEdges
    simpa only [smulHom_apply, d, mul_smul, smul_inv_smul] using hn
  have hs (v : X) (hv : v ∈ q.support) : a⁻¹ • v ∈ F := by
    rw [show q = _ from rfl, Walk.support_map, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [smulHom_apply, inv_smul_smul]
    exact Set.mem_iUnion.mpr ⟨d, hu⟩
  exact ⟨hs _ (q.fst_mem_support_of_mem_edges hq), hs _ (q.snd_mem_support_of_mem_edges hq)⟩

omit [GraphAction G T] in
private lemma crossing {F : Set X} {x y : X} (hF : ∀ (a b : G) (z : X), wd P a b ≤ 1 →
    ¬ (T.deleteEdges {s(x, z)}).Reachable (a • x) (b • x) → a⁻¹ • x ∈ F ∧ a⁻¹ • z ∈ F)
    {g p : G} (hg : g • x = x) (hn : ¬ (T.deleteEdges {s(x, y)}).Reachable x (p • x)) :
    ∃ a : G, wd P g a + wd P a p = wd P g p ∧ a⁻¹ • x ∈ F ∧ a⁻¹ • y ∈ F := by
  classical
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P g p
  let U := T.deleteEdges {s(x, y)}
  have hex : ∃ i, ¬ U.Reachable x (σ i • x) := ⟨_, by rw [h1]; exact hn⟩
  have hi : Nat.find hex ≤ wd P g p := Nat.find_min' hex (by rw [h1]; exact hn)
  have ht := Nat.find_spec hex
  have nz : Nat.find hex ≠ 0 := by
    intro hz
    rw [hz, h0, hg] at ht
    exact ht .rfl
  obtain ⟨i, he⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [he] at hi ht
  have hr : U.Reachable x (σ i • x) := not_not.mp (Nat.find_min hex (by omega))
  refine ⟨σ i, ?_, hF (σ i) (σ (i + 1)) y ?_ (fun h => ht (hr.trans h))⟩
  · have hl := hσ 0 i (by omega) (by omega)
    have hu := hσ i (wd P g p) (by omega) le_rfl
    rw [h0] at hl
    rw [h1] at hu
    omega
  · rw [hσ _ _ (by omega) hi]; omega

private lemma subsegment {a b g p : G} (hp : wd P 1 p + wd P p g = wd P 1 g)
    (ha : wd P 1 a + wd P a p = wd P 1 p) (hb : wd P g b + wd P b p = wd P g p) :
    wd P 1 (a⁻¹ * p) + wd P (a⁻¹ * p) (a⁻¹ * b) = wd P 1 (a⁻¹ * b) := by
  have ht := wd_triangle P 1 a g
  have hu := wd_triangle P a b g
  have hv := wd_triangle P a p b
  rw [wd_comm P g b, wd_comm P b p, wd_comm P g p] at hb
  rw [wd_mul_left, show wd P 1 (a⁻¹ * p) = wd P a p by simp [wd],
    show wd P 1 (a⁻¹ * b) = wd P a b by simp [wd]]
  omega

include hδ hc in
/- In an action of a word-hyperbolic group on a tree with virtually cyclic edge
stabilizers, each vertex stabilizer is quasiconvex. No cocompactness is needed. -/
private theorem vertex_segment [Finite ι] (hT : T.IsTree)
    (he : ∀ s t, T.Adj s t → Group.IsVirtuallyCyclic (stabilizer G s ⊓ stabilizer G t : Subgroup G))
    (x : X) : ∃ B : ℕ, SegmentBound P (stabilizer G x) B := by
  obtain ⟨F, hfin, hF⟩ := step_window P (G := G) hT x
  have : Finite F := hfin.to_subtype
  let E (u : F × F) := (stabilizer G u.1.val ⊓ stabilizer G u.2.val : Subgroup G)
  obtain ⟨B, hB⟩ := bounded_choices id (fun u : F × F => SegmentBound P (E u))
  obtain ⟨R, hR⟩ := bounded_choices P.wordLength (fun z : (F × F) × (F × F) =>
    fun q : G => q • z.1.1.val = z.2.1.val ∧ q • z.1.2.val = z.2.2.val)
  obtain ⟨S, hS⟩ := bounded_choices P.wordLength (fun u : F => fun r : G => r • x = u.val)
  refine ⟨2 * R + c + B + S, fun g p hp => ?_⟩
  by_cases hpx : p • x = x
  · exact ⟨⟨p, mem_stabilizer_iff.mpr hpx⟩, by simp [wd]⟩
  obtain ⟨y, hxy, hn⟩ := separating_edge hT (Ne.symm hpx)
  obtain ⟨a, ha, hax, hay⟩ := crossing P hF (one_smul G x) hn
  obtain ⟨b, hb, hbx, hby⟩ := crossing P hF (mem_stabilizer_iff.mp g.property) hn
  let u : F × F := (⟨_, hax⟩, ⟨_, hay⟩)
  let v : F × F := (⟨_, hbx⟩, ⟨_, hby⟩)
  have : Group.IsVirtuallyCyclic (E u) := he _ _ (GraphAction.smul_adj a⁻¹ hxy)
  obtain ⟨D, hD, hle⟩ := hB u (virtuallyCyclic_segment P hδ hc (E u))
  change D ≤ B at hle
  obtain ⟨q, ⟨hq, hq'⟩, hqR⟩ := hR (u, v) ⟨b⁻¹ * a, by simp [u, v, mul_smul]⟩
  have hmem : a⁻¹ * b * q ∈ E u := by
    refine ⟨mem_stabilizer_iff.mpr ?_, mem_stabilizer_iff.mpr ?_⟩
    · rw [mul_smul, hq]; simp [u, v, mul_smul]
    · rw [mul_smul, hq']; simp [u, v, mul_smul]
  obtain ⟨k, hk⟩ := near_segment P hδ hc hD (a⁻¹ * p) (a⁻¹ * b) ⟨_, hmem⟩
    (subsegment P hp ha hb) (R := R) (by simpa only [wd, inv_mul_cancel_left] using hqR)
  obtain ⟨r, hr, hrS⟩ := hS u.1 ⟨a⁻¹, rfl⟩
  have hfix : a * k.val * r ∈ stabilizer G x := by
    have hku : k.val • u.1.val = u.1.val := mem_stabilizer_iff.mp k.property.1
    rw [mem_stabilizer_iff, mul_smul, hr, mul_smul, hku]
    exact smul_inv_smul _ _
  refine ⟨⟨_, hfix⟩, (wd_triangle P p (a * k.val) (a * k.val * r)).trans ?_⟩
  rw [show wd P (a * k.val) (a * k.val * r) = P.wordLength r by rw [wd, inv_mul_cancel_left],
    ← wd_mul_left P a⁻¹ p (a * k.val), inv_mul_cancel_left]
  omega

end Tree

section Intrinsic

variable {H : Subgroup G} {B : ℕ}

private lemma segment_induction (hb : SegmentBound P H B) (c : ℕ) (A : H → Prop)
    (small : ∀ x : H, P.wordLength x.val ≤ 2 * B + c + 1 → A x)
    (step : ∀ x y : H, P.wordLength x.val ≤ 2 * B + c + 1 →
      P.wordLength y.val + (c + 1) ≤ P.wordLength (x * y).val → A y → A (x * y))
    (x : H) : A x := by
  induction x using (measure fun x : H => P.wordLength x.val).wf.induction with
  | h x ih =>
    by_cases h : P.wordLength x.val ≤ 2 * B + c + 1
    · exact small x h
    obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 x.val
    rw [show wd P 1 x.val = P.wordLength x.val by simp [wd]] at hσ h1
    let i := B + c + 1
    have hi : i ≤ P.wordLength x.val := by unfold i; omega
    have hl : wd P 1 (σ i) = i := by
      simpa only [h0, Nat.sub_zero] using hσ 0 i (Nat.zero_le _) hi
    have hr : wd P (σ i) x.val = P.wordLength x.val - i := by
      simpa only [h1] using hσ i (P.wordLength x.val) hi le_rfl
    obtain ⟨u, hu⟩ := hb x (σ i) (by
      rw [show wd P 1 x.val = P.wordLength x.val by simp [wd]]; omega)
    have hu' := wd_triangle P 1 (σ i) u.val
    rw [show wd P 1 u.val = P.wordLength u.val by simp [wd]] at hu'
    have ht := wd_triangle P u.val (σ i) x.val
    rw [wd_comm P u.val (σ i)] at ht
    have he : P.wordLength (u⁻¹ * x).val + (c + 1) ≤ P.wordLength x.val := by
      change wd P u.val x.val + (c + 1) ≤ _
      unfold i at *
      omega
    have hy := ih (u⁻¹ * x) (show P.wordLength (u⁻¹ * x).val < P.wordLength x.val by omega)
    simpa only [mul_inv_cancel_left] using step u (u⁻¹ * x) (by unfold i at *; omega)
      (by rw [mul_inv_cancel_left]; exact he) hy

private lemma intrinsic_generators [Finite ι] (hb : SegmentBound P H B) (c : ℕ) :
    ∃ (n : ℕ) (Q : Group.Generators H (Fin n)),
      (∀ x y : H, wd Q x y ≤ 1 → wd P x.val y.val ≤ 2 * B + c + 1) ∧
      ∀ x y : H, (c + 1) * wd Q x y ≤ wd P x.val y.val + (c + 1) := by
  let S := {x : H | P.wordLength x.val ≤ 2 * B + c + 1}
  have : Finite S := ((ball_finite P _).preimage H.subtype_injective.injOn).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let f (i : Fin n) := (e.symm i).val
  have hmem (x : H) (hx : x ∈ S) : x ∈ Set.range f :=
    ⟨e ⟨x, hx⟩, by simp [f]⟩
  have hgen : closure (Set.range f) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact segment_induction P hb c (fun z => z ∈ closure (Set.range f))
      (fun z hz => subset_closure (hmem z hz))
      (fun z _ hz _ hw => mul_mem (subset_closure (hmem z hz)) hw) x
  let Q : Group.Generators H (Fin n) := ⟨f, hgen⟩
  have short (x : H) (hx : x ∈ S) : Q.wordLength x ≤ 1 := by
    obtain ⟨i, rfl⟩ := hmem x hx
    exact (Q.wordLength_le_iff _).mpr ⟨[(i, true)], le_rfl, by simp [Q]⟩
  refine ⟨n, Q, ?_, ?_⟩
  · intro x y h
    obtain ⟨l, hl, he⟩ := (Q.wordLength_le_iff _).mp h
    change P.wordLength (x⁻¹ * y).val ≤ _
    rw [← he]
    match l with
    | [] => simp
    | [(i, b)] =>
      have hi : P.wordLength (Q.val i).val ≤ 2 * B + c + 1 := (e.symm i).property
      cases b <;> simpa using hi
    | _ :: _ :: _ => simp at hl
  intro x y
  refine segment_induction P hb c
    (fun z => (c + 1) * Q.wordLength z ≤ P.wordLength z.val + (c + 1)) ?_ ?_ (x⁻¹ * y)
  · intro z hz
    have hs := Nat.mul_le_mul_left (c + 1) (short z hz)
    omega
  intro z w hz he hw
  have h := Nat.mul_le_mul_left (c + 1) ((Q.wordLength_mul_le z w).trans
    (Nat.add_le_add_right (short z hz) _))
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

variable {κ : Type*} (Q : Group.Generators H κ) {R : ℕ}
    (hs : ∀ x y : H, wd Q x y ≤ 1 → wd P x.val y.val ≤ R)
    (hl : ∀ x y : H, (c + 1) * wd Q x y ≤ wd P x.val y.val + (c + 1))

include hδ hc in
private lemma projection_step (x y z p : G) (hz : wd P z p ≤ R)
    (hp : wd P x y + (2 * R + c) < wd P x p + wd P y p) :
    wd P x z + wd P y p ≤ wd P y z + wd P x p + c := by
  have ht := wd_triangle P x z p
  have hf := four_point P hδ hc x y z p
  omega

private lemma penultimate {A : Type*} [Group A] (W : Group.Generators A κ)
    (x p : A) (hne : x ≠ p) : ∃ z : A, wd W x z + 1 = wd W x p ∧ wd W z p = 1 := by
  have hpos : 0 < wd W x p := Nat.pos_of_ne_zero fun h =>
    hne (inv_mul_eq_one.mp (W.wordLength_eq_zero_iff.mp h))
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic W x p
  let i := wd W x p - 1
  have hi : i ≤ wd W x p := Nat.sub_le _ _
  have ha := hσ 0 i (Nat.zero_le _) hi
  have hb := hσ i (wd W x p) hi le_rfl
  rw [h0] at ha
  rw [h1] at hb
  refine ⟨σ i, ?_⟩
  unfold i at *
  omega

include hδ hc hs in
private lemma low_point (x y p : H) : ∃ u : H,
    wd Q x u + wd Q u p = wd Q x p ∧
    wd P x.val u.val + wd P y.val u.val ≤ wd P x.val y.val + (2 * R + c) ∧
    wd P x.val u.val + wd P y.val p.val ≤
      wd P y.val u.val + wd P x.val p.val + c * wd Q u p ∧
    wd P y.val u.val + wd P x.val p.val ≤
      wd P x.val u.val + wd P y.val p.val + c * wd Q u p ∧
    wd P u.val p.val ≤ R * wd Q u p := by
  induction p using (measure (wd Q x)).wf.induction with
  | h p ih =>
    by_cases h : wd P x.val p.val + wd P y.val p.val ≤ wd P x.val y.val + (2 * R + c)
    · refine ⟨p, ?_, h, ?_, ?_, ?_⟩ <;> simp [wd, Nat.add_comm]
    have hne : x ≠ p := by
      rintro rfl
      apply h
      rw [wd_comm P y.val x.val, show wd P x.val x.val = 0 by simp [wd]]
      omega
    obtain ⟨z, hz, hp⟩ := penultimate Q x p hne
    obtain ⟨u, hu, hu', h₁, h₂, h₃⟩ := ih z (show wd Q x z < wd Q x p by omega)
    have hd := hs z p hp.le
    have he : wd Q u p = wd Q u z + 1 := by
      have := wd_triangle Q x u p
      have := wd_triangle Q u z p
      omega
    have ha := projection_step P hδ hc x.val y.val z.val p.val hd (by omega)
    have hb := projection_step P hδ hc y.val x.val z.val p.val hd (by
      rw [wd_comm P y.val x.val]; omega)
    refine ⟨u, by omega, hu', ?_, ?_, ?_⟩
    · rw [he, Nat.mul_succ]; omega
    · rw [he, Nat.mul_succ]; omega
    · rw [he, Nat.mul_succ]
      exact (wd_triangle P _ z.val _).trans (Nat.add_le_add h₃ hd)

include hδ hc hs hl in
private lemma intrinsic_excess (x y p : H) (hp : wd Q x p + wd Q p y = wd Q x y) :
    wd P x.val p.val + wd P y.val p.val ≤
      wd P x.val y.val + (2 * R + c + 2 * (R * (2 * R + 3 * c + 1))) := by
  obtain ⟨u, hu, hu', ha, hb, ht⟩ := low_point P hδ hc Q hs x y p
  obtain ⟨v, hv, hv', hd, he, -⟩ := low_point P hδ hc Q hs y x p
  rw [wd_comm P y.val x.val] at hv'
  have hlen : wd Q u v = wd Q u p + wd Q v p := by
    have h₁ := wd_triangle Q x u y
    have h₂ := wd_triangle Q u v y
    have h₃ := wd_triangle Q u p v
    rw [wd_comm Q p v] at h₃
    rw [wd_comm Q v y] at h₂
    rw [wd_comm Q p y] at hp
    omega
  have hf := four_point P hδ hc x.val u.val y.val v.val
  rw [wd_comm P u.val y.val] at hf
  have hlow := hl u v
  rw [hlen, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at hlow
  have hbound : wd Q u p ≤ 2 * R + 3 * c + 1 := by omega
  have hnear := ht.trans (Nat.mul_le_mul_left R hbound)
  have hx := wd_triangle P x.val u.val p.val
  have hy := wd_triangle P y.val u.val p.val
  omega

include hs in
private lemma radial_hit (x y : H) (t : ℕ) (ht : t ≤ wd P x.val y.val) :
    ∃ p : H, wd Q x p + wd Q p y = wd Q x y ∧
      t ≤ wd P x.val p.val ∧ wd P x.val p.val ≤ t + R := by
  classical
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic Q x y
  have hex : ∃ i, t ≤ wd P x.val (σ i).val := ⟨_, by rw [h1]; exact ht⟩
  let i := Nat.find hex
  have hi : i ≤ wd Q x y := Nat.find_min' hex (by rw [h1]; exact ht)
  refine ⟨σ i, ?_, Nat.find_spec hex, ?_⟩
  · have ha := hσ 0 i (Nat.zero_le _) hi
    have hb := hσ i (wd Q x y) hi le_rfl
    rw [h0] at ha
    rw [h1] at hb
    omega
  · by_cases h : i = 0
    · simp [h, h0, wd]
    have hm : ¬ t ≤ wd P x.val (σ (i - 1)).val :=
      Nat.find_min hex (show i - 1 < i by omega)
    have hu := hs (σ (i - 1)) (σ i) (by rw [hσ _ _ (Nat.sub_le _ _) hi]; omega)
    exact (wd_triangle P _ (σ (i - 1)).val _).trans (Nat.add_le_add (by omega) hu)

include hδ hc in
private lemma opposite_excess {D : ℕ} (x y z w p : G)
    (h : wd P x w + wd P y z ≤ wd P x y + wd P z w)
    (hp : wd P x p + wd P y p ≤ wd P x y + D)
    (ha : (wd P x y + wd P x z - wd P y z) / 2 ≤ wd P x p)
    (hb : wd P x p ≤ (wd P x y + wd P x z - wd P y z) / 2 + R) :
    wd P z p + wd P w p ≤ wd P z w + (2 * D + 2 * R + 3 * c + 1) := by
  have ht := wd_triangle P y x z
  rw [wd_comm P y x] at ht
  have hf := four_point P hδ hc x y z w
  have hz := four_point P hδ hc x z y p
  have hw := four_point P hδ hc x w y p
  rw [wd_comm P z y] at hz
  rw [wd_comm P w y] at hw
  omega

include hδ hc hs in
private lemma close_to_intrinsic {D E : ℕ}
    (hD : ∀ x y p : H, wd Q x p + wd Q p y = wd Q x y →
      wd P x.val p.val + wd P y.val p.val ≤ wd P x.val y.val + D)
    (z w p : H) (hp : wd P z.val p.val + wd P w.val p.val ≤ wd P z.val w.val + E) :
    ∃ q : H, wd Q z q + wd Q q w = wd Q z w ∧ wd P p.val q.val ≤ E + D + R + c := by
  obtain ⟨q, hq, ha, hb⟩ := radial_hit P Q hs z w _
    (min_le_right (wd P z.val p.val) (wd P z.val w.val))
  refine ⟨q, hq, ?_⟩
  have hf := four_point P hδ hc z.val p.val w.val q.val
  rw [wd_comm P p.val w.val] at hf
  have hd := hD z w q hq
  omega

include hδ hc hs hl in
private lemma intersect_bound {D : ℕ}
    (hD : ∀ x y p : H, wd Q x p + wd Q p y = wd Q x y →
      wd P x.val p.val + wd P y.val p.val ≤ wd P x.val y.val + D)
    (x y z w : H) (h : wd P x.val w.val + wd P y.val z.val ≤
      wd P x.val y.val + wd P z.val w.val) :
    wd Q x z + wd Q y w ≤ wd Q x y + wd Q z w + 2 * (3 * D + 3 * R + 5 * c + 2) := by
  have ht := wd_triangle P x.val y.val z.val
  obtain ⟨p, hp, ha, hb⟩ := radial_hit P Q hs x y
    ((wd P x.val y.val + wd P x.val z.val - wd P y.val z.val) / 2) (by omega)
  have he := opposite_excess P hδ hc x.val y.val z.val w.val p.val h (hD x y p hp) ha hb
  obtain ⟨q, hq, hd⟩ := close_to_intrinsic P hδ hc Q hs hD z w p he
  have hlow := hl p q
  rw [Nat.add_mul, Nat.one_mul] at hlow
  have h₁ := wd_triangle Q x p z
  have h₂ := wd_triangle Q p q z
  have h₃ := wd_triangle Q y p w
  have h₄ := wd_triangle Q p q w
  rw [wd_comm Q q z] at h₂
  rw [wd_comm Q y p] at h₃
  omega

include hδ hc hs hl in
private lemma hyperbolic_intrinsic :
    ∃ K : ℝ, @Metric.IsDeltaHyperbolic H Q.normedGroup.toPseudoMetricSpace K := by
  let D := 2 * R + c + 2 * (R * (2 * R + 3 * c + 1))
  let M := 3 * D + 3 * R + 5 * c + 2
  have hi := intersect_bound P hδ hc Q hs hl (intrinsic_excess P hδ hc Q hs hl)
  let _ := Q.normedGroup
  have hd (x y : H) : dist x y = (wd Q x y : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    rfl
  refine ⟨M, Nat.cast_nonneg M, fun w x y z => ?_⟩
  simp only [Metric.gromovProduct_eq, hd]
  rcases le_total (wd P w.val z.val + wd P x.val y.val)
      (wd P w.val x.val + wd P y.val z.val) with h | h
  · have hn : wd Q w y + wd Q x z ≤ wd Q w x + wd Q y z + 2 * M := hi w x y z h
    have hu := min_le_right
      ((↑(wd Q w x) + ↑(wd Q w y) - ↑(wd Q x y) : ℝ) / 2)
      ((↑(wd Q w y) + ↑(wd Q w z) - ↑(wd Q y z) : ℝ) / 2)
    rify at hn
    linarith
  · rw [wd_comm P y.val z.val, wd_comm P x.val y.val] at h
    have hn : wd Q w y + wd Q z x ≤ wd Q w z + wd Q y x + 2 * M := hi w z y x h
    rw [wd_comm Q z x, wd_comm Q y x] at hn
    have hu := min_le_left
      ((↑(wd Q w x) + ↑(wd Q w y) - ↑(wd Q x y) : ℝ) / 2)
      ((↑(wd Q w y) + ↑(wd Q w z) - ↑(wd Q y z) : ℝ) / 2)
    rify at hn
    linarith

include hδ in
/- A quasiconvex subgroup of a hyperbolic group is word-hyperbolic. -/
theorem hyperbolic_of_segment_bound [Finite ι] (hb : SegmentBound P H B) :
    Group.IsHyperbolic H := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  obtain ⟨n, Q, hs, hl⟩ := intrinsic_generators P hb c
  exact ⟨Fin n, inferInstance, Q, hyperbolic_intrinsic P hδ hc Q hs hl⟩

end Intrinsic

/- A hyperbolic group acting on a tree with virtually cyclic edges has hyperbolic vertex groups. -/
theorem hyperbolic_vertex_stabilizer (hG : Group.IsHyperbolic G) {X : Type*} [MulAction G X]
    {T : SimpleGraph X} [GraphAction G T] (hT : T.IsTree)
    (he : ∀ s t, T.Adj s t → Group.IsVirtuallyCyclic (stabilizer G s ⊓ stabilizer G t : Subgroup G))
    (x : X) : Group.IsHyperbolic (stabilizer G x) := by
  obtain ⟨ι, hι, W, δ, hδ⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  obtain ⟨B, hb⟩ := vertex_segment W hδ hc hT he x
  exact hyperbolic_of_segment_bound W hδ hb

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
