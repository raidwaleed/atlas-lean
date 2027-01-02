/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HypergraphPlanarSupportDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Planar supports of hypergraphs

The certificate lists oriented faces on the labels occurring in the input, with three
extra vertices for the outside. Opposite arcs must match. In the generic drawing, a
signed ray count bounds how many arcs contain a given point in their relative interiors.
The drawing gives a planar support once the row connectivity checks pass.

A contraction identifies a vertex with a neighbor and deletes the two faces on their
common edge. Reversing the contractions realizes all face orientations by small motions
in open wedges. Conversely, start from a planar support, triangulate, and find a fan
of at most five neighbors that can be contracted. The verifier needs no coordinates.
The remaining certificate data give ranks within each hyperedge. A binary vertex count
can be large, so all loops run over lists, never over the entire vertex set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport

open Cslib.Algorithms.Lean.Geometry (cross)
open FlipDistancePointSetTriangulation.Internal.Geometry

noncomputable section

private abbrev Pt := ℝ × ℝ
private abbrev Face := ℕ × ℕ × ℕ
private abbrev Arc := ℕ × ℕ

private abbrev area (a b c : Pt) := cross (b - a) (c - a)

private lemma cycle_area (a b c : Pt) : area b c a = area a b c :=
  orient_cyclic ![a, b, c] 0 1 2

private lemma swap_area (a b c : Pt) : area b a c = -area a b c :=
  orient_swap_ab ![a, b, c] 0 1 2

private lemma reverse_area (x a b : Pt) : area x b a = -area x a b :=
  orient_swap_bc ![x, a, b] 0 1 2

/-! ## Counting crossings

Count intersections with both horizontal rays from `z`, with signs. A hit at `z` itself
counts zero. A positive triangle contributes at most two, and at least one for each
nonhorizontal side containing `z` in its relative interior. Summing cancels all internal edges.
-/

private def side (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

private def ray (z a b : Pt) : ℤ :=
  if a.2 ≤ z.2 ↔ b.2 ≤ z.2 then 0 else side (area a b z)

private def wind (z a b c : Pt) : ℤ := ray z a b + ray z b c + ray z c a

private def hit (z a b : Pt) : ℤ :=
  if area a b z = 0 ∧ (a.2 < z.2 ∧ z.2 < b.2 ∨ b.2 < z.2 ∧ z.2 < a.2) then 1 else 0

private lemma ray_swap (z a b : Pt) : ray z b a = -ray z a b := by
  simp only [ray, swap_area a b, iff_comm (a := b.2 ≤ z.2), side, Left.neg_pos_iff,
    Left.neg_neg_iff]
  split_ifs <;> norm_num
  linarith

private lemma wind_cycle (z a b c : Pt) : wind z b c a = wind z a b c := by
  unfold wind; omega

private lemma wind_le (z a b c : Pt) : wind z a b c ≤ 2 := by
  unfold wind ray side
  by_cases ha : a.2 ≤ z.2 <;> by_cases hb : b.2 ≤ z.2 <;> by_cases hc : c.2 ≤ z.2 <;>
    simp [ha, hb, hc] <;> split_ifs <;> norm_num

private lemma side_pair {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : 0 ≤ x * u + y * v) : 0 ≤ side x + side y := by
  have hx (h₁ : x < 0) : 0 < y := by
    by_contra! h₂
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h₁ hu)
      (mul_nonpos_of_nonpos_of_nonneg h₂ hv.le)).not_ge h
  have hy (h₁ : y < 0) : 0 < x := by
    by_contra! h₂
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg h₂ hu.le)
      (mul_neg_of_neg_of_pos h₁ hv)).not_ge h
  unfold side
  split_ifs <;> first | norm_num; done | grind

private lemma wind_single {z a b c : Pt} (h : 0 < area a b c)
    (hs : (a.2 ≤ z.2 ∧ z.2 < b.2 ∧ z.2 < c.2) ∨ (z.2 < a.2 ∧ b.2 ≤ z.2 ∧ c.2 ≤ z.2)) :
    0 ≤ wind z a b c := by
  have key : area a b z * (a.2 - c.2) + area c a z * (a.2 - b.2) =
      area a b c * (a.2 - z.2) := by
    simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rcases hs with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · simp only [wind, ray, ha, hb.not_ge, hc.not_ge, iff_false, iff_true, not_true,
      ite_false, ite_true, add_zero]
    apply side_pair (sub_pos.mpr (ha.trans_lt hc)) (sub_pos.mpr (ha.trans_lt hb))
    linarith only [key, mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr ha)]
  · simp only [wind, ray, ha.not_ge, hb, hc, iff_false, iff_true, not_true,
      ite_false, ite_true, add_zero]
    apply side_pair (sub_pos.mpr (hc.trans_lt ha)) (sub_pos.mpr (hb.trans_lt ha))
    rw [key]
    exact (mul_pos h (sub_pos.mpr ha)).le

private lemma wind_nonneg {z a b c : Pt} (h : 0 < area a b c) : 0 ≤ wind z a b c := by
  have B := wind_single (z := z) (show 0 < area b c a by rwa [cycle_area])
  have C := wind_single (z := z) (show 0 < area c a b by rwa [cycle_area, cycle_area])
  rw [wind_cycle z a b c] at B
  rw [wind_cycle z b c a, wind_cycle z a b c] at C
  have A := wind_single (z := z) h
  by_cases ha : a.2 ≤ z.2 <;> by_cases hb : b.2 ≤ z.2 <;> by_cases hc : c.2 ≤ z.2 <;>
    simp [ha, hb, hc, ← not_le] at A B C <;> first | assumption | simp [wind, ray, ha, hb, hc]

private lemma hit_pos {z a b c : Pt} (h : 0 < area a b c) (he : area a b z = 0)
    (hy : (a.2 < z.2 ∧ z.2 < b.2 ∨ b.2 < z.2 ∧ z.2 < a.2)) :
    0 < area c a z := by
  have hk : area a b z * (a.2 - c.2) + area c a z * (a.2 - b.2) =
      area a b c * (a.2 - z.2) := by
    simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [he, zero_mul, zero_add] at hk
  by_contra! hn
  rcases hy with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact (mul_neg_of_pos_of_neg h (sub_neg.mpr ha)).not_ge
      (hk ▸ mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (ha.trans hb).le) :
        0 ≤ area a b c * (a.2 - z.2))
  · exact (mul_pos h (sub_pos.mpr ha)).not_ge
      (hk ▸ mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr (hb.trans ha).le) :
        area a b c * (a.2 - z.2) ≤ 0)

private lemma hit_one {z a b c : Pt} (h : 0 < area a b c) (hz : hit z a b ≠ 0) :
    hit z a b + hit z b c + hit z c a ≤ wind z a b c := by
  simp only [hit, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨he, hy⟩ := hz
  have hc := hit_pos h he hy
  have hb : 0 < area b c z := by
    have hk : area a b z * (b.2 - c.2) + area b c z * (b.2 - a.2) =
        area a b c * (b.2 - z.2) := by
      simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [he, zero_mul, zero_add] at hk
    by_contra! hn
    rcases hy with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · linarith only [hk, mul_pos h (sub_pos.mpr hb),
        mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr (ha.trans hb).le)]
    · linarith only [hk, mul_neg_of_pos_of_neg h (sub_neg.mpr hb),
        mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hb.trans ha).le)]
  simp only [wind, ray, side, hit, he, hy, hb.ne', hc.ne', hb, hc]
  rcases hy with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> by_cases hd : c.2 ≤ z.2
  · simp [ha.le, hb.not_ge, hd]
  · simp [ha.le, hb.not_ge, hd]
  · simp [hb.le, ha.not_ge, hd]
  · simp [hb.le, ha.not_ge, hd]

private lemma hits_le {z a b c : Pt} (h : 0 < area a b c) :
    hit z a b + hit z b c + hit z c a ≤ wind z a b c := by
  by_cases e : hit z a b = 0
  · by_cases f : hit z b c = 0
    · by_cases g : hit z c a = 0
      · simpa [e, f, g] using (wind_nonneg (z := z) h : 0 ≤ wind z a b c)
      · have H := hit_one (show 0 < area c a b by rwa [cycle_area, cycle_area]) g
        rw [wind_cycle z b c a, wind_cycle z a b c] at H
        omega
    · have H := hit_one (show 0 < area b c a by rwa [cycle_area]) f
      rw [wind_cycle z a b c] at H
      omega
  · exact hit_one h e

private def arcs (F : List Face) : List Arc :=
  F.flatMap fun (a, b, c) => [(a, b), (b, c), (c, a)]

private def around (w : ℕ → ℕ → ℤ) (t : Face) : ℤ :=
  w t.1 t.2.1 + w t.2.1 t.2.2 + w t.2.2 t.1

private def Balanced (F : List Face) : Prop :=
  ∀ w : ℕ → ℕ → ℤ, (∀ a b, w b a = -w a b) →
    (F.map (around w)).sum = around w (0, 1, 2)

private def Positive (p : ℕ → Pt) (F : List Face) : Prop :=
  ∀ t ∈ F, 0 < area (p t.1) (p t.2.1) (p t.2.2)

private lemma sum_arcs (F : List Face) (w : ℕ → ℕ → ℤ) :
    ((arcs F).map fun e => w e.1 e.2).sum = (F.map (around w)).sum := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    obtain ⟨a, b, c⟩ := t
    simpa [arcs, around, add_assoc] using congrArg (fun s => w a b + (w b c + (w c a + s))) ih

private lemma hits_bound {p : ℕ → Pt} {F : List Face} (hb : Balanced F) (hp : Positive p F)
    (z : Pt) : ((arcs F).map fun e => hit z (p e.1) (p e.2)).sum ≤ 2 := by
  let u := fun a b => hit z (p a) (p b)
  let w := fun a b => ray z (p a) (p b)
  rw [sum_arcs F u]
  calc
    _ ≤ (F.map (around w)).sum := List.sum_le_sum fun t ht => hits_le (hp t ht)
    _ = around w (0, 1, 2) := hb w fun a b => ray_swap z (p a) (p b)
    _ ≤ 2 := wind_le z (p 0) (p 1) (p 2)

private lemma not_four {p : ℕ → Pt} {F : List Face} (hb : Balanced F) (hp : Positive p F)
    (z : Pt) (S : Finset Arc) (hs : S.card = 4)
    (hm : ∀ e ∈ S, e ∈ arcs F) (hh : ∀ e ∈ S, hit z (p e.1) (p e.2) = 1) : False := by
  have b := hits_bound hb hp z
  rw [Finset.sum_list_map_count] at b
  have hsub : S ⊆ (arcs F).toFinset := fun e he => List.mem_toFinset.mpr (hm e he)
  refine (show (2 : ℤ) < ∑ _e ∈ S, (1 : ℤ) by simp [hs]).not_ge (le_trans ?_ b)
  refine le_trans (b := ∑ e ∈ S, (arcs F).count e • hit z (p e.1) (p e.2)) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine Finset.sum_le_sum fun e he => ?_
    rw [hh e he, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.succ_le_of_lt (List.count_pos_iff.mpr (hm e he))
  · intro e _ _
    simp only [hit, nsmul_eq_mul]
    split <;> simp

private structure Generic (p : ℕ → Pt) : Prop where
  heights : Function.Injective fun a => (p a).2
  general : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → area (p a) (p b) (p c) ≠ 0

private lemma area_zero {a b z : Pt} (h : z ∈ SimpleGraph.Segment a b) : area a b z = 0 := by
  rw [segment_eq_segment] at h
  have hd := Cslib.Algorithms.Lean.Geometry.direction_eq_zero_of_mem h
  change area a z b = 0 at hd
  rw [reverse_area, hd, neg_zero]

private lemma hits_of_mem {a b z : Pt} (hy : a.2 ≠ b.2) (h : z ∈ SimpleGraph.Segment a b)
    (hz : z ∉ ({a, b} : Set Pt)) : hit z a b = 1 ∧ hit z b a = 1 := by
  have he := area_zero h
  obtain ⟨t, h₀, h₁, hx, ht⟩ := h
  have hp : 0 < t := h₀.lt_of_ne fun e => by
    subst t
    exact hz (Or.inl (Prod.ext (by simpa using hx) (by simpa using ht)))
  have hq : t < 1 := h₁.lt_of_ne fun e => by
    subst t
    exact hz (Or.inr (Prod.ext (by simpa using hx) (by simpa using ht)))
  have hu : a.2 < z.2 ∧ z.2 < b.2 ∨ b.2 < z.2 ∧ z.2 < a.2 := by
    rcases hy.lt_or_gt with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  simp [hit, he, swap_area a b, hu, hu.symm]

private def joins (F : List Face) (a b : ℕ) : Prop :=
  (a, b) ∈ arcs F ∧ (b, a) ∈ arcs F

private lemma endpoint {p : ℕ → Pt} {F : List Face} (hb : Balanced F) (hp : Positive p F)
    (hg : Generic p) {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (e : joins F a b) (f : joins F c d) (hne : ({a, b} : Set ℕ) ≠ {c, d})
    {z : Pt} (ha : z ∈ SimpleGraph.Segment (p a) (p b))
    (hc : z ∈ SimpleGraph.Segment (p c) (p d)) : z ∈ ({p a, p b} : Set Pt) := by
  by_contra hn
  have hn' : z ∉ ({p c, p d} : Set Pt) := by
    have bad (i : ℕ) (hi : z = p i) : False := by
      have hi₁ : a ≠ i := fun h => hn (Or.inl (h.symm ▸ hi))
      have hi₂ : b ≠ i := fun h => hn (Or.inr (h.symm ▸ hi))
      exact hg.general a b i hab hi₂ hi₁ (hi ▸ area_zero ha)
    rintro (h | h)
    · exact bad c h
    · exact bad d h
  obtain ⟨u, v⟩ := hits_of_mem (mt (@hg.heights a b) hab) ha hn
  obtain ⟨r, s⟩ := hits_of_mem (mt (@hg.heights c d) hcd) hc hn'
  rw [Ne, Set.pair_eq_pair_iff] at hne
  have hs : ({(a, b), (b, a), (c, d), (d, c)} : Finset Arc).card = 4 := by
    have e₁ : (a, b) ∉ ({(b, a), (c, d), (d, c)} : Finset Arc) := by simp; grind
    have e₂ : (b, a) ∉ ({(c, d), (d, c)} : Finset Arc) := by simp; grind
    simp [Finset.card_insert_of_notMem, e₁, e₂, hcd]
  refine not_four hb hp z _ hs ?_ ?_
  · simp [e.1, e.2, f.1, f.2]
  · simp [u, v, r, s]

private def support (n : ℕ) (F : List Face) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ joins F (a.val + 3) (b.val + 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma planar {p : ℕ → Pt} {F : List Face} (hb : Balanced F) (hp : Positive p F)
    (hg : Generic p) (n : ℕ) : (support n F).IsPlanar := by
  let u (a : Fin n) := a.val + 3
  have hu : Function.Injective u := fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have hi : Function.Injective (p ∘ u) := fun _ _ h => hu (hg.heights (congrArg Prod.snd h))
  refine Or.inr ⟨p ∘ u, hi, fun _ _ e => mt (@hi _ _) e.1, ?_⟩
  intro a b c d e f hne z hz
  have h : ({u a, u b} : Set ℕ) ≠ {u c, u d} := by
    simp only [Ne, Set.pair_eq_pair_iff, hu.eq_iff] at hne ⊢
    exact hne
  have h₁ := mt (@hu a b) e.1
  have h₂ := mt (@hu c d) f.1
  exact ⟨endpoint hb hp hg h₁ h₂ e.2 f.2 h hz.1 hz.2,
    endpoint hb hp hg h₂ h₁ f.2 e.2 h.symm hz.2 hz.1⟩

/-! ## Generic perturbations and expanding a fan -/

open Filter Topology

private lemma continuous_area {X : Type} [TopologicalSpace X] {a b c : X → Pt}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => area (a x) (b x) (c x) := by
  unfold area cross
  fun_prop

private lemma dense_area (i j k : ℕ) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Dense {p : ℕ → Pt | area (p i) (p j) (p k) ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨p, hp⟩
  let d (a : ℕ) : Pt := if a = i then (1, 0) else if a = j then (0, 1) else (0, 0)
  let q (t : ℝ) := p + t • d
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ U ∧ q (-t) ∈ U := by
    have h₁ : Continuous q := by unfold q; fun_prop
    have h₂ : Continuous (fun t => q (-t)) := h₁.comp continuous_neg
    have h₃ : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ U :=
      h₁.continuousAt (ho.mem_nhds (by simpa [q] using hp))
    exact h₃.and (h₂.continuousAt (ho.mem_nhds (by simpa [q] using hp)))
  obtain ⟨t, ht, h₁, h₂⟩ := ev.exists_gt
  by_contra h
  have hz (f : ℕ → Pt) (hf : f ∈ U) : area (f i) (f j) (f k) = 0 :=
    Classical.byContradiction fun hn => h ⟨f, hf, hn⟩
  have eq : area (q t i) (q t j) (q t k) + area (q (-t) i) (q (-t) j) (q (-t) k) =
      2 * area (p i) (p j) (p k) + 2 * t ^ 2 := by
    simp [q, d, hij.symm, hjk.symm, hik.symm, area, cross]; ring
  rw [hz _ h₁, hz _ h₂, hz _ hp] at eq
  nlinarith

private lemma dense_height (i j : ℕ) (hij : i ≠ j) :
    Dense {p : ℕ → Pt | (p i).2 ≠ (p j).2} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨p, hp⟩
  by_cases h : (p i).2 = (p j).2
  · let d (a : ℕ) : Pt := if a = i then (0, 1) else 0
    have hc : Continuous (fun t : ℝ => p + t • d) := by fun_prop
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • d ∈ U :=
      hc.continuousAt (ho.mem_nhds (by simpa using hp))
    obtain ⟨t, ht, hu⟩ := ev.exists_gt
    refine ⟨_, hu, ?_⟩
    change ((p + t • d) i).2 ≠ ((p + t • d) j).2
    simp [d, hij.symm, h, ht.ne']
  · exact ⟨p, hp, h⟩

private lemma generic_dense : Dense {p : ℕ → Pt | Generic p} := by
  let A := {e : Arc // e.1 ≠ e.2}
  let B := {t : Face // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
  let U : A ⊕ B → Set (ℕ → Pt)
    | .inl e => {p | (p e.val.1).2 ≠ (p e.val.2).2}
    | .inr t => {p | area (p t.val.1) (p t.val.2.1) (p t.val.2.2) ≠ 0}
  have ho : ∀ i, IsOpen (U i) := by
    rintro (e | t)
    · exact isOpen_ne_fun (continuous_apply _ |>.snd) (continuous_apply _ |>.snd)
    · exact isOpen_ne_fun (continuous_area (continuous_apply _) (continuous_apply _)
        (continuous_apply _)) continuous_const
  have hd : ∀ i, Dense (U i) := by
    rintro (e | t)
    · exact dense_height _ _ e.property
    · exact dense_area _ _ _ t.property.1 t.property.2.1 t.property.2.2
  refine (dense_iInter_of_isOpen ho hd).mono fun p hp => ?_
  rw [Set.mem_iInter] at hp
  exact ⟨fun i j h => Classical.byContradiction fun he => hp (.inl ⟨(i, j), he⟩) h,
    fun i j k a b c => hp (.inr ⟨(i, j, k), a, b, c⟩)⟩

private lemma generic_positive {F : List Face} {p : ℕ → Pt} (h : Positive p F) :
    ∃ q, Generic q ∧ Positive q F := by
  have ev : ∀ᶠ q in 𝓝 p, Positive q F := by
    apply (F.finite_toSet.eventually_all).mpr
    intro t ht
    exact (isOpen_lt continuous_const (continuous_area (continuous_apply t.1)
      (continuous_apply t.2.1) (continuous_apply t.2.2))).eventually_mem (h t ht)
  exact generic_dense.inter_nhds_nonempty ev

private abbrev Move := ℕ × ℕ × ℕ × ℕ

private def cyclic (a b c : ℕ) (t : Face) : Prop :=
  t = (a, b, c) ∨ t = (b, c, a) ∨ t = (c, a, b)

private def distinct (s : Move) : Prop :=
  let (x, u, a, b) := s
  x ≠ u ∧ x ≠ a ∧ x ≠ b ∧ u ≠ a ∧ u ≠ b ∧ a ≠ b

private def deleteFace (s : Move) (t : Face) : Prop :=
  let (x, u, a, b) := s
  cyclic x u a t ∨ cyclic x b u t

private def project (x u i : ℕ) : ℕ := if i = x then u else i

private def imageFace (f : ℕ → ℕ) (t : Face) : Face := (f t.1, f t.2.1, f t.2.2)

open Classical in
private def contract (F : List Face) (s : Move) : List Face :=
  F.flatMap fun t => if deleteFace s t then [] else [imageFace (project s.1 s.2.1) t]

private lemma mem_contract {F : List Face} {s : Move} {t : Face} :
    t ∈ contract F s ↔
      ∃ r ∈ F, ¬deleteFace s r ∧ imageFace (project s.1 s.2.1) r = t := by
  classical
  simp only [contract, List.mem_flatMap]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  split <;> simp_all [eq_comm]

private lemma cyclic_pos {a b c : ℕ} {t : Face} {p : ℕ → Pt} (ht : cyclic a b c t)
    (h : 0 < area (p a) (p b) (p c)) : 0 < area (p t.1) (p t.2.1) (p t.2.2) := by
  rcases ht with rfl | rfl | rfl
  · exact h
  · exact (cycle_area _ _ _).symm ▸ h
  · change 0 < area (p c) (p a) (p b)
    rwa [cycle_area, cycle_area]

private lemma wedge {a b u : Pt} (h : area u a b ≠ 0) :
    ∃ d : Pt, ∀ t : ℝ, 0 < t →
      0 < area (u + t • d) u a ∧ 0 < area (u + t • d) b u := by
  have E (t : ℝ) (d : Pt) : area (u + t • d) u a = t * cross (a - u) d ∧
      area (u + t • d) b u = t * cross d (b - u) := by
    simp only [area, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  obtain ⟨d, hd, he⟩ : ∃ d, 0 < cross (a - u) d ∧ 0 < cross d (b - u) := by
    rcases h.lt_or_gt with h | h
    · refine ⟨-((a - u) + (b - u)), ?_, ?_⟩ <;>
        simp only [area, cross, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at * <;>
        linarith
    · refine ⟨(a - u) + (b - u), ?_, ?_⟩ <;>
        simp only [area, cross, Prod.fst_add, Prod.snd_add] at * <;> linarith
  refine ⟨d, fun t ht => ?_⟩
  rw [(E t d).1, (E t d).2]
  exact ⟨mul_pos ht hd, mul_pos ht he⟩

private lemma expand {F : List Face} {s : Move} (hs : distinct s) {p : ℕ → Pt}
    (hg : Generic p) (hp : Positive p (contract F s)) : ∃ q, Generic q ∧ Positive q F := by
  obtain ⟨x, u, a, b⟩ := s
  obtain ⟨hxu, hxa, hxb, hua, hub, hab⟩ := hs
  obtain ⟨d, hd⟩ := wedge (hg.general u a b hua hab hub)
  let q (t : ℝ) (i : ℕ) := if i = x then p u + t • d else p i
  have hc (i : ℕ) : Continuous fun t => q t i := by
    by_cases h : i = x <;> simp only [q, h, ite_true, ite_false] <;> fun_prop
  have h₀ (i : ℕ) : q 0 i = p (project x u i) := by simp [q, project, apply_ite p]
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ F, ¬deleteFace (x, u, a, b) r →
      0 < area (q t r.1) (q t r.2.1) (q t r.2.2) := by
    apply F.finite_toSet.eventually_all.mpr
    intro r hr
    by_cases e : deleteFace (x, u, a, b) r
    · exact Eventually.of_forall fun _ he => (he e).elim
    have hr₀ : 0 < area (q 0 r.1) (q 0 r.2.1) (q 0 r.2.2) := by
      rw [h₀, h₀, h₀]
      exact hp _ (mem_contract.mpr ⟨r, hr, e, rfl⟩)
    exact ((isOpen_lt continuous_const (continuous_area (hc r.1) (hc r.2.1)
      (hc r.2.2))).eventually_mem hr₀).mono fun _ he _ => he
  obtain ⟨t, ht, he⟩ := ev.exists_gt
  apply generic_positive (p := q t)
  intro r hr
  by_cases h : deleteFace (x, u, a, b) r
  · rcases h with h | h
    · exact cyclic_pos h (by simpa [q, hxu.symm, hxa.symm] using (hd t ht).1)
    · exact cyclic_pos h (by simpa [q, hxu.symm, hxb.symm] using (hd t ht).2)
  · exact he r hr h

private lemma realize {F : List Face} {L : List Move} (hL : ∀ s ∈ L, distinct s)
    (h : ∀ t ∈ L.foldl contract F, cyclic 0 1 2 t) : ∃ p, Generic p ∧ Positive p F := by
  induction L generalizing F with
  | nil =>
    let p (i : ℕ) : Pt := if i = 0 then (0, 0) else if i = 1 then (1, 0) else (0, 1)
    exact generic_positive (p := p) fun t ht => cyclic_pos (h t ht) (by norm_num [area, cross, p])
  | cons s L ih =>
    obtain ⟨p, hg, hp⟩ := ih (F := contract F s) (fun r hr => hL r (by simp [hr])) h
    exact expand (hL s (by simp)) hg hp

/-! ## Small fans

Write `eᵢ` for the area of a sector and `gᵢ` for the determinant between its first ray
and the ray two steps later. A removable ear has `0 < gᵢ < eᵢ + eᵢ₊₁`. We use the
Plücker relation to find one without trigonometry.
-/

private lemma sum_area (x a b c : Pt) :
    area a b c = area x a b + area x b c - area x a c := by
  simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring

private lemma plucker (x a b c d : Pt) :
    area x a c * area x b d = area x a b * area x c d - area x d a * area x b c := by
  rw [reverse_area x a d, neg_mul, sub_neg_eq_add]
  exact cross_plucker _ _ _ _

private lemma consecutive {x a b c d : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hc : 0 < area x c d) (h₁ : area a b c ≤ 0) (h₂ : area b c d ≤ 0) :
    area x d a ≤ -(area x a b + area x b c + area x c d) := by
  rw [sum_area x] at h₁ h₂
  have h := mul_le_mul (show area x a b + area x b c ≤ area x a c by linarith)
    (show area x b c + area x c d ≤ area x b d by linarith) (by linarith) (by linarith)
  rw [plucker] at h
  apply le_of_mul_le_mul_right _ hb
  linarith only [h]

private lemma quad {x a b c d : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hc : 0 < area x c d) (hd : 0 < area x d a) :
    (0 < area a b c ∧ 0 < area c d a) ∨ (0 < area b c d ∧ 0 < area d a b) := by
  by_contra! h
  have h₁ : area a b c ≤ 0 ∨ area c d a ≤ 0 := or_iff_not_imp_left.mpr fun h' => h.1 (by linarith)
  have h₂ : area b c d ≤ 0 ∨ area d a b ≤ 0 := or_iff_not_imp_left.mpr fun h' => h.2 (by linarith)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · linarith [consecutive ha hb hc h₁ h₂]
  · linarith [consecutive hd ha hb h₂ h₁]
  · linarith [consecutive hb hc hd h₂ h₁]
  · linarith [consecutive hc hd ha h₁ h₂]

private def ear (x a b c : Pt) := 0 < area x a c ∧ 0 < area a b c

private lemma gaps {x a b c d : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hc : 0 < area x c d) (h₁ : ¬ ear x a b c) (h₂ : ¬ ear x b c d) :
    (0 < area x a c → 0 < area x b d → ¬ 0 < area x d a) ∧
    ((0 < area x a c ↔ 0 < area x b d) ∨ 0 < area x d a) := by
  constructor
  · intro f g
    have h := consecutive ha hb hc (le_of_not_gt (fun e => h₁ ⟨f, e⟩))
      (le_of_not_gt (fun e => h₂ ⟨g, e⟩))
    linarith
  · by_cases e : 0 < area x d a
    · exact Or.inr e
    have pos : 0 < area x a c * area x b d := by
      rw [plucker]
      exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt e) hb.le).trans_lt
        (mul_pos ha hc))
    left
    rcases mul_pos_iff.mp pos with ⟨u, v⟩ | ⟨u, v⟩
    · simp [u, v]
    · simp [u.not_gt, v.not_gt]

private lemma three_reflex {x a b c d e : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hc : 0 < area x c d) (hd : 0 < area x d e) (he : 0 < area x e a)
    (h₁ : ¬ ear x a b c) (h₂ : ¬ ear x b c d) (h₃ : ¬ ear x c d e)
    (f : 0 < area x a c) (g : 0 < area x b d) (i : 0 < area x c e) : False := by
  have h : area b c d ≤ 0 := le_of_not_gt fun t => h₂ ⟨g, t⟩
  have u := consecutive ha hb hc (le_of_not_gt fun t => h₁ ⟨f, t⟩) h
  have v := consecutive hb hc hd h (le_of_not_gt fun t => h₃ ⟨i, t⟩)
  have k := mul_le_mul (show area x d e ≤ -area x e b by linarith)
    (show area x a b ≤ -area x d a by linarith) ha.le (by linarith)
  rw [neg_mul_neg, mul_comm (area x e b), plucker x d e a b] at k
  linarith only [k, mul_pos g he]

private def change (x a b : Pt) : ℤ := if a.2 ≤ x.2 ↔ b.2 ≤ x.2 then 0 else 1

private lemma short_gap {x a b c : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hu : x.2 ≠ a.2) (hn : ¬0 < area x a c) :
    1 ≤ change x a b + change x b c := by
  have hk : (a.2 - x.2) * area x b c + (b.2 - x.2) * (-area x a c) +
      (c.2 - x.2) * area x a b = 0 := by
    simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have h := neg_nonneg.mpr (le_of_not_gt hn)
  have l : ¬ (a.2 ≤ x.2 ∧ b.2 ≤ x.2 ∧ c.2 ≤ x.2) := by
    rintro ⟨s, t, u⟩
    linarith only [hk, mul_neg_of_neg_of_pos (sub_neg.mpr (s.lt_of_ne hu.symm)) hb,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) h,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) ha.le]
  have r : ¬ (x.2 < a.2 ∧ x.2 < b.2 ∧ x.2 < c.2) := by
    rintro ⟨s, t, u⟩
    linarith only [hk, mul_pos (sub_pos.mpr s) hb, mul_nonneg (sub_pos.mpr t).le h,
      mul_pos (sub_pos.mpr u) ha]
  unfold change
  split_ifs <;> first | norm_num; done | grind

private lemma pentagon {x a b c d e : Pt} (ha : 0 < area x a b) (hb : 0 < area x b c)
    (hc : 0 < area x c d) (hd : 0 < area x d e) (he : 0 < area x e a)
    (h₁ : x.2 ≠ a.2) (h₂ : x.2 ≠ b.2) (h₃ : x.2 ≠ c.2) (h₄ : x.2 ≠ d.2) (h₅ : x.2 ≠ e.2)
    (h : change x a b + change x b c + change x c d + change x d e + change x e a ≤ 2) :
    ear x a b c ∨ ear x b c d ∨ ear x c d e ∨ ear x d e a ∨ ear x e a b := by
  by_contra! H
  obtain ⟨s, t, u, v, w⟩ := H
  have b₁ := gaps ha hb hc s t
  have b₂ := gaps hb hc hd t u
  have b₃ := gaps hc hd he u v
  have b₄ := gaps hd he ha v w
  have b₅ := gaps he ha hb w s
  have f₁ := three_reflex ha hb hc hd he s t u
  have f₂ := three_reflex hb hc hd he ha t u v
  have f₃ := three_reflex hc hd he ha hb u v w
  have f₄ := three_reflex hd he ha hb hc v w s
  have f₅ := three_reflex he ha hb hc hd w s t
  have hn : ¬0 < area x a c ∧ ¬0 < area x b d ∧ ¬0 < area x c e ∧
      ¬0 < area x d a ∧ ¬0 < area x e b := by
    clear * - b₁ b₂ b₃ b₄ b₅ f₁ f₂ f₃ f₄ f₅
    grind -ring -linarith
  obtain ⟨p, q, r, i, j⟩ := hn
  have := short_gap ha hb h₁ p
  have := short_gap hb hc h₂ q
  have := short_gap hc hd h₃ r
  have := short_gap hd he h₄ i
  have := short_gap he ha h₅ j
  omega

private def center (p : ℕ → Pt) (x : ℕ) (L : List Arc) : Prop :=
  ∃ u a b, distinct (x, u, a, b) ∧ (u, a) ∈ L ∧ (b, u) ∈ L ∧
    ∀ e ∈ L, e = (u, a) ∨ e = (b, u) ∨ 0 < area (p u) (p e.1) (p e.2)

private lemma sector_ne {α : Type} {p : α → Pt} {x a b : α} (h : 0 < area (p x) (p a) (p b)) :
    x ≠ a ∧ x ≠ b ∧ a ≠ b := by
  constructor
  · rintro rfl; simp [area, cross] at h
  constructor
  · rintro rfl; simp [area, cross] at h
  · rintro rfl; simp [area, cross] at h

private lemma neighbors {p : ℕ → Pt} {x u a b : ℕ} (ha : 0 < area (p x) (p u) (p a))
    (hb : 0 < area (p x) (p b) (p u)) : distinct (x, u, a, b) := by
  obtain ⟨h₁, h₂, h₃⟩ := sector_ne ha
  obtain ⟨h₄, _, h₅⟩ := sector_ne hb
  refine ⟨h₁, h₂, h₄, h₃, h₅.symm, ?_⟩
  rintro rfl
  rw [reverse_area] at hb
  linarith

private lemma center_triangle {p : ℕ → Pt} {x a b c : ℕ}
    (ha : 0 < area (p x) (p a) (p b)) (hb : 0 < area (p x) (p b) (p c))
    (hc : 0 < area (p x) (p c) (p a)) : center p x [(a, b), (b, c), (c, a)] := by
  have h : 0 < area (p a) (p b) (p c) := by
    rw [sum_area (p x), reverse_area (p x) (p c) (p a)]
    linarith
  exact ⟨a, b, c, neighbors ha hc, by simp, by simp, by simp [h]⟩

private lemma center_quad {p : ℕ → Pt} {x a b c d : ℕ}
    (ha : 0 < area (p x) (p a) (p b)) (hb : 0 < area (p x) (p b) (p c))
    (hc : 0 < area (p x) (p c) (p d)) (hd : 0 < area (p x) (p d) (p a)) :
    center p x [(a, b), (b, c), (c, d), (d, a)] := by
  rcases quad ha hb hc hd with ⟨h, k⟩ | ⟨h, k⟩
  · rw [cycle_area (p a) (p c) (p d)] at k
    exact ⟨a, b, d, neighbors ha hd, by simp, by simp, by simp [h, k]⟩
  · rw [cycle_area (p b) (p d) (p a)] at k
    exact ⟨b, c, a, neighbors hb ha, by simp, by simp, by simp [h, k]⟩

private lemma center_ear {p : ℕ → Pt} {x a b c d e : ℕ}
    (ha : 0 < area (p x) (p a) (p b)) (hb : 0 < area (p x) (p b) (p c))
    (hc : 0 < area (p x) (p c) (p d)) (hd : 0 < area (p x) (p d) (p e))
    (he : 0 < area (p x) (p e) (p a)) (h : ear (p x) (p a) (p b) (p c)) :
    center p x [(a, b), (b, c), (c, d), (d, e), (e, a)] := by
  rcases quad h.1 hc hd he with ⟨s, t⟩ | ⟨s, t⟩
  · rw [cycle_area (p a) (p d) (p e)] at t
    exact ⟨a, b, e, neighbors ha he, by simp, by simp, by simp [h.2, s, t]⟩
  · have u : 0 < area (p c) (p a) (p b) := by rw [cycle_area, cycle_area]; exact h.2
    rw [cycle_area (p c) (p e) (p a)] at t
    exact ⟨c, d, b, neighbors hc hb, by simp, by simp, by simp [u, s, t]⟩

private lemma center_perm {p : ℕ → Pt} {x : ℕ} {L K : List Arc} (h : L.Perm K)
    (hk : center p x K) : center p x L := by
  simpa only [center, h.mem_iff] using hk

private lemma center_rot {p : ℕ → Pt} {x : ℕ} {a b c d e : Arc}
    (h : center p x [b, c, d, e, a]) : center p x [a, b, c, d, e] :=
  center_perm (List.perm_append_comm (l₁ := [a]) (l₂ := [b, c, d, e])) h

private lemma center_pentagon {p : ℕ → Pt} {x a b c d e : ℕ} (hg : Generic p)
    (ha : 0 < area (p x) (p a) (p b)) (hb : 0 < area (p x) (p b) (p c))
    (hc : 0 < area (p x) (p c) (p d)) (hd : 0 < area (p x) (p d) (p e))
    (he : 0 < area (p x) (p e) (p a))
    (h : change (p x) (p a) (p b) + change (p x) (p b) (p c) + change (p x) (p c) (p d) +
      change (p x) (p d) (p e) + change (p x) (p e) (p a) ≤ 2) :
    center p x [(a, b), (b, c), (c, d), (d, e), (e, a)] := by
  rcases pentagon ha hb hc hd he (mt (@hg.heights x a) (sector_ne ha).1)
      (mt (@hg.heights x b) (sector_ne hb).1) (mt (@hg.heights x c) (sector_ne hc).1)
      (mt (@hg.heights x d) (sector_ne hd).1) (mt (@hg.heights x e) (sector_ne he).1) h with
    h | h | h | h | h
  · exact center_ear ha hb hc hd he h
  · exact center_rot (center_ear hb hc hd he ha h)
  · exact center_rot (center_rot (center_ear hc hd he ha hb h))
  · exact center_rot (center_rot (center_rot (center_ear hd he ha hb hc h)))
  · exact center_rot (center_rot (center_rot (center_rot (center_ear he ha hb hc hd h))))

private def closes (a b : ℕ) (L : List Arc) : Prop :=
  (a :: L.map Prod.fst).Perm (b :: L.map Prod.snd)

private lemma peel {a b : ℕ} {L : List Arc} (h : closes a b L) (h' : a ≠ b) :
    ∃ c M, L.Perm ((b, c) :: M) ∧ closes a c M := by
  have hm := h.mem_iff.mpr (List.mem_cons_self (a := b) (l := L.map Prod.snd))
  have hb := (List.mem_cons.mp hm).resolve_left h'.symm
  obtain ⟨⟨_, c⟩, he, rfl⟩ := List.mem_map.mp hb
  have P := List.perm_cons_erase he
  refine ⟨c, _, P, ?_⟩
  have k := ((P.map Prod.fst).symm.cons a).trans (h.trans ((P.map Prod.snd).cons _))
  exact ((List.Perm.swap _ _ _).trans k).cons_inv

private def sectors (p : ℕ → Pt) (x : ℕ) (L : List Arc) : Prop :=
  ∀ e ∈ L, 0 < area (p x) (p e.1) (p e.2)

private lemma next_sector {p : ℕ → Pt} {x a b : ℕ} {L : List Arc} (h : closes a b L)
    (hp : sectors p x L) (h' : a ≠ b) :
    ∃ c M, L.Perm ((b, c) :: M) ∧ closes a c M ∧ 0 < area (p x) (p b) (p c) ∧ sectors p x M := by
  obtain ⟨c, M, hM, hc⟩ := peel h h'
  exact ⟨c, M, hM, hc, hp (b, c) (hM.mem_iff.mpr (by simp)),
    fun e he => hp e (hM.mem_iff.mpr (by simp [he]))⟩

private lemma short_closed {p : ℕ → Pt} {x : ℕ} {L : List Arc}
    (h : (L.map Prod.fst).Perm (L.map Prod.snd)) (hp : sectors p x L)
    (hl : L.length ≤ 2) : L = [] := by
  rcases L with _ | ⟨⟨a, b⟩, L⟩
  · rfl
  have hab := hp (a, b) (by simp)
  obtain ⟨c, M, hM, hc, hbc, _⟩ := next_sector (a := a) (b := b) (L := L) h
    (p := p) (x := x) (fun e he => hp e (by simp [he])) (sector_ne hab).2.2
  have hc' := hM.length_eq
  simp only [List.length_cons] at hl hc'
  have hm : M = [] := List.length_eq_zero_iff.mp (by omega)
  subst M
  have hne := (neighbors hbc hab).2.2.2.2.2
  simp [closes] at hc
  exact (hne hc.symm).elim

private lemma small_center {p : ℕ → Pt} {x : ℕ} {L : List Arc} (hg : Generic p)
    (h : (L.map Prod.fst).Perm (L.map Prod.snd)) (hp : sectors p x L)
    (hn : L ≠ []) (hl : L.length ≤ 5)
    (hw : (L.map fun e => change (p x) (p e.1) (p e.2)).sum ≤ 2) : center p x L := by
  rcases L with _ | ⟨⟨a, b⟩, L⟩
  · contradiction
  have ha : 0 < area (p x) (p a) (p b) := hp (a, b) (by simp)
  obtain ⟨c, M, hM, hc, hb, pM⟩ := next_sector (a := a) (b := b) (L := L) h
    (p := p) (x := x) (fun e he => hp e (by simp [he])) (sector_ne ha).2.2
  obtain ⟨d, N, hN, hd, h₃, pN⟩ := next_sector hc pM (neighbors hb ha).2.2.2.2.2.symm
  have r := (hM.trans (hN.cons (b, c))).cons (a, b)
  have l := r.length_eq
  simp only [List.length_cons] at hl l
  by_cases he : a = d
  · subst d
    have n := short_closed (List.Perm.cons_inv hd) pN (by omega)
    subst N
    exact center_perm r (center_triangle ha hb h₃)
  obtain ⟨e, K, hK, he', h₄, pK⟩ := next_sector hd pN he
  have r' := r.trans (((hK.cons (c, d)).cons (b, c)).cons (a, b))
  have l' := hK.length_eq
  simp only [List.length_cons] at l'
  by_cases hf : a = e
  · subst e
    have k := short_closed (List.Perm.cons_inv he') pK (by omega)
    subst K
    exact center_perm r' (center_quad ha hb h₃ h₄)
  obtain ⟨f, J, hJ, hf', h₅, _⟩ := next_sector he' pK hf
  have l'' := hJ.length_eq
  simp only [List.length_cons] at l''
  have n : J = [] := List.length_eq_zero_iff.mp (by omega)
  subst J
  have e : a = f := List.cons.inj (List.perm_singleton.mp hf') |>.1
  subst f
  have s := r'.trans ((((hJ.cons (d, e)).cons (c, d)).cons (b, c)).cons (a, b))
  rw [(s.map fun e => change (p x) (p e.1) (p e.2)).sum_eq] at hw
  apply center_perm s
  apply center_pentagon hg ha hb h₃ h₄ h₅
  simpa [add_assoc] using hw

/-! ## Extracting the link and counting sectors -/

private def part (x : ℕ) (t : Face) : List Arc :=
  if t.1 = x then [(t.2.1, t.2.2)] else if t.2.1 = x then [(t.2.2, t.1)]
  else if t.2.2 = x then [(t.1, t.2.1)] else []

private def link (x : ℕ) (F : List Face) := F.flatMap (part x)

private lemma part_iff {p : ℕ → Pt} {x : ℕ} {a b c : ℕ} (h : 0 < area (p a) (p b) (p c))
    (e : Arc) : e ∈ part x (a, b, c) ↔ cyclic x e.1 e.2 (a, b, c) := by
  have hne := sector_ne h
  obtain ⟨u, v⟩ := e
  simp only [part, cyclic, Prod.mk.injEq]
  split_ifs <;> simp <;> grind

private lemma link_sectors {p : ℕ → Pt} {F : List Face} (hp : Positive p F) (x : ℕ) :
    sectors p x (link x F) := by
  intro e he
  obtain ⟨⟨a, b, c⟩, ht, hm⟩ := List.mem_flatMap.mp he
  have h : 0 < area (p a) (p b) (p c) := hp _ ht
  have hc := (part_iff h e).mp hm
  rcases hc with h₁ | h₁ | h₁ <;> simp only [Prod.mk.injEq] at h₁ <;>
    obtain ⟨rfl, h₂, h₃⟩ := h₁ <;> grind [cycle_area]

private def flag (x a : ℕ) : ℤ := if a = x then 1 else 0

private lemma link_perm {p : ℕ → Pt} {F : List Face} (hp : Positive p F)
    (hb : Balanced F) (x : ℕ) (hx : 3 ≤ x) :
    ((link x F).map Prod.fst).Perm ((link x F).map Prod.snd) := by
  rw [List.perm_iff_count]
  intro y
  let w (a b : ℕ) := flag x a * flag y b - flag x b * flag y a
  have H (L : List Face) (h : Positive p L) : (L.map (around w)).sum =
      (((link x L).map Prod.fst).count y : ℤ) - ((link x L).map Prod.snd).count y := by
    induction L with
    | nil => simp [link]
    | cons t L ih =>
      obtain ⟨a, b, c⟩ := t
      have hn := sector_ne (p := p) (x := a) (a := b) (b := c) (h _ (List.mem_cons_self ..))
      have eq : around w (a, b, c) =
          (((part x (a, b, c)).map Prod.fst).count y : ℤ) -
          ((part x (a, b, c)).map Prod.snd).count y := by
        simp only [around, w, part, flag]
        by_cases ha : a = x
        · subst a; simp [hn.1.symm, hn.2.1.symm, List.count_cons]; split_ifs <;> grind
        by_cases hb : b = x
        · subst b; simp [ha, hn.2.2.symm, List.count_cons]; split_ifs <;> grind
        by_cases hc : c = x
        · subst c; simp [ha, hb, List.count_cons]; split_ifs <;> grind
        simp [ha, hb, hc]
      rw [List.map_cons, List.sum_cons, eq, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      simp only [link, List.flatMap_cons, List.map_append, List.count_append, Nat.cast_add]; ring
  have h := hb w (fun a b => by unfold w; ring)
  rw [H F hp] at h
  have e : around w (0, 1, 2) = 0 := by
    simp [around, w, flag, show 0 ≠ x by omega, show 1 ≠ x by omega, show 2 ≠ x by omega]
  rw [e] at h
  omega

private lemma wind_at {a b c : Pt} (h : 0 < area a b c) : wind a a b c = change a b c := by
  have h₁ : area a b a = 0 := by simp [area, cross]
  have h₂ : area c a a = 0 := by simp [area, cross]
  simp [wind, ray, side, h₁, h₂, cycle_area a b c, h, change]

private lemma link_wind {p : ℕ → Pt} {F : List Face} (hp : Positive p F)
    (hb : Balanced F) (x : ℕ) :
    ((link x F).map fun e => change (p x) (p e.1) (p e.2)).sum ≤ 2 := by
  let w (a b : ℕ) := ray (p x) (p a) (p b)
  have aux (L : List Face) (h : Positive p L) :
      ((link x L).map fun e => change (p x) (p e.1) (p e.2)).sum ≤ (L.map (around w)).sum := by
    induction L with
    | nil => exact le_rfl
    | cons t L ih =>
      obtain ⟨a, b, c⟩ := t
      have ht : 0 < area (p a) (p b) (p c) := h _ (List.mem_cons_self ..)
      rw [link, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      refine add_le_add ?_ (ih (fun t hm => h t (List.mem_cons_of_mem _ hm)))
      change _ ≤ wind (p x) (p a) (p b) (p c)
      simp only [part]
      split_ifs with ha hb hc
      · subst x; simp [wind_at ht]
      · subst x; rw [← wind_cycle, wind_at (by rwa [cycle_area])]; simp
      · subst x; rw [← wind_cycle, ← wind_cycle, wind_at (by rwa [cycle_area, cycle_area])]; simp
      · simpa using wind_nonneg (z := p x) ht
  have H := aux F hp
  rw [hb w (fun a b => ray_swap _ _ _)] at H
  exact H.trans (wind_le _ _ _ _)

private def usesLabel (i : ℕ) (t : Face) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

private def covered (S : Finset ℕ) (t : Face) := ∀ i, usesLabel i t → i < 3 ∨ i ∈ S

private def active (F : List Face) : Finset ℕ :=
  (F.flatMap fun t => [t.1, t.2.1, t.2.2]).toFinset.filter (3 ≤ ·)

private lemma mem_active {x : ℕ} {F : List Face} :
    x ∈ active F ↔ 3 ≤ x ∧ ∃ t ∈ F, usesLabel x t := by
  simp [active, List.mem_flatMap, usesLabel, and_comm]

private lemma active_covers (F : List Face) (t : Face) (ht : t ∈ F) : covered (active F) t :=
  fun _ hi => or_iff_not_imp_left.mpr fun h => mem_active.mpr ⟨le_of_not_gt h, t, ht, hi⟩

private lemma link_ne_nil {F : List Face} {x : ℕ} (hx : x ∈ active F) : link x F ≠ [] := by
  obtain ⟨-, t, ht, h⟩ := mem_active.mp hx
  intro e
  have he : part x t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    have hmem : y ∈ link x F := List.mem_flatMap.mpr ⟨t, ht, hy⟩
    simp [e] at hmem
  unfold part at he
  split_ifs at he
  grind [usesLabel]

private def budget (p : ℕ → Pt) (S : Finset ℕ) (a b : ℕ) : ℤ :=
  ray (p 0) (p a) (p b) + ray (p 1) (p a) (p b) + ray (p 2) (p a) (p b) +
    ∑ i ∈ S, ray (p i) (p a) (p b)

private lemma budget_skew (p : ℕ → Pt) (S : Finset ℕ) (a b : ℕ) :
    budget p S b a = -budget p S a b := by
  simp only [budget, ray_swap _ (p a) (p b), Finset.sum_neg_distrib]; ring

private lemma budget_eq (p : ℕ → Pt) (S : Finset ℕ) (a b c : ℕ) :
    around (budget p S) (a, b, c) = wind (p 0) (p a) (p b) (p c) + wind (p 1) (p a) (p b) (p c) +
      wind (p 2) (p a) (p b) (p c) + ∑ i ∈ S, wind (p i) (p a) (p b) (p c) := by
  simp only [budget, around, wind, Finset.sum_add_distrib]; ring

private lemma wind_vertices {a b c : Pt} (h : 0 < area a b c)
    (hu : a.2 ≠ b.2) (hv : b.2 ≠ c.2) (hw : a.2 ≠ c.2) :
    wind a a b c + wind b a b c + wind c a b c = 1 := by
  rw [wind_at h, ← wind_cycle b, wind_at (by rwa [cycle_area]), ← wind_cycle c,
    ← wind_cycle c b c a, wind_at (by rwa [cycle_area, cycle_area])]
  unfold change
  split_ifs <;> first | norm_num; done | grind

-- Each triangle contributes at least one when we sum its winding counts at the
-- vertices: it contributes exactly one at its own three vertices together.
private lemma count_face {p : ℕ → Pt} {a b c : ℕ} {S : Finset ℕ} (hg : Generic p)
    (h : 0 < area (p a) (p b) (p c)) (hs : covered S (a, b, c)) :
    1 ≤ around (budget p S) (a, b, c) := by
  let w (i : ℕ) := wind (p i) (p a) (p b) (p c)
  have hn (i : ℕ) : 0 ≤ w i := wind_nonneg h
  have sub : ({a, b, c} : Finset ℕ) ⊆ {0, 1, 2} ∪ S := by
    intro i hi
    have e := hs i (by simpa [usesLabel] using hi)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact e.imp_left (by omega)
  obtain ⟨hab, hac, hbc⟩ := sector_ne h
  have hw := wind_vertices h (mt (@hg.heights a b) hab) (mt (@hg.heights b c) hbc)
    (mt (@hg.heights a c) hac)
  rw [budget_eq]
  calc
    (1 : ℤ) = ∑ i ∈ ({a, b, c} : Finset ℕ), w i := by
      simpa [w, hab, hac, hbc, add_assoc] using hw.symm
    _ ≤ ∑ i ∈ ({0, 1, 2} : Finset ℕ) ∪ S, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)
    _ ≤ (∑ i ∈ ({0, 1, 2} : Finset ℕ), w i) + ∑ i ∈ S, w i := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hn i))
    _ = _ := by simp [w, add_assoc]

private lemma face_count {p : ℕ → Pt} {F : List Face} (hp : Positive p F)
    (hb : Balanced F) (hg : Generic p) (ho : 0 < area (p 0) (p 1) (p 2)) :
    F.length ≤ 2 * (active F).card + 1 := by
  have hw := wind_vertices ho (mt (@hg.heights 0 1) (by decide))
    (mt (@hg.heights 1 2) (by decide)) (mt (@hg.heights 0 2) (by decide))
  have le : (F.map fun _ => (1 : ℤ)).sum ≤ (F.map (around (budget p (active F)))).sum := by
    apply List.sum_le_sum
    rintro ⟨a, b, c⟩ ht
    exact count_face hg (hp (a, b, c) ht) (active_covers F _ ht)
  rw [hb _ (budget_skew _ _), budget_eq, hw, List.map_const', List.sum_replicate,
    nsmul_eq_mul, mul_one] at le
  have H := Finset.sum_le_sum (s := active F) (fun i _ => wind_le (p i) (p 0) (p 1) (p 2))
  simp only [Finset.sum_const, nsmul_eq_mul] at H
  omega

private lemma no_outer {p : ℕ → Pt} {F : List Face} (hp : Positive p F)
    (hb : Balanced F) (hg : Generic p) (hn : ¬∀ t ∈ F, cyclic 0 1 2 t) :
    ∀ t ∈ F, ¬cyclic 0 1 2 t := by
  intro t ht hc
  let w := budget p (active F)
  have h := hb w (budget_skew p (active F))
  have e : around w (0, 1, 2) = around w t := by
    rcases hc with rfl | rfl | rfl <;> unfold around <;> dsimp <;> ring
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp ht
  rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h
  have le : ((A ++ B).map fun _ => (1 : ℤ)).sum ≤ ((A ++ B).map (around w)).sum := by
    apply List.sum_le_sum
    rintro ⟨a, b, c⟩ hm
    have ht : (a, b, c) ∈ A ++ t :: B := by simp at hm ⊢; tauto
    exact count_face hg (hp (a, b, c) ht) (active_covers _ _ ht)
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, List.length_append,
    List.map_append, List.sum_append] at le
  have eA : A = [] := List.length_eq_zero_iff.mp (by omega)
  have eB : B = [] := List.length_eq_zero_iff.mp (by omega)
  exact hn (by simp [eA, eB, hc])

-- Charge two units to each directed outer side. Unless only the outer triangle
-- remains, the charge plus the number of interior corners is at most three per face.
private def toll (a b : ℕ) : ℤ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2
  else if (b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 0) then -2 else 0

private lemma toll_skew (a b : ℕ) : toll b a = -toll a b := by
  unfold toll
  split_ifs <;> omega

private lemma toll_cost {S : Finset ℕ} (hs : ∀ i ∈ S, 3 ≤ i) {a b c : ℕ}
    (hn : ¬cyclic 0 1 2 (a, b, c)) :
    (∑ i ∈ S, ((part i (a, b, c)).length : ℤ)) + around toll (a, b, c) ≤ 3 := by
  let f (i v : ℕ) := if v = i then (1 : ℤ) else 0
  have le : (∑ i ∈ S, ((part i (a, b, c)).length : ℤ)) ≤
      ∑ i ∈ S, (f i a + f i b + f i c) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [f, part]
    split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib, f, Finset.sum_ite_eq] at le
  have ha := hs a
  have hb := hs b
  have hc := hs c
  simp only [around, toll, cyclic, Prod.mk.injEq] at hn ⊢
  grind (splits := 20)

private lemma sum_links (S : Finset ℕ) (F : List Face) :
    (∑ i ∈ S, ((link i F).length : ℤ)) =
      (F.map fun t => ∑ i ∈ S, ((part i t).length : ℤ)).sum := by
  induction F with
  | nil => simp [link]
  | cons t F ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, link, List.flatMap_cons, List.length_append,
      Nat.cast_add, Finset.sum_add_distrib]

private lemma low_center {p : ℕ → Pt} {F : List Face} (hp : Positive p F)
    (hb : Balanced F) (hg : Generic p) (ho : 0 < area (p 0) (p 1) (p 2))
    (hn : ¬∀ t ∈ F, cyclic 0 1 2 t) : ∃ x ∈ active F, center p x (link x F) := by
  have e : ∃ x ∈ active F, (link x F).length ≤ 5 := by
    by_contra! h
    have l := Finset.sum_le_sum (s := active F) (fun i hi =>
      show (6 : ℤ) ≤ (link i F).length by exact_mod_cast Nat.succ_le_of_lt (h i hi))
    rw [Finset.sum_const, nsmul_eq_mul, sum_links] at l
    have u : (F.map (fun t => (∑ i ∈ active F, ((part i t).length : ℤ)) + around toll t)).sum ≤
        (F.map fun _ => (3 : ℤ)).sum := by
      refine List.sum_le_sum ?_
      rintro ⟨a, b, c⟩ ht
      exact toll_cost (fun _ hm => (mem_active.mp hm).1) (no_outer hp hb hg hn (a, b, c) ht)
    rw [List.sum_map_add, hb toll toll_skew, show around toll (0, 1, 2) = 6 by decide,
      List.map_const', List.sum_replicate, nsmul_eq_mul] at u
    have := face_count hp hb hg ho
    omega
  obtain ⟨x, hx, hl⟩ := e
  exact ⟨x, hx, small_center hg (link_perm hp hb x (mem_active.mp hx).1) (link_sectors hp x)
    (link_ne_nil hx) hl (link_wind hp hb x)⟩

private lemma contract_balance {F : List Face} (hb : Balanced F) {x u a b : ℕ} (hx : 3 ≤ x) :
    Balanced (contract F (x, u, a, b)) := by
  classical
  intro w hw
  let f := project x u
  let v i j := w (f i) (f j)
  have hv : ∀ i j, v j i = -v i j := fun i j => hw _ _
  have hzero : w u u = 0 := by have := hw u u; omega
  have he : f x = u := by simp [f, project]
  have hu : f u = u := by simp [f, project]
  have aux (L : List Face) : ((contract L (x, u, a, b)).map (around w)).sum =
      (L.map (around v)).sum := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      simp only [contract, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      congr 1
      split_ifs with h
      · change (0 : ℤ) = around v t
        rcases h with (h | h | h) | (h | h | h) <;> subst t <;>
          simp only [around, v, he, hu, hzero] <;>
          first | linarith [hw u (f a)] | linarith [hw u (f b)]
      · simp [around, imageFace, v, f]
  rw [aux, hb v hv]
  simp [around, v, f, project, show 0 ≠ x by omega, show 1 ≠ x by omega, show 2 ≠ x by omega]

private lemma projected_pos {p : ℕ → Pt} {x u a b : ℕ} {F : List Face} (hp : Positive p F)
    (hc : ∀ e ∈ link x F, e = (u, a) ∨ e = (b, u) ∨ 0 < area (p u) (p e.1) (p e.2)) :
    Positive p (contract F (x, u, a, b)) := by
  intro t ht
  obtain ⟨⟨i, j, k⟩, hr, hn, rfl⟩ := mem_contract.mp ht
  have h : 0 < area (p i) (p j) (p k) := hp _ hr
  have H (r s : ℕ) (he : cyclic x r s (i, j, k)) : 0 < area (p u) (p r) (p s) := by
    have hm : (r, s) ∈ link x F := List.mem_flatMap.mpr ⟨_, hr, (part_iff h (r, s)).mpr he⟩
    rcases hc _ hm with e | e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (hn (Or.inl he)).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact (hn (Or.inr he)).elim
    · exact e
  obtain ⟨hij, hik, hjk⟩ := sector_ne h
  change 0 < area (p (project x u i)) (p (project x u j)) (p (project x u k))
  by_cases hi : i = x
  · subst i; simpa [project, hij.symm, hik.symm] using H j k (Or.inl rfl)
  by_cases hj : j = x
  · subst j
    simp only [project, hi, hjk.symm, ite_false, ite_true]
    rw [cycle_area, cycle_area]
    exact H k i (Or.inr (Or.inr rfl))
  by_cases hk : k = x
  · subst k
    simp only [project, hi, hj, ite_false, ite_true]
    rw [cycle_area]
    exact H i j (Or.inr (Or.inl rfl))
  simpa [project, hi, hj, hk] using h

private lemma part_labels {x i j : ℕ} {F : List Face} (he : (i, j) ∈ link x F) :
    (i < 3 ∨ i ∈ active F) ∧ (j < 3 ∨ j ∈ active F) := by
  obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp he
  have hc := active_covers F t ht
  refine ⟨hc i ?_, hc j ?_⟩ <;> unfold part at h <;> split_ifs at h <;> simp at h <;>
    grind [usesLabel]

private lemma contract_active {F : List Face} {x u a b : ℕ} (hu : u < 3 ∨ u ∈ active F)
    (hxu : x ≠ u) : active (contract F (x, u, a, b)) ⊆ (active F).erase x := by
  intro i hi
  obtain ⟨hle, t, ht, hm⟩ := mem_active.mp hi
  obtain ⟨r, hr, _, rfl⟩ := mem_contract.mp ht
  have h (j : ℕ) (h' : usesLabel j r) (e : i = project x u j) : i ∈ (active F).erase x := by
    rw [Finset.mem_erase]
    by_cases h : j = x
    · simp only [project, h, ite_true] at e
      subst i
      exact ⟨hxu.symm, hu.resolve_left (not_lt.mpr hle)⟩
    · simp only [project, h, ite_false] at e
      subst i
      exact ⟨h, mem_active.mpr ⟨hle, r, hr, h'⟩⟩
  rcases hm with e | e | e
  · exact h r.1 (Or.inl rfl) e
  · exact h r.2.1 (Or.inr (Or.inl rfl)) e
  · exact h r.2.2 (Or.inr (Or.inr rfl)) e

private def fits (S : Finset ℕ) (m : Move) : Prop :=
  let (x, u, a, b) := m
  x ∈ S ∧ (u < 3 ∨ u ∈ S) ∧ (a < 3 ∨ a ∈ S) ∧ (b < 3 ∨ b ∈ S)

private lemma eliminate {p : ℕ → Pt} (hg : Generic p) (ho : 0 < area (p 0) (p 1) (p 2))
    (F : List Face) (hp : Positive p F) (hb : Balanced F) :
    ∃ L : List Move, L.length ≤ (active F).card ∧ (∀ s ∈ L, distinct s ∧ fits (active F) s) ∧
      ∀ t ∈ L.foldl contract F, cyclic 0 1 2 t := by
  by_cases hn : ∀ t ∈ F, cyclic 0 1 2 t
  · exact ⟨[], by simp, by simp, hn⟩
  obtain ⟨x, hx, u, a, b, hd, ha, hb', hc⟩ := low_center hp hb hg ho hn
  obtain ⟨hu, h₁⟩ := part_labels ha
  have h₂ := (part_labels hb').1
  let s := (x, u, a, b)
  have hsub := contract_active (a := a) (b := b) hu hd.1
  have hcard : (active (contract F s)).card < (active F).card :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hx)
  obtain ⟨L, hl, hL, hf⟩ := eliminate hg ho (contract F s) (projected_pos hp hc)
    (contract_balance hb (mem_active.mp hx).1)
  refine ⟨s :: L, by simp only [List.length_cons]; omega, ?_, hf⟩
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨hd, hx, hu, h₁, h₂⟩
  · obtain ⟨h, i, j, k, l⟩ := hL m hm
    have sub : active (contract F s) ⊆ active F := hsub.trans (Finset.erase_subset _ _)
    exact ⟨h, sub i, j.imp_right (@sub _), k.imp_right (@sub _), l.imp_right (@sub _)⟩
termination_by (active F).card

/-! ## Obtaining the initial triangulation

The point-set triangulation lemmas use integer points. Approximate a generic drawing on
just the labels of interest, preserving all orientation signs. These auxiliary integers
never appear in the certificate.
-/

open FlipDistancePointSetTriangulation (FlipDistancePointSetTriangulationInstance pointSet
  IsTriangulation)
open ConstrainedTriangulation (point coord SegmentsMeetAtEndpoints)

private def tick (x t : ℝ) := (⌊max x 0 * t⌋₊, ⌊max (-x) 0 * t⌋₊)

private def value (n : ℕ × ℕ) : ℝ := (n.1 : ℝ) - n.2

private lemma tick_lim (x : ℝ) : Tendsto (fun t => value (tick x t) / t) atTop (𝓝 x) := by
  have h := (tendsto_nat_floor_mul_div_atTop (le_max_right x 0)).sub
    (tendsto_nat_floor_mul_div_atTop (le_max_right (-x) 0))
  have e : max x 0 - max (-x) 0 = x := by grind
  rw [e] at h
  simpa only [value, tick, sub_div] using h

private def meshInstance {n : ℕ} (v : Fin n → ℕ) (p : ℕ → Pt) (t : ℝ) :
    FlipDistancePointSetTriangulationInstance :=
  (n, List.ofFn (fun i => (tick (p (v i)).1 t, tick (p (v i)).2 t)), [], [], 1)

private abbrev grid {n : ℕ} (v : Fin n → ℕ) (p : ℕ → Pt) (t : ℝ) : Fin n → Pt :=
  point (pointSet (meshInstance v p t))

private lemma grid_lim {n : ℕ} (v : Fin n → ℕ) (p : ℕ → Pt) :
    Tendsto (fun t : ℝ => fun i => t⁻¹ • grid v p t i) atTop (𝓝 (p ∘ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  have h := (tick_lim (p (v i)).1).prodMk_nhds (tick_lim (p (v i)).2)
  simpa [grid, point, coord, pointSet, meshInstance, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, value, div_eq_inv_mul] using h

private lemma grid_exists {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v) {p : ℕ → Pt}
    (hg : Generic p) : ∃ t, GeneralPosition (grid v p t) ∧
      ∀ a b c, 0 < Orient (grid v p t) a b c ↔ 0 < area (p (v a)) (p (v b)) (p (v c)) := by
  let f (t : ℝ) (i : Fin n) := t⁻¹ • grid v p t i
  have h : Tendsto f atTop (𝓝 (p ∘ v)) := grid_lim v p
  have hi : ∀ᶠ t in atTop, ∀ i j, i ≠ j → f t i ≠ f t j := by
    simp only [eventually_all]
    intro i j e
    have he : p (v i) ≠ p (v j) := fun e' => e (hv (hg.heights (congrArg Prod.snd e')))
    have hu : IsOpen {q : Fin n → Pt | q i ≠ q j} :=
      isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    exact h.eventually (hu.eventually_mem (x := p ∘ v) he)
  have ho : ∀ᶠ t in atTop, ∀ a b c, 0 < area (p (v a)) (p (v b)) (p (v c)) →
      0 < area (f t a) (f t b) (f t c) := by
    simp only [eventually_all]
    intro a b c he
    exact h.eventually ((isOpen_lt continuous_const (continuous_area (continuous_apply a)
      (continuous_apply b) (continuous_apply c))).eventually_mem (x := p ∘ v) he)
  obtain ⟨t, hti, hto⟩ := (hi.and ho).exists
  have forward (a b c : Fin n) (h₁ : 0 < area (p (v a)) (p (v b)) (p (v c))) :
      0 < Orient (grid v p t) a b c := by
    have e : area (f t a) (f t b) (f t c) = t⁻¹ ^ 2 * Orient (grid v p t) a b c := by
      simp only [area, f, Orient, cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    exact pos_of_mul_pos_right (e ▸ hto a b c h₁ : 0 < t⁻¹ ^ 2 * Orient (grid v p t) a b c)
      (sq_nonneg _)
  have backward (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (h₁ : 0 ≤ Orient (grid v p t) a b c) : 0 < area (p (v a)) (p (v b)) (p (v c)) := by
    rcases (hg.general _ _ _ (hv.ne hab) (hv.ne hbc) (hv.ne hac)).lt_or_gt with h' | h'
    · have k := forward a c b (by rw [reverse_area]; exact neg_pos.mpr h')
      rw [orient_swap_bc] at k; linarith
    · exact h'
  refine ⟨t, ⟨?_, ?_⟩, fun a b c => ⟨fun h' => ?_, forward a b c⟩⟩
  · intro a b e
    exact Classical.byContradiction fun hn => hti a b hn (congrArg (fun y => t⁻¹ • y) e)
  · intro a b c ha hb hc he
    have hz : Orient (grid v p t) a b c = 0 := (collinear_iff_cross_eq_zero _ _ _).mp he
    exact hz.not_gt (forward a b c (backward a b c ha hb hc hz.ge))
  · obtain ⟨ha, hc, hb⟩ := sector_ne (p := grid v p t) (x := a) (a := b) (b := c) h'
    exact backward a b c ha hb hc h'.le

private def framed (p : ℕ → Pt) (S : Finset ℕ) : Prop :=
  0 < area (p 0) (p 1) (p 2) ∧ ∀ i ∈ S, 3 ≤ i →
    0 < area (p 0) (p 1) (p i) ∧ 0 < area (p 1) (p 2) (p i) ∧ 0 < area (p 2) (p 0) (p i)

private def separate (p : ℕ → Pt) (S : Finset ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, E a b → E c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ (SimpleGraph.Segment (p a) (p b) ∩ SimpleGraph.Segment (p c) (p d)).Nonempty

private lemma generic_frame {p : ℕ → Pt} {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (hf : framed p S) (hs : separate p S E) :
    ∃ q, Generic q ∧ framed q S ∧ separate q S E := by
  have left (a b c : ℕ) (h : 0 < area (p a) (p b) (p c)) :
      ∀ᶠ q in 𝓝 p, 0 < area (q a) (q b) (q c) :=
    (isOpen_lt continuous_const (continuous_area (continuous_apply a) (continuous_apply b)
      (continuous_apply c))).eventually_mem h
  have ef : ∀ᶠ q in 𝓝 p, framed q S := by
    refine (left 0 1 2 hf.1).and ?_
    apply S.finite_toSet.eventually_all.mpr
    intro i hi
    by_cases h : 3 ≤ i
    · obtain ⟨h₁, h₂, h₃⟩ := hf.2 i hi h
      exact ((left 0 1 i h₁).and ((left 1 2 i h₂).and (left 2 0 i h₃))).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ he => (h he).elim
  have es : ∀ᶠ q in 𝓝 p, separate q S E := by
    unfold separate
    apply S.finite_toSet.eventually_all.mpr
    intro a ha
    apply S.finite_toSet.eventually_all.mpr
    intro b hb
    apply S.finite_toSet.eventually_all.mpr
    intro c hc
    apply S.finite_toSet.eventually_all.mpr
    intro d hd
    by_cases he : E a b ∧ E c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := he
      let U := Set.Icc (0 : ℝ) 1
      let atSeg (i j : ℕ) (q : ℕ → Pt) (r : ℝ) := q i + r • (q j - q i)
      let V := {z : (ℕ → Pt) × ℝ × ℝ | atSeg a b z.1 z.2.1 ≠ atSeg c d z.1 z.2.2}
      have hopen : IsOpen V := by
        unfold V atSeg
        apply isOpen_ne_fun <;> fun_prop
      have sub : ({p} : Set (ℕ → Pt)) ×ˢ (U ×ˢ U) ⊆ V := by
        rintro ⟨q, r, s⟩ ⟨hq, ⟨hr, hr'⟩, ⟨hs', hs''⟩⟩ e
        change q = p at hq
        subst q
        change atSeg a b p r = atSeg c d p s at e
        exact hs a ha b hb c hc d hd h₁ h₂ h₃ h₄ h₅ h₆
          ⟨atSeg a b p r, ⟨r, hr, hr', rfl, rfl⟩, by rw [e]; exact ⟨s, hs', hs'', rfl, rfl⟩⟩
      obtain ⟨W, _, hw, _, hp, hu, H⟩ := generalized_tube_lemma isCompact_singleton
        (isCompact_Icc.prod isCompact_Icc) hopen sub
      filter_upwards [hw.eventually_mem (hp (Set.mem_singleton _))] with q hq
      rintro _ _ _ _ _ _ ⟨z, ⟨r, hr, hr', hr₁, hr₂⟩, s, hs₁, hs₂, hs₃, hs₄⟩
      apply H (a := (q, r, s)) ⟨hq, hu ⟨⟨hr, hr'⟩, hs₁, hs₂⟩⟩
      exact Prod.ext (hr₁.symm.trans hs₃) (hr₂.symm.trans hs₄)
    · exact Eventually.of_forall fun _ ha hb hc hd he' hf' =>
        (he ⟨ha, hb, hc, hd, he', hf'⟩).elim
  exact generic_dense.inter_nhds_nonempty (ef.and es)

private def rim (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private lemma inside_left {p : ℕ → Pt} {S : Finset ℕ} (hf : framed p S) (hg : Generic p)
    {a b : ℕ} (ha : a ∈ S) (ha' : 3 ≤ a) (hne : a ≠ b) :
    ∃ c < 3, 0 < area (p a) (p b) (p c) := by
  obtain ⟨h₁, h₂, h₃⟩ := hf.2 a ha ha'
  by_contra! h
  have bad (i : ℕ) (hi : i < 3) (hbi : b ≠ i) := (h i hi).lt_of_ne
    (hg.general a b i hne hbi (by omega))
  have eq : area (p a) (p b) (p 0) * area (p 1) (p 2) (p a) +
      area (p a) (p b) (p 1) * area (p 2) (p 0) (p a) +
      area (p a) (p b) (p 2) * area (p 0) (p 1) (p a) = 0 := by
    simp only [area, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have h₀ := mul_nonpos_of_nonpos_of_nonneg (h 0 (by decide)) h₂.le
  have h₁' := mul_nonpos_of_nonpos_of_nonneg (h 1 (by decide)) h₃.le
  have h₂' := mul_nonpos_of_nonpos_of_nonneg (h 2 (by decide)) h₁.le
  by_cases hb : b = 0
  · linarith only [eq, h₀, h₂', mul_neg_of_neg_of_pos (bad 1 (by decide) (by omega)) h₃]
  · linarith only [eq, h₁', h₂', mul_neg_of_neg_of_pos (bad 0 (by decide) hb) h₂]

private lemma hull_side {p : ℕ → Pt} {S : Finset ℕ} (hf : framed p S) (hg : Generic p)
    (hS : ∀ i < 3, i ∈ S) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    (∃ c ∈ S, 0 < area (p a) (p b) (p c)) ↔ ¬rim b a := by
  constructor
  · rintro ⟨c, hc, he⟩ hr
    have h := hf.1
    have hd := hf.2 c hc
    have hn := sector_ne he
    rw [swap_area] at he
    rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      by_cases h' : 3 ≤ c
    all_goals first | (specialize hd h'; linarith) | (interval_cases c <;> grind [cycle_area])
  · intro hr
    by_cases h : 3 ≤ a
    · obtain ⟨c, hc, h'⟩ := inside_left hf hg ha h hne
      exact ⟨c, hS c hc, h'⟩
    by_cases k : 3 ≤ b
    · have hi := hf.2 b hb k
      interval_cases a
      · exact ⟨2, hS 2 (by decide), by rw [cycle_area]; exact hi.2.2⟩
      · exact ⟨0, hS 0 (by decide), by rw [cycle_area]; exact hi.1⟩
      · exact ⟨1, hS 1 (by decide), by rw [cycle_area]; exact hi.2.1⟩
    have h' : rim a b := by unfold rim at *; omega
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨2, hS 2 (by decide), hf.1⟩
    · exact ⟨0, hS 0 (by decide), by rw [cycle_area]; exact hf.1⟩
    · exact ⟨1, hS 1 (by decide), by rw [cycle_area, cycle_area]; exact hf.1⟩

private structure Mesh (S : Finset ℕ) (p : ℕ → Pt) (E : ℕ → ℕ → Prop) where
  tri : ℕ → ℕ → ℕ → Prop
  verts : ∀ {a b c}, tri a b c → a ∈ S
  pos : ∀ {a b c}, tri a b c → 0 < area (p a) (p b) (p c)
  rot : ∀ {a b c}, tri a b c → tri b c a
  unique : ∀ {a b c d}, tri a b c → tri a b d → c = d
  back : ∀ {a b c}, tri a b c → rim a b ∨ ∃ d, tri b a d
  border : ∀ {a b}, rim a b → ∃ c, tri a b c
  contains : ∀ {a b}, a ∈ S → b ∈ S → 3 ≤ a → 3 ≤ b → E a b → ∃ c, tri a b c

open Cslib.Algorithms.Lean.Geometry (Straddles direction inter_nonempty_of_straddles)

private lemma triangulate {S : Finset ℕ} {p : ℕ → Pt} {E : ℕ → ℕ → Prop}
    (hs : ∀ a < 3, a ∈ S) (hf : framed p S) (hg : Generic p) (hd : separate p S E)
    (he : ∀ a b, E a b → a ≠ b ∧ E b a) : Nonempty (Mesh S p E) := by
  classical
  let v (i : Fin S.card) := (S.equivFin.symm i).val
  have hv : Function.Injective v := fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)
  have mem (i : Fin S.card) : v i ∈ S := (S.equivFin.symm i).property
  have onto (x : ℕ) (hx : x ∈ S) : ∃ i, v i = x := ⟨S.equivFin ⟨x, hx⟩, by simp [v]⟩
  obtain ⟨t, hgp, ho⟩ := grid_exists hv hg
  let I := meshInstance v p t
  let G : SimpleGraph (Fin S.card) := SimpleGraph.fromRel fun a b => E (v a) (v b)
  have adj (a b) : G.Adj a b ↔ E (v a) (v b) := by
    rw [show G = SimpleGraph.fromRel (fun a b => E (v a) (v b)) from rfl, SimpleGraph.fromRel_adj]
    exact ⟨fun h => h.2.elim id (fun e => (he _ _ e).2), fun h =>
      ⟨mt (congrArg v) (he _ _ h).1, Or.inl h⟩⟩
  have ht (a b c d) (h : Straddles (Orient (grid v p t) a b c) (Orient (grid v p t) a b d)) :
      Straddles (direction (p (v a)) (p (v b)) (p (v c)))
        (direction (p (v a)) (p (v b)) (p (v d))) := by
    have neg (u) : Orient (grid v p t) a b u < 0 ↔ area (p (v a)) (p (v b)) (p (v u)) < 0 := by
      have h' := ho a u b
      rw [orient_swap_bc (grid v p t) a b u, reverse_area (p (v a)) (p (v b)) (p (v u)),
        Left.neg_pos_iff, Left.neg_pos_iff] at h'
      exact h'
    simp only [Straddles, ho, neg] at h
    change Straddles (area (p (v a)) (p (v c)) (p (v b))) (area (p (v a)) (p (v d)) (p (v b)))
    rw [reverse_area _ (p (v b)) (p (v c)), reverse_area _ (p (v b)) (p (v d))]
    simp only [Straddles, Left.neg_pos_iff, Left.neg_neg_iff]
    exact h.symm
  have hG : SegmentsMeetAtEndpoints (pointSet I) G := by
    apply (segmentsMeetAtEndpoints_iff_not_crosses (i := I) hgp G).mpr
    intro a b c d hab hcd h
    obtain ⟨-, -, h₁, h₂, h₃, h₄⟩ := h.distinct
    apply hd _ (mem a) _ (mem b) _ (mem c) _ (mem d) ((adj a b).mp hab) ((adj c d).mp hcd)
      (hv.ne h₁) (hv.ne h₂) (hv.ne h₃) (hv.ne h₄)
    rw [segment_eq_segment, segment_eq_segment]
    exact inter_nonempty_of_straddles (ht c d a b h.1) (ht a b c d h.2)
  obtain ⟨T, hGT, hT⟩ :=
    (Set.toFinite {T | SegmentsMeetAtEndpoints (pointSet I) T}).exists_le_maximal (a := G) hG
  have hm : IsTriangulation I T := hT
  let tri (a b c : ℕ) := ∃ i j k, v i = a ∧ v j = b ∧ v k = c ∧
    EmptyTri (grid v p t) T i j k
  have pop (i j) (hij : i ≠ j) (hn : ¬rim (v j) (v i)) :
      ∃ k, 0 < Orient (grid v p t) i j k := by
    obtain ⟨c, hc, h⟩ := (hull_side hf hg hs (mem i) (mem j) (hv.ne hij)).mpr hn
    obtain ⟨k, rfl⟩ := onto c hc
    exact ⟨k, (ho _ _ _).mpr h⟩
  have get (i j) (hij : T.Adj i j) (hn : ¬rim (v j) (v i)) : ∃ c, tri (v i) (v j) c := by
    obtain ⟨k, h⟩ := exists_emptyTri_left (i := I) hgp hm hij (pop i j hij.ne hn)
    exact ⟨v k, i, j, k, rfl, rfl, rfl, h⟩
  refine ⟨tri, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨i, j, k, rfl, rfl, rfl, _⟩
    exact mem i
  · rintro _ _ _ ⟨i, j, k, rfl, rfl, rfl, h⟩
    exact (ho _ _ _).mp h.1
  · rintro _ _ _ ⟨i, j, k, rfl, rfl, rfl, h⟩
    exact ⟨j, k, i, rfl, rfl, rfl, h.cyclic⟩
  · rintro _ _ _ _ ⟨i, j, k, rfl, rfl, rfl, h⟩ ⟨i', j', k', e, f, rfl, h'⟩
    obtain rfl := hv e
    obtain rfl := hv f
    exact congrArg v (EmptyTri.unique_left (i := I) hgp hm.prop h h')
  · rintro _ _ _ ⟨i, j, k, rfl, rfl, rfl, h⟩
    exact or_iff_not_imp_left.mpr (get j i h.2.1.symm)
  · intro a b hr
    obtain ⟨i, rfl⟩ := onto a (hs a (by unfold rim at hr; omega))
    obtain ⟨j, rfl⟩ := onto b (hs b (by unfold rim at hr; omega))
    have ne : v i ≠ v j := by unfold rim at hr; omega
    apply get i j _ (by unfold rim at *; omega)
    by_contra hn
    obtain ⟨c, d, _, hc⟩ := ((isTriangulation_iff (i := I) hgp T).mp hm).2 i j
      (mt (congrArg v) ne) hn
    have hh (k) : ¬ 0 < Orient (grid v p t) j i k := fun h =>
      (hull_side hf hg hs (mem j) (mem i) ne.symm).mp ⟨v k, mem k, (ho _ _ _).mp h⟩ hr
    have hc' := hh c
    have hd' := hh d
    rw [orient_swap_ab (grid v p t) i j c] at hc'
    rw [orient_swap_ab (grid v p t) i j d] at hd'
    change Crosses (grid v p t) i j c d at hc
    rcases hc.2 with h | h <;> linarith
  · intro a b ha hb ha' hb' h
    obtain ⟨i, rfl⟩ := onto a ha
    obtain ⟨j, rfl⟩ := onto b hb
    exact get i j (hGT ((adj _ _).mpr h)) (by unfold rim; omega)

private def outside : List Arc := [(1, 0), (2, 1), (0, 2)]

private def darts (F : List Face) := arcs F ++ outside

private def paired (F : List Face) := (darts F).Nodup ∧ ∀ e ∈ darts F, e.swap ∈ darts F

private lemma paired_balance {F : List Face} (h : paired F) : Balanced F := by
  have H : (darts F).Perm ((darts F).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup h.1 (h.1.map Prod.swap_injective)).mpr
    intro e
    rw [List.mem_map]
    exact ⟨fun he => ⟨e.swap, h.2 e he, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact h.2 s hs⟩
  intro w hw
  let f (a : Arc) := w a.1 a.2
  have e := (H.map f).sum_eq
  have hz : ((darts F).map f).sum + ((darts F).map f).sum = 0 := by
    nth_rw 2 [e]
    rw [List.map_map, ← List.sum_map_add]
    have z : (fun a => f a + (f ∘ Prod.swap) a) = fun _ => 0 := by
      funext a
      change w a.1 a.2 + w a.2 a.1 = 0
      rw [hw a.1, add_neg_cancel]
    rw [z, List.sum_map_zero]
  have e₁ : ((arcs F).map f).sum = (F.map (around w)).sum := sum_arcs F w
  have e₂ : (outside.map f).sum = -around w (0, 1, 2) := by
    simp only [outside, f, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, around]
    linarith [hw 0 1, hw 1 2, hw 2 0]
  rw [darts, List.map_append, List.sum_append, e₁, e₂] at hz
  omega

namespace Mesh

variable {S : Finset ℕ} {p : ℕ → Pt} {E : ℕ → ℕ → Prop} (M : Mesh S p E)

open Classical in
private def faces : List Face :=
  ((S ×ˢ S ×ˢ S).filter fun t => M.tri t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.1 < t.2.2).toList

private lemma mem_faces {a b c : ℕ} : (a, b, c) ∈ M.faces ↔ M.tri a b c ∧ a < b ∧ a < c := by
  classical
  simp only [faces, Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
  exact ⟨And.right, fun h => ⟨⟨M.verts h.1, M.verts (M.rot h.1), M.verts (M.rot (M.rot h.1))⟩, h⟩⟩

private lemma positive : Positive p M.faces := by
  rintro ⟨a, b, c⟩ h
  exact M.pos (M.mem_faces.mp h).1

private lemma active_sub : active M.faces ⊆ S := by
  intro i hi
  obtain ⟨-, ⟨a, b, c⟩, ht, he⟩ := mem_active.mp hi
  have h := (M.mem_faces.mp ht).1
  simp only [usesLabel] at he
  rcases he with rfl | rfl | rfl
  exacts [M.verts h, M.verts (M.rot h), M.verts (M.rot (M.rot h))]

private def sides (t : Face) : List Arc := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

private lemma owner {t : Face} {a b : ℕ} (ht : t ∈ M.faces) (he : (a, b) ∈ sides t) :
    ∃ c, M.tri a b c ∧ cyclic a b c t := by
  obtain ⟨i, j, k⟩ := t
  have h := (M.mem_faces.mp ht).1
  simp only [sides, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, M.rot h, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, M.rot (M.rot h), Or.inr (Or.inl rfl)⟩

private lemma arc_iff (a b : ℕ) : (a, b) ∈ arcs M.faces ↔ ∃ c, M.tri a b c := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨c, hc, _⟩ := M.owner ht he
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨hab, hac, hbc⟩ := sector_ne (M.pos hc)
    by_cases h : a < b ∧ a < c
    · exact ⟨(a, b, c), M.mem_faces.mpr ⟨hc, h⟩, by simp⟩
    by_cases k : b < c ∧ b < a
    · exact ⟨(b, c, a), M.mem_faces.mpr ⟨M.rot hc, k⟩, by simp⟩
    exact ⟨(c, a, b), M.mem_faces.mpr ⟨M.rot (M.rot hc), by omega⟩, by simp⟩

private lemma nodup : (arcs M.faces).Nodup := by
  change (M.faces.flatMap sides).Nodup
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨a, b, c⟩ hm
    obtain ⟨hab, hac, hbc⟩ := sector_ne (M.pos (M.mem_faces.mp hm).1)
    simp [sides, hab, hac, hbc]
  · have h : M.faces.Nodup := by unfold faces; apply Finset.nodup_toList
    apply List.Pairwise.imp_of_mem _ h
    intro t u ht hu hne
    apply List.disjoint_left.mpr
    rintro ⟨a, b⟩ he hf
    obtain ⟨c, hc, e⟩ := M.owner ht he
    obtain ⟨d, hd, f⟩ := M.owner hu hf
    obtain rfl := M.unique hc hd
    have first (r : Face) (hr : r ∈ M.faces) : r.1 < r.2.1 ∧ r.1 < r.2.2 :=
      (M.mem_faces.mp hr).2
    have := first t ht
    have := first u hu
    apply hne
    grind [cyclic]

private lemma paired_faces (hs : ∀ a < 3, a ∈ S) (hf : framed p S) (hg : Generic p) :
    paired M.faces := by
  have out (a b : ℕ) : (a, b) ∈ outside ↔ rim b a := by simp [outside, rim]; tauto
  constructor
  · rw [darts, List.nodup_append]
    refine ⟨M.nodup, by decide, ?_⟩
    rintro ⟨a, b⟩ h _ ho rfl
    obtain ⟨c, h⟩ := (M.arc_iff _ _).mp h
    have hp := M.pos h
    exact (hull_side hf hg hs (M.verts h) (M.verts (M.rot h)) (sector_ne hp).1).mp
      ⟨c, M.verts (M.rot (M.rot h)), hp⟩ ((out _ _).mp ho)
  · rintro ⟨a, b⟩
    change (a, b) ∈ arcs M.faces ++ outside → (b, a) ∈ arcs M.faces ++ outside
    rw [List.mem_append, List.mem_append, out, out, M.arc_iff, M.arc_iff]
    rintro (⟨c, h⟩ | h)
    · exact (M.back h).symm
    · exact Or.inl (M.border h)

end Mesh

/-! ## From a support to a short trace -/

private def labels (rows : List (List ℕ)) : Finset ℕ :=
  {0, 1, 2} ∪ rows.flatten.toFinset.image (· + 3)

private lemma labels_card (rows : List (List ℕ)) :
    (labels rows).card ≤ 3 + rows.flatten.length := by
  apply le_trans (Finset.card_union_le _ _)
  exact Nat.add_le_add (by decide) (Finset.card_image_le.trans (List.toFinset_card_le _))

private lemma labels_bound {rows : List (List ℕ)} {a n : ℕ}
    (hw : WellFormed (n, rows)) (ha : a ∈ labels rows) : a < n + 3 := by
  simp only [labels, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, List.mem_toFinset, List.mem_flatten] at ha
  rcases ha with h | ⟨i, ⟨c, hc, hi⟩, rfl⟩
  · omega
  · exact Nat.add_lt_add_right ((hw c hc).2 i hi) _

private def required {n : ℕ} (G : SimpleGraph (Fin n)) (i j : ℕ) :=
  ∃ a b : Fin n, a.val + 3 = i ∧ b.val + 3 = j ∧ G.Adj a b

private lemma support_drawing {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsPlanar)
    (S : Finset ℕ) : ∃ p, framed p S ∧ separate p S (required G) := by
  obtain ⟨f, hf, hd⟩ : ∃ f : Fin n → Pt, Function.Injective f ∧
      ∀ a b c d, G.Adj a b → G.Adj c d → ({a, b} : Set (Fin n)) ≠ {c, d} →
        SimpleGraph.Segment (f a) (f b) ∩ SimpleGraph.Segment (f c) (f d) ⊆
          ({f a, f b} : Set Pt) ∩ {f c, f d} := by
    rcases hG with h | ⟨f, hf, _, hd⟩
    · exact ⟨fun a => (h ⟨a⟩).elim, fun a => (h ⟨a⟩).elim, fun a => (h ⟨a⟩).elim⟩
    · exact ⟨f, hf, fun a b c d => @hd a b c d⟩
  let g (i : ℕ) := if h : i < n then f ⟨i, h⟩ else (0, 0)
  obtain ⟨B, hB⟩ := (S.finite_toSet.image (fun i => |(g (i - 3)).1| + |(g (i - 3)).2|)).bddAbove
  let r := |B| + 1
  have hr : 0 < r := by unfold r; positivity
  let p (i : ℕ) : Pt := if i = 0 then (-r, -r) else if i = 1 then (3 * r, -r)
    else if i = 2 then (-r, 3 * r) else g (i - 3)
  have eq (i : ℕ) (hi : 3 ≤ i) : p i = g (i - 3) := by
    simp [p, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have ep (a : Fin n) : p (a.val + 3) = f a := by rw [eq _ (by omega)]; simp [g]
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · norm_num [p, area, cross]
    nlinarith [sq_pos_of_pos hr]
  · intro i hi hle
    have h : |(p i).1| + |(p i).2| < r := by
      rw [eq i hle]
      have h' : |(g (i - 3)).1| + |(g (i - 3)).2| ≤ B := hB ⟨i, hi, rfl⟩
      exact h'.trans_lt ((le_abs_self B).trans_lt (lt_add_one _))
    have hx : -r < (p i).1 := by linarith [neg_le_abs (p i).1, abs_nonneg (p i).2]
    have hy : -r < (p i).2 := by linarith [neg_le_abs (p i).2, abs_nonneg (p i).1]
    have hz : (p i).1 + (p i).2 < 2 * r := by linarith [le_abs_self (p i).1, le_abs_self (p i).2]
    generalize p i = q at hx hy hz ⊢
    norm_num [p, area, cross]
    constructor
    · nlinarith
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hz hr]
  · intro i _ j _ k _ l _ h e
    obtain ⟨a, b, rfl, rfl, hab⟩ := h
    obtain ⟨c, d, rfl, rfl, hcd⟩ := e
    intro hac had hbc hbd
    rw [ep, ep, ep, ep]
    rintro ⟨z, hz⟩
    have hn : ({a, b} : Set (Fin n)) ≠ {c, d} := by rw [Ne, Set.pair_eq_pair_iff]; grind
    have H := hd a b c d hab hcd hn hz
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at H
    grind [Function.Injective]

private def traceOK (F : List Face) (L : List Move) : Prop :=
  paired F ∧ (∀ s ∈ L, distinct s) ∧ ∀ t ∈ L.foldl contract F, cyclic 0 1 2 t

private lemma trace_planar {F : List Face} {L : List Move} (h : traceOK F L) (n : ℕ) :
    (support n F).IsPlanar := by
  obtain ⟨p, hg, hp⟩ := realize h.2.1 h.2.2
  exact planar (paired_balance h.1) hp hg n

private lemma trace_exists {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsPlanar)
    (rows : List (List ℕ)) :
    ∃ F L, traceOK F L ∧ F.length ≤ 2 * (labels rows).card + 1 ∧
      L.length ≤ (labels rows).card ∧ active F ⊆ labels rows ∧
      (∀ s ∈ L, fits (active F) s) ∧
      ∀ c ∈ rows, G.induce (hyperedgeSet n c) ≤ (support n F).induce (hyperedgeSet n c) := by
  let S := labels rows
  have hs : ∀ i < 3, i ∈ S := by intro i hi; interval_cases i <;> simp [S, labels]
  obtain ⟨p, hf, hd⟩ := support_drawing hG S
  obtain ⟨q, hg, hf, hd⟩ := generic_frame hf hd
  have he : ∀ i j, required G i j → i ≠ j ∧ required G j i := by
    rintro _ _ ⟨a, b, rfl, rfl, h⟩
    exact ⟨fun e => h.ne (Fin.ext (Nat.add_right_cancel e)), b, a, rfl, rfl, h.symm⟩
  obtain ⟨M⟩ := triangulate hs hf hg hd he
  have hpair := M.paired_faces hs hf hg
  have hb := paired_balance hpair
  obtain ⟨L, hL, h, hc⟩ := eliminate hg hf.1 M.faces M.positive hb
  have hm := Finset.card_le_card M.active_sub
  have hn := face_count M.positive hb hg hf.1
  refine ⟨M.faces, L, ⟨hpair, fun s hs => (h s hs).1, hc⟩, ?_, hL.trans hm, M.active_sub,
    fun s hs => (h s hs).2, ?_⟩
  · exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)
  intro c hc a b hab
  have hv (v : hyperedgeSet n c) : v.val.val + 3 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨c, hc, v.property⟩), rfl⟩)
  have h' : G.Adj a.val b.val := hab
  have H : required G (a.val.val + 3) (b.val.val + 3) := ⟨a.val, b.val, rfl, rfl, h'⟩
  exact ⟨h'.ne, (M.arc_iff _ _).mpr (M.contains (hv a) (hv b) (by omega) (by omega) H),
    (M.arc_iff _ _).mpr (M.contains (hv b) (hv a) (by omega) (by omega) (he _ _ H).2)⟩

/-! ## Certifying the induced connectivity of each row

A row table lists a rank for each vertex. A non-root entry must see a smaller-ranked
neighbor in that same table. Neither the input nor the check requires a row to be nodup.
-/

private abbrev Table := List (ℕ × ℕ)
private abbrev Cert := List Face × List Move × List Table
private abbrev Instance := HypergraphPlanarSupportInstance

private def rowOK (F : List Face) (c : List ℕ) (T : Table) : Prop :=
  ∃ r ∈ c, (∀ v ∈ c, ∃ z ∈ T, z.1 = v) ∧ ∀ z ∈ T, z.1 ∈ c ∧
    (z.1 = r ∨ ∃ y ∈ T, y.2 < z.2 ∧ y.1 ≠ z.1 ∧ joins F (z.1 + 3) (y.1 + 3))

private def accepts (i : Instance) (w : Cert) : Prop :=
  traceOK w.1 w.2.1 ∧ ∀ c ∈ i.2, (∀ v ∈ c, v < i.1) ∧ ∃ T ∈ w.2.2, rowOK w.1 c T

private lemma row_sound {n : ℕ} {c : List ℕ} {F : List Face} {T : Table}
    (hb : ∀ v ∈ c, v < n) (h : rowOK F c T) :
    ((support n F).induce (hyperedgeSet n c)).Connected := by
  obtain ⟨r, hr, hcov, hstep⟩ := h
  let H := (support n F).induce (hyperedgeSet n c)
  let root : hyperedgeSet n c := ⟨⟨r, hb r hr⟩, hr⟩
  have go (k : ℕ) (v : hyperedgeSet n c) (hv : (v.val.val, k) ∈ T) : H.Reachable v root := by
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases (hstep _ hv).2 with e | ⟨⟨u, d⟩, hu, hd, he, hj⟩
      · have e' : v = root := Subtype.ext (Fin.ext e)
        exact e' ▸ SimpleGraph.Reachable.refl v
      · have hm : u ∈ c := (hstep _ hu).1
        let y : hyperedgeSet n c := ⟨⟨u, hb u hm⟩, hm⟩
        have adj : H.Adj v y := ⟨fun h => he (congrArg Fin.val h.symm), hj⟩
        exact adj.reachable.trans (ih d hd y hu)
  have reach (v : hyperedgeSet n c) : H.Reachable v root := by
    obtain ⟨⟨u, k⟩, hu, e⟩ := hcov _ v.property
    change u = v.val.val at e
    subst u
    exact go k v hu
  exact { preconnected := fun v w => (reach v).trans (reach w).symm, nonempty := ⟨root⟩ }

private lemma row_complete {n : ℕ} {c : List ℕ} {F : List Face} (hb : ∀ v ∈ c, v < n)
    (h : ((support n F).induce (hyperedgeSet n c)).Connected) :
    ∃ T, rowOK F c T ∧ T.length ≤ c.length ∧ ∀ z ∈ T, z.1 < n ∧ z.2 < c.length := by
  classical
  let H := (support n F).induce (hyperedgeSet n c)
  let V := ↥(hyperedgeSet n c)
  let : Fintype V := Fintype.ofFinite _
  obtain ⟨r⟩ := h.nonempty
  let f (v : V) := (v.val.val, H.dist r v)
  let T := Finset.univ.toList.map f
  have mem (v : V) : f v ∈ T := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have card : Fintype.card V ≤ c.length := by
    let g (v : V) : c.toFinset := ⟨v.val.val, List.mem_toFinset.mpr v.property⟩
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (Fin.ext (congrArg Subtype.val he))
    exact (Fintype.card_le_of_injective g hg).trans (by
      rw [Fintype.card_coe]; exact c.toFinset_card_le)
  refine ⟨T, ⟨r.val.val, r.property, ?_, ?_⟩, by simpa [T] using card, ?_⟩
  · intro i hi
    let v : V := ⟨⟨i, hb i hi⟩, hi⟩
    exact ⟨f v, mem v, rfl⟩
  · intro z hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    refine ⟨v.property, ?_⟩
    by_cases hv : v = r
    · exact Or.inl (by subst v; rfl)
    obtain ⟨y, hy, he⟩ := SimpleGraph.exists_parent h hv
    have adj : (support n F).Adj v.val y.val := hy
    exact Or.inr ⟨f y, mem y, Nat.lt_of_succ_le he.le, fun e => adj.1 (Fin.ext e.symm), adj.2⟩
  · intro z hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨q, hq⟩ := h.exists_isPath r v
    exact ⟨v.val.isLt, (SimpleGraph.dist_le q).trans_lt (hq.length_lt.trans_le card)⟩

private lemma sound {i : Instance} {w : Cert} (h : accepts i w) :
    WellFormed i ∧ HypergraphPlanarSupportFeasible i := by
  refine ⟨?_, support i.1 w.1, trace_planar h.1 i.1, ?_⟩
  · intro c hc
    obtain ⟨hb, _, _, r, hr, _⟩ := h.2 c hc
    exact ⟨List.ne_nil_of_mem hr, hb⟩
  · intro c hc
    obtain ⟨hb, _, _, ht⟩ := h.2 c hc
    exact row_sound hb ht

private def short (n m : ℕ) (w : Cert) : Prop :=
  w.1.length ≤ 2 * (3 + m) + 1 ∧ w.2.1.length ≤ 3 + m ∧ w.2.2.length ≤ m ∧
  (∀ t ∈ w.1, t.1 < n + 3 ∧ t.2.1 < n + 3 ∧ t.2.2 < n + 3) ∧
  (∀ s ∈ w.2.1, s.1 < n + 3 ∧ s.2.1 < n + 3 ∧ s.2.2.1 < n + 3 ∧ s.2.2.2 < n + 3) ∧
  (∀ T ∈ w.2.2, T.length ≤ m ∧ ∀ z ∈ T, z.1 < n ∧ z.2 < m)

private lemma complete {n : ℕ} {rows : List (List ℕ)} (hw : WellFormed (n, rows))
    (hf : HypergraphPlanarSupportFeasible (n, rows)) :
    ∃ w, accepts (n, rows) w ∧ short n rows.flatten.length w := by
  classical
  obtain ⟨G, hG, hc⟩ := hf
  obtain ⟨F, L, ht, hF, hL, hsub, hfit, h⟩ := trace_exists hG rows
  have H (c : {c // c ∈ rows}) := row_complete (n := n) (c := c.val)
    (F := F) (hw c.val c.property).2 ((hc c.val c.property).mono (h c.val c.property))
  choose f h₁ h₂ h₃ using H
  have hlen : rows.length ≤ rows.flatten.length := by
    rw [List.length_flatten]
    have H := List.sum_le_sum (l := rows) (f := fun _ => 1) (g := List.length)
      (fun c hc => List.length_pos_iff.mpr (hw c hc).1)
    simpa [List.map_const', List.sum_replicate] using H
  have card := labels_card rows
  have bd (a : ℕ) (ha : a < 3 ∨ a ∈ active F) : a < n + 3 := by
    rcases ha with h | h
    · omega
    · exact labels_bound hw (hsub h)
  refine ⟨(F, L, rows.attach.map f), ⟨ht, fun c hc => ⟨(hw c hc).2, f ⟨c, hc⟩,
    List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, h₁ ⟨c, hc⟩⟩⟩, ?_⟩
  refine ⟨hF.trans (by omega), hL.trans card, by simpa using hlen, ?_, ?_, ?_⟩
  · intro t hm
    have e := active_covers F t hm
    exact ⟨bd _ (e _ (Or.inl rfl)), bd _ (e _ (Or.inr (Or.inl rfl))),
      bd _ (e _ (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨x, u, a, b⟩ hm
    obtain ⟨hx, hu, ha, hb⟩ := hfit _ hm
    exact ⟨bd _ (Or.inr hx), bd _ hu, bd _ ha, bd _ hb⟩
  · intro T hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    have le : c.val.length ≤ rows.flatten.length := by
      rw [List.length_flatten]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, c.property, rfl⟩)
    exact ⟨(h₂ c).trans le, fun z h => ⟨(h₃ c z h).1, (h₃ c z h).2.trans_le le⟩⟩

/-! ## Bounds in the bit encoding -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open Polynomial (X)

private lemma pair_bits {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (z : α × β) :
    (bitEncode z).length = 2 * (bitEncode z.1).length + 1 + (bitEncode z.2).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]

private lemma word_bounds {n m : ℕ} {rows : List (List ℕ)} {x : List Bool}
    (hx : bitDecode x = some (n, rows)) (hm : m = rows.flatten.length) :
    (n + 3).size ≤ x.length + 3 ∧ m ≤ x.length := by
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  have hn : n.size ≤ a.length + 1 := Option.some.inj ha ▸ size_decodeNat_le a
  have hs : rows.flatten.length ≤ b.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hb
  have hsize : (n + 3).size ≤ n.size + 2 := by
    rw [Nat.size_le, pow_add]
    have := Nat.lt_size_self n
    omega
  rw [List.length_append, length_delimit]
  omega

private def certificateBound : Polynomial ℕ := 200 * (X + 4) ^ 3

private lemma short_bound {n : ℕ} {rows : List (List ℕ)} {x : List Bool} {w : Cert}
    (hx : bitDecode x = some (n, rows)) (h : short n rows.flatten.length w) :
    (bitEncode w).length ≤ certificateBound.eval x.length := by
  obtain ⟨hn, hm⟩ := word_bounds hx rfl
  obtain ⟨hF, hL, hT, ht, hs, hd⟩ := h
  let B := x.length + 3
  have b {i : ℕ} (hi : i < n + 3) : i.size ≤ B := (Nat.size_le_size hi.le).trans hn
  have f : (bitEncode w.1).length ≤ (2 * B + 1) * (2 * (5 * B + 2) + 1) := by
    refine (length_encode_list_le w.1 (5 * B + 2) ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro t h
    obtain ⟨u, v, z⟩ := ht t h
    simp only [pair_bits, BinaryNatEncoding.length_bitEncode]
    have := b u
    have := b v
    have := b z
    omega
  have l : (bitEncode w.2.1).length ≤ B * (2 * (7 * B + 3) + 1) := by
    refine (length_encode_list_le w.2.1 (7 * B + 3) ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro s h
    obtain ⟨u, v, z, j⟩ := hs s h
    simp only [pair_bits, BinaryNatEncoding.length_bitEncode]
    have := b u
    have := b v
    have := b z
    have := b j
    omega
  have d : (bitEncode w.2.2).length ≤ B * (2 * (B * (2 * (3 * B + 1) + 1)) + 1) := by
    refine (length_encode_list_le w.2.2 (B * (2 * (3 * B + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro T h
    obtain ⟨ht, he⟩ := hd T h
    refine (length_encode_list_le T (3 * B + 1) ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro z hz
    obtain ⟨u, v⟩ := he z hz
    have h₁ := b (i := z.1) (by omega)
    have h₂ : z.2.size ≤ z.2 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [pair_bits, BinaryNatEncoding.length_bitEncode]
    omega
  rw [pair_bits w, pair_bits w.2]
  simp only [certificateBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  unfold B at f l d
  nlinarith only [f, l, d, Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
    Nat.zero_le (x.length ^ 3)]

private lemma member_size {α : Type} [BitstringEncoding α] {a : α} {L : List α} (h : a ∈ L) :
    (bitEncode a).length ≤ (bitEncode L).length := by
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp h
  rw [PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
    length_delimit]
  omega

private def narrow (B : ℕ) (F : List Face) :=
  ∀ t ∈ F, t.1.size ≤ B ∧ t.2.1.size ≤ B ∧ t.2.2.size ≤ B

private lemma contract_length (F : List Face) (s : Move) : (contract F s).length ≤ F.length := by
  classical
  induction F with
  | nil => exact le_rfl
  | cons t F ih =>
    simp only [contract, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

private lemma fold_bounds (B : ℕ) (F : List Face) (L : List Move) (hf : narrow B F)
    (hl : ∀ s ∈ L, s.2.1.size ≤ B) :
    narrow B (L.foldl contract F) ∧ (L.foldl contract F).length ≤ F.length := by
  induction L generalizing F with
  | nil => exact ⟨hf, le_rfl⟩
  | cons s L ih =>
    have h (a : ℕ) (ha : a.size ≤ B) : (project s.1 s.2.1 a).size ≤ B := by
      unfold project
      split
      · exact hl s (by simp)
      · exact ha
    have hg : narrow B (contract F s) := by
      intro t ht
      obtain ⟨r, hr, _, rfl⟩ := mem_contract.mp ht
      obtain ⟨h₁, h₂, h₃⟩ := hf r hr
      exact ⟨h _ h₁, h _ h₂, h _ h₃⟩
    obtain ⟨hn, hk⟩ := ih _ hg (fun i hi => hl i (by simp [hi]))
    exact ⟨hn, hk.trans (contract_length F s)⟩

private lemma fold_size (F : List Face) (L : List Move) :
    (bitEncode (L.foldl contract F)).length ≤
      (X * (10 * X + 5) : Polynomial ℕ).eval (bitEncode (F, L)).length := by
  let B := (bitEncode (F, L)).length
  have eq : B = 2 * (bitEncode F).length + 1 + (bitEncode L).length := pair_bits (F, L)
  have hf : narrow B F := by
    intro t ht
    have h := member_size ht
    simp only [pair_bits, BinaryNatEncoding.length_bitEncode] at h
    omega
  have hl : ∀ s ∈ L, s.2.1.size ≤ B := by
    intro s hs
    have h := member_size hs
    simp only [pair_bits, BinaryNatEncoding.length_bitEncode] at h
    omega
  have hlen := PolyRaw.length_le_encode_list F
  obtain ⟨hn, hk⟩ := fold_bounds B F L hf hl
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  change _ ≤ B * (10 * B + 5)
  refine (length_encode_list_le _ (5 * B + 2) ?_).trans (Nat.mul_le_mul (by omega) (by omega))
  intro t ht
  have := hn t ht
  simp only [pair_bits, BinaryNatEncoding.length_bitEncode]
  omega

/-! ## Polynomial-time verification

As in `AllOrNothingMemNP`, bounded quantification extends an environment by pairing it
with a list element. Here we work on canonical encodings with `PolyRaw`, then use the
polynomial-time decoder once on the pair of raw strings.
-/

open Classical in
private def test {A : Type} [BitstringEncoding A] (P : A → Prop) :=
  PolyRaw fun a => decide (P a)

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
  {P Q : A → Prop}

private lemma test_and (h : test P) (k : test Q) : test fun a => P a ∧ Q a := by
  apply (PolyRaw.boolOp Bool.and h k).congr
  intro a; apply Bool.eq_iff_iff.mpr; simp

private lemma test_or (h : test P) (k : test Q) : test fun a => P a ∨ Q a := by
  apply (PolyRaw.boolOp Bool.or h k).congr
  intro a; apply Bool.eq_iff_iff.mpr; simp

private lemma test_not (h : test P) : test fun a => ¬P a := by
  apply (PolyRaw.boolOp (fun b _ => !b) h h).congr
  intro a; simp

private lemma test_eq {f g : A → ℕ} (h : PolyRaw f) (k : PolyRaw g) : test fun a => f a = g a :=
  ((h.pair k).comp PolyRaw.natEq).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private lemma test_ne {f g : A → ℕ} (h : PolyRaw f) (k : PolyRaw g) : test fun a => f a ≠ g a :=
  test_not (test_eq h k)

private lemma test_lt {f g : A → ℕ} (h : PolyRaw f) (k : PolyRaw g) : test fun a => f a < g a :=
  ((h.pair k).comp PolyRaw.natLt).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private lemma test_arc {f g : A → Arc} (h : PolyRaw f) (k : PolyRaw g) :
    test fun a => f a = g a := by
  simp only [Prod.ext_iff]
  exact test_and (test_eq (h.comp PolyRaw.fst) (k.comp PolyRaw.fst))
    (test_eq (h.comp PolyRaw.snd) (k.comp PolyRaw.snd))

private lemma test_face {f g : A → Face} (h : PolyRaw f) (k : PolyRaw g) :
    test fun a => f a = g a := by
  simp only [Prod.ext_iff]
  exact test_and (test_eq (h.comp PolyRaw.fst) (k.comp PolyRaw.fst))
    (test_and (test_eq ((h.comp PolyRaw.snd).comp PolyRaw.fst)
      ((k.comp PolyRaw.snd).comp PolyRaw.fst)) (test_eq ((h.comp PolyRaw.snd).comp PolyRaw.snd)
      ((k.comp PolyRaw.snd).comp PolyRaw.snd)))

private lemma read_fst {f : A → B × C} (h : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  h.comp PolyRaw.fst

private lemma read_snd {f : A → B × C} (h : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  h.comp PolyRaw.snd

private lemma read_add {f : A → ℕ} (h : PolyRaw f) : PolyRaw fun a => f a + 3 :=
  ((h.comp PolyRaw.succ).comp PolyRaw.succ).comp PolyRaw.succ

open Classical in
private lemma read_ite {f g : A → B} (h : test P) (k : PolyRaw f) (l : PolyRaw g) :
    PolyRaw fun a => if P a then f a else g a :=
  (PolyRaw.ite h k l).congr fun _ => by simp

-- The Boolean fold follows `polyRaw_all` in `AlgebraicEquationsOverGF2MemNP`.
private lemma test_all {f : A → List B} {R : A → B → Prop} (h : PolyRaw f)
    (k : test fun q : A × B => R q.1 q.2) : test fun a => ∀ b ∈ f a, R a b := by
  classical
  have fold := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  let g (a : A) (b : B) := decide (R a b)
  have m := PolyRaw.listMap (f := g) h k
  apply ((PolyRaw.pair (PolyRaw.const true) m).comp fold).congr
  intro a
  have H (l : List B) (v : Bool) :
      (l.map (g a)).foldl (fun b c => b && c) v = (v && l.all (g a)) := by
    induction l generalizing v with
    | nil => simp
    | cons b l ih => simp [ih, Bool.and_assoc]
  rw [H]
  apply Bool.eq_iff_iff.mpr
  simp [g]

private lemma test_ex {f : A → List B} {R : A → B → Prop} (h : PolyRaw f)
    (k : test fun q : A × B => R q.1 q.2) : test fun a => ∃ b ∈ f a, R a b := by
  simpa only [not_forall, not_not, exists_prop] using
    (test_not (test_all (R := fun a b => ¬R a b) h (test_not k)))

private lemma test_mem {f : A → ℕ} {g : A → List ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    test fun a => f a ∈ g a := by
  simpa using test_ex (R := fun a b => b = f a) k (test_eq PolyRaw.snd (PolyRaw.fst.comp h))

private lemma test_has {f : A → Arc} {g : A → List Arc} (h : PolyRaw f) (k : PolyRaw g) :
    test fun a => f a ∈ g a := by
  simpa using test_ex (R := fun a b => b = f a) k (test_arc PolyRaw.snd (PolyRaw.fst.comp h))

private lemma test_nodup {f : A → List Arc} (h : PolyRaw f) : test fun a => (f a).Nodup := by
  obtain ⟨g, hg, he⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  have enc : PolyRaw fun l : List Arc => bitEncode l :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  apply ((h.comp enc).comp (PolyRaw.of_bits hg)).congr
  intro a
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using he _ _ (bitDecode_bitEncode (f a))

private lemma read_arcs {f : A → List Face} (h : PolyRaw f) : PolyRaw fun a => arcs (f a) := by
  have h₁ : PolyRaw fun q : A × Face => q.2.1 := read_fst PolyRaw.snd
  have h₂ : PolyRaw fun q : A × Face => q.2.2.1 := read_fst (read_snd PolyRaw.snd)
  have h₃ : PolyRaw fun q : A × Face => q.2.2.2 := read_snd (read_snd PolyRaw.snd)
  exact PolyRaw.listFlatMap (f := fun _ t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) h
    ((h₁.pair h₂).cons ((h₂.pair h₃).cons (h₃.pair h₁).singleton))

private lemma read_darts {f : A → List Face} (h : PolyRaw f) : PolyRaw fun a => darts (f a) :=
  (read_arcs h).append (PolyRaw.const outside)

private lemma test_paired {f : A → List Face} (h : PolyRaw f) : test fun a => paired (f a) := by
  have hd := read_darts h
  exact test_and (test_nodup hd) (test_all (R := fun a e => e.swap ∈ darts (f a)) hd
    (test_has ((read_snd PolyRaw.snd).pair (read_fst PolyRaw.snd)) (PolyRaw.fst.comp hd)))

private lemma read_project {x u i : A → ℕ} (hx : PolyRaw x) (hu : PolyRaw u) (hi : PolyRaw i) :
    PolyRaw fun a => project (x a) (u a) (i a) := by
  apply (PolyRaw.ite ((hi.pair hx).comp PolyRaw.natEq) hu hi).congr
  simp [project]

end

-- Apply only the matching constructors for decoding fields and scanning finite lists.
local macro "support_poly" : tactic => `(tactic| with_reducible
  repeat' first
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply read_fst | apply read_snd | apply read_add | apply read_arcs | apply read_project
    | apply PolyRaw.singleton
    | apply test_and | apply test_or | apply test_all | apply test_ex
    | apply test_eq | apply test_ne | apply test_lt | apply test_arc | apply test_face
    | apply test_mem | apply test_has | apply test_paired
    | apply PolyRaw.pair)

private lemma poly_step : PolyRaw fun q : List Face × Move => contract q.1 q.2 := by
  classical
  apply PolyRaw.listFlatMap (h := fun q : List Face × Move => q.1)
    (f := fun q t => if deleteFace q.2 t then [] else [imageFace (project q.2.1 q.2.2.1) t])
    PolyRaw.fst
  apply read_ite (P := fun p : (List Face × Move) × Face => deleteFace p.1.2 p.2)
  · simp only [deleteFace, cyclic]
    support_poly
  · exact PolyRaw.nil
  · unfold imageFace
    support_poly

private lemma poly_trace : test fun q : List Face × List Move => traceOK q.1 q.2 := by
  refine test_and (test_paired PolyRaw.fst) (test_and ?_ ?_)
  · simp only [distinct]
    support_poly
  · apply test_all (f := fun q : List Face × List Move => q.2.foldl contract q.1)
      (R := fun _ t => cyclic 0 1 2 t)
    · exact PolyRaw.foldl poly_step _ fold_size
    · unfold cyclic
      support_poly

private lemma poly_rows : test fun q : Instance × Cert => ∀ c ∈ q.1.2,
    (∀ v ∈ c, v < q.1.1) ∧ ∃ T ∈ q.2.2.2, rowOK q.2.1 c T := by
  unfold rowOK joins
  support_poly

private lemma poly_accepts : test fun q : Instance × Cert => accepts q.1 q.2 := by
  refine test_and ?_ poly_rows
  exact ((read_fst PolyRaw.snd).pair (read_fst (read_snd PolyRaw.snd))).comp
    (show PolyRaw _ from poly_trace)

private lemma dec_instance : PolyDecodable Instance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))

private lemma dec_cert : PolyDecodable Cert := by
  repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list

private lemma canon : PolyCanonical (Instance × Cert) := by
  repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list

open Classical in
private def verify (i : Instance) (w : Cert) : Bool := decide (accepts i w)

private def raw (x w : List Bool) : Bool :=
  (bitDecode (α := Instance × Cert) (delimit x ++ w)).elim false (fun q => verify q.1 q.2)

private lemma raw_eq {x w : List Bool} {i : Instance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = verify i c := by
  have e : (bitDecode (α := Instance × Cert) (delimit x ++ w)).isSome = true := by
    simp [decode_pair_isSome, hx, hw]
  obtain ⟨⟨j, d⟩, hd⟩ := Option.isSome_iff_exists.mp e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  have hj : i = j := by simpa [hx] using h₁
  have hc : c = d := by simpa [hw] using h₂
  simp [raw, hd, hj, hc]

private lemma poly_raw {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) :=
  (polyPack hx hw).comp (PolyRaw.decodeElim canon (polyDecodable_prod dec_instance dec_cert)
    (g := fun q : Instance × Cert => verify q.1 q.2) poly_accepts false)

/-- **PLANAR SUPPORT OF A HYPERGRAPH (PLANAR VENN DIAGRAM) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hypergraphPlanarSupport_mem_NP :
    hypergraphPlanarSupportDec ∈ Cslib.Complexity.NP := by
  classical
  apply DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ HypergraphPlanarSupportFeasible i)
    (check := verify) (R := raw) _ raw_eq dec_instance dec_cert poly_raw certificateBound
  · intro i w h
    exact sound (of_decide_eq_true h)
  · rintro x ⟨n, rows⟩ hx ⟨hw, hf⟩
    obtain ⟨w, h, hs⟩ := complete hw hf
    exact ⟨w, by simp [verify, h], short_bound hx hs⟩
  · intro x
    unfold hypergraphPlanarSupportDec
    cases bitDecode (α := Instance) x <;> simp

end

end MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport
