/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.FiberWeight
public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeCoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A uniform bound on compatible systems from a weighted tree bound
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph MulAction CerednikDrinfeld.Mumford

universe u

variable {G : Type u} [Group G]

/- A uniform upper bound on the weighted edge count minus the weighted vertex count
for cocompact actions without inversions and with finite edge stabilizers. -/
def TreeWeightBound (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∀ {X : Type u} [MulAction G X] {T : SimpleGraph X} [GraphAction G T], T.IsTree →
    (∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x) →
    ∀ [Finite (orbitRel.Quotient G X)] [Finite (orbitRel.Quotient G T.Dart)]
      [∀ d : T.Dart, Finite (stabilizer G d)], weight G T.Dart ≤ 2 * (n + weight G X)

namespace SplittingSystem

variable (S : SplittingSystem G)

private lemma flip_ne (a : S.sides) : S.flip a ≠ a := by
  intro h
  have he : a.valᶜ = a.val := congrArg Subtype.val h
  exact (S.isCut a).ne_bot (by simpa only [he, inf_idem] using inf_compl_eq_bot (a := a.val))

private lemma exactly_two (hd : S.Discrete) (a b : S.sides) (hab : a ≠ b)
    (he : S.tip b = S.tip a) (h : ∀ d, S.tip d = S.tip a → d = a ∨ d = b) (x : S.Point) :
    x = S.tip a ∨ (a ∈ x.view ↔ b ∉ x.view) := by
  have path := (reachable_iff_reflTransGen _ _).mp ((S.isTree hd).connected (S.tip a) x)
  induction path with
  | refl => exact Or.inl rfl
  | @tail y z _ hyz ih =>
    by_cases hz : z = S.tip a
    · exact Or.inl hz
    right
    by_cases hy : y = S.tip a
    · subst y
      obtain ⟨d, ⟨hd, rfl⟩ | ⟨_, hn⟩⟩ := hyz
      · rcases h d hd.symm with rfl | rfl
        · have hb := S.self_mem_tip b
          rw [he, S.tip_view] at hb
          simp [S.self_notMem_mid, hb.resolve_left (Ne.symm hab)]
        · have ha := S.self_mem_tip a
          rw [← he, S.tip_view] at ha
          simp [S.self_notMem_mid, ha.resolve_left hab]
      exact (S.tip_ne_mid _ _ hn).elim
    have keep (d : S.sides) (hd : S.tip d = S.tip a) : d ∈ y.view ↔ d ∈ z.view := by
      by_contra h'
      rcases (S.view_change hyz d).mp h' with h | h
      · exact hy (h.1.trans hd)
      exact hz (h.1.trans hd)
    rw [← keep a rfl, ← keep b he]
    exact ih.resolve_left hy

/- In a discrete system with finite side stabilizers and recovered sides, at least three different
sides have a given old vertex with finite stabilizer as their endpoint. -/
private theorem three_sides (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers) (a : S.sides)
    (hfin : Finite (stabilizer G (S.tip a))) :
    ∃ b c : S.sides, S.tip b = S.tip a ∧ S.tip c = S.tip a ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨z, ⟨b, ⟨h, rfl⟩ | ⟨_, h⟩⟩, hz⟩ := S.noLeaves hd hp hr (S.tip a) (S.mid a)
  · have hab : a ≠ b := fun he => hz (congrArg S.mid he.symm)
    by_contra! hn
    have htwo (d : S.sides) (hd' : S.tip d = S.tip a) : d = a ∨ d = b := by
      by_cases he : d = a
      · exact Or.inl he
      exact Or.inr (hn b d h.symm hd' hab (Ne.symm he)).symm
    obtain ⟨h₁, e₁⟩ := hr (S.tip a) a
    obtain ⟨h₂, e₂⟩ := hr (S.tip a) b
    have he : a.val = b.valᶜ := by
      rw [← e₁, ← e₂, EndAlg.compl_mk, EndAlg.mk_eq_mk]
      have hs : (stabilizer G (S.tip a) : Set G).Finite := Set.finite_coe_iff.mp hfin
      constructor
      · refine hs.subset fun g hg => mem_stabilizer_iff.mpr ?_
        exact (S.exactly_two hd a b hab h.symm htwo (g • S.tip a)).resolve_right
          (fun e => hg.2 (e.mp hg.1))
      · refine hs.subset fun g hg => mem_stabilizer_iff.mpr ?_
        exact (S.exactly_two hd a b hab h.symm htwo (g • S.tip a)).resolve_right
          (fun e => hg.2 (e.mpr hg.1))
    have eq : a = S.flip b := Subtype.ext he
    exact hab (S.side_unique h (by rw [eq, S.mid_flip]))
  exact (S.tip_ne_mid _ _ h).elim

/- A proper system has finite stabilizers for the action on its side subtype. -/
theorem finite_side_stab (hp : S.Proper) (a : S.sides) : Finite (stabilizer G a) := by
  have := hp a
  exact Finite.of_injective (fun g : stabilizer G a =>
    (⟨g.val, congrArg Subtype.val (mem_stabilizer_iff.mp g.property)⟩ : stabilizer G a.val))
    (fun _ _ he => Subtype.ext (congrArg (fun b : stabilizer G a.val => b.val) he))

private lemma points_weight (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers) :
    6 * weight G S.Point ≤ 5 * weight G S.sides := by
  classical
  let isTip (x : S.Point) := ∃ a, S.tip a = x
  let u (x) := if isTip x then 3 else 0
  let v (x) := if isTip x then 0 else 2
  have hstab := S.finite_side_stab hp
  have h₁ := weight_of_fibers (G := G) S.tip (fun g a => (S.smul_tip g a).symm) u (by
    intro x hfin
    by_cases h : isTip x
    · rw [show u x = 3 from ite_eq_left h]
      obtain ⟨a, rfl⟩ := h
      obtain ⟨b, c, hb, hc, hab, hac, hbc⟩ := S.three_sides hd hp hr a hfin
      refine ⟨![a, b, c], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] at hij ⊢
      · intro i; fin_cases i <;> simp [hb, hc]
    · rw [show u x = 0 from ite_eq_right h]
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)
  have h₂ := weight_of_fibers (G := G) S.mid (fun g a => (S.smul_mid g a).symm) v (by
    intro x _
    by_cases h : isTip x
    · rw [show v x = 0 from ite_eq_left h]
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · rw [show v x = 2 from ite_eq_right h]
      obtain ⟨a, ha | ha⟩ := S.cases_point x
      · exact (h ⟨a, ha.symm⟩).elim
      subst x
      refine ⟨![a, S.flip a], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [S.flip_ne, Ne.symm (S.flip_ne a)] at hij ⊢
      · intro i; fin_cases i <;> simp)
  let _ := Fintype.ofFinite (orbitRel.Quotient G S.Point)
  rw [finsum_eq_sum_of_fintype] at h₁ h₂
  let value (i : orbitRel.Quotient G S.Point) := (Nat.card (stabilizer G i.out) : ℝ)⁻¹
  have h : 6 * weight G S.Point =
      2 * (∑ i : orbitRel.Quotient G S.Point, (u i.out : ℝ) * value i) +
      3 * (∑ i : orbitRel.Quotient G S.Point, (v i.out : ℝ) * value i) := by
    rw [weight, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u v value
    split <;> norm_num <;> ring
  rw [h]
  unfold value
  linarith only [h₁, h₂]

private def sideDart (a : S.sides) : S.graph.Dart := ⟨(S.tip a, S.mid a), S.adjacent a⟩

private lemma dart_weight : weight G S.graph.Dart = 2 * weight G S.sides := by
  let f : S.sides ⊕ S.sides → S.graph.Dart := Sum.elim S.sideDart (fun a => (S.sideDart a).symm)
  have h : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) e <;> have ht := congrArg (fun d : S.graph.Dart => d.fst) e <;>
        have hm := congrArg (fun d : S.graph.Dart => d.snd) e
      · exact congrArg Sum.inl (S.side_unique ht hm)
      · exact (S.tip_ne_mid a b ht).elim
      · exact (S.tip_ne_mid a b hm).elim
      · exact congrArg Sum.inr (S.side_unique hm ht)
    · intro d
      obtain ⟨a, ⟨ht, hm⟩ | ⟨ht, hm⟩⟩ := d.adj
      · exact ⟨Sum.inl a, Dart.ext _ _ (Prod.ext ht.symm hm.symm)⟩
      · exact ⟨Sum.inr a, Dart.ext _ _ (Prod.ext hm.symm ht.symm)⟩
  rw [← weight_congr (G := G) (Equiv.ofBijective f h), weight_sum, two_mul]
  rintro g (a | a)
  · exact Dart.ext _ _ (Prod.ext (S.smul_tip g a).symm (S.smul_mid g a).symm)
  · exact Dart.ext _ _ (Prod.ext (S.smul_mid g a).symm (S.smul_tip g a).symm)

private lemma dart_orbits : Finite (orbitRel.Quotient G S.graph.Dart) := by
  let π := Quotient.mk (orbitRel G S.graph.Dart)
  let f (p : orbitRel.Quotient G S.sides × Bool) :=
    π (if p.2 then S.sideDart p.1.out else (S.sideDart p.1.out).symm)
  apply Finite.of_surjective f
  intro x
  obtain ⟨d, rfl⟩ := Quotient.exists_rep x
  obtain ⟨a, h⟩ := d.adj
  let i := Quotient.mk (orbitRel G S.sides) a
  obtain ⟨g, hg⟩ : ∃ g : G, g • a = i.out := Quotient.exact (Quotient.out_eq i)
  rcases h with ⟨ht, hm⟩ | ⟨ht, hm⟩
  · refine ⟨(i, true), Quotient.sound ⟨g, Dart.ext _ _ (Prod.ext ?_ ?_)⟩⟩
    · change g • d.fst = S.tip i.out
      rw [ht, S.smul_tip, hg]
    · change g • d.snd = S.mid i.out
      rw [hm, S.smul_mid, hg]
  · refine ⟨(i, false), Quotient.sound ⟨g, Dart.ext _ _ (Prod.ext ?_ ?_)⟩⟩
    · change g • d.fst = S.mid i.out
      rw [hm, S.smul_mid, hg]
    · change g • d.snd = S.tip i.out
      rw [ht, S.smul_tip, hg]

/- In a discrete system with finite side stabilizers and recovered sides, a bound on the weighted
trees of the group and one on the orders of its finite subgroups bound the number of side orbits. -/
theorem side_orbit_bound (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers)
    {n M : ℕ} (ht : TreeWeightBound G n) (hm : ∀ K : Subgroup G, Finite K → Nat.card K ≤ M) :
    Nat.card (orbitRel.Quotient G S.sides) ≤ 6 * n * M := by
  have := S.dart_orbits
  have hst (d : S.graph.Dart) : Finite (stabilizer G d) := by
    have := S.edge_finite hp d.fst d.snd d.adj
    have h : stabilizer G d ≤ stabilizer G d.fst ⊓ stabilizer G d.snd := by
      intro g hg
      have e := mem_stabilizer_iff.mp hg
      exact ⟨congrArg (fun d : S.graph.Dart => d.fst) e, congrArg (fun d : S.graph.Dart => d.snd) e⟩
    exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  have hb := ht (S.isTree hd) S.noInversions
  rw [S.dart_weight] at hb
  have hu := S.points_weight hd hp hr
  have hw : weight G S.sides ≤ 6 * (n : ℝ) := by linarith only [hb, hu]
  have hs := S.finite_side_stab hp
  let _ := Fintype.ofFinite (orbitRel.Quotient G S.sides)
  have hf : (Nat.card (orbitRel.Quotient G S.sides) : ℝ) ≤ weight G S.sides * M := by
    have he : (Nat.card (orbitRel.Quotient G S.sides) : ℝ) =
        ∑ _ : orbitRel.Quotient G S.sides, (1 : ℝ) := by simp [Nat.card_eq_fintype_card]
    rw [he, weight, finsum_eq_sum_of_fintype, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp' : 0 < (Nat.card (stabilizer G i.out) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [inv_mul_eq_div, le_div_iff₀ hp', one_mul]
    exact Nat.cast_le.mpr (hm _ (hs i.out))
  exact_mod_cast hf.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg M))

/- The number of point orbits in a subdivided splitting tree is at most twice
the number of side orbits. -/
theorem point_orbit_bound : Nat.card (orbitRel.Quotient G S.Point) ≤
    2 * Nat.card (orbitRel.Quotient G S.sides) := by
  let q := Quotient.mk (orbitRel G S.Point)
  let f : orbitRel.Quotient G S.sides ⊕ orbitRel.Quotient G S.sides → orbitRel.Quotient G S.Point :=
    Sum.elim (fun i => q (S.tip i.out)) (fun i => q (S.mid i.out))
  have h : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    obtain ⟨a, h⟩ := S.cases_point y
    let i := Quotient.mk (orbitRel G S.sides) a
    obtain ⟨g, hg⟩ : ∃ g : G, g • a = i.out := Quotient.exact (Quotient.out_eq i)
    rcases h with rfl | rfl
    · exact ⟨Sum.inl i, Quotient.sound ⟨g, (S.smul_tip g a).trans (congrArg S.tip hg)⟩⟩
    exact ⟨Sum.inr i, Quotient.sound ⟨g, (S.smul_mid g a).trans (congrArg S.mid hg)⟩⟩
  simpa only [Nat.card_sum, two_mul] using Nat.card_le_card_of_surjective f h

/- Each splitting contributes at least one side orbit. -/
theorem cells_bound : S.cells.ncard ≤ Nat.card (orbitRel.Quotient G S.sides) := by
  choose a ha using fun s : S.cells => s.val.exists_mem
  let b (s : S.cells) : S.sides := ⟨a s, _, s.property, ha s⟩
  let f (s : S.cells) := Quotient.mk (orbitRel G S.sides) (b s)
  have hf : Function.Injective f := by
    intro s t he
    obtain ⟨g, hg⟩ : ∃ g : G, g • b t = b s := Quotient.exact he
    have h : g • a t = a s := congrArg Subtype.val hg
    exact Subtype.ext (FinSplitting.eq_of_mem (ha s) (h ▸ FinSplitting.smul_mem g (ha t)))
  exact Nat.card_le_card_of_injective f hf

/- No further splitting is compatible with every cell without already being a member. -/
def IsMaximal : Prop := ∀ t : FinSplitting G, (∀ s ∈ S.cells, FinSplitting.Compat t s) → t ∈ S.cells

/- Under the uniform size bound each splitting system extends to a maximal one. -/
theorem exists_maximal {N : ℕ} (hb : ∀ R : SplittingSystem G, R.cells.ncard ≤ N) :
    ∃ R : SplittingSystem G, S.cells ⊆ R.cells ∧ R.IsMaximal := by
  let M := {n : ℕ | ∃ R : SplittingSystem G, S.cells ⊆ R.cells ∧ R.cells.ncard = n}
  have hm : BddAbove M := ⟨N, by rintro _ ⟨R, -, rfl⟩; exact hb R⟩
  obtain ⟨R, hR, he⟩ := Nat.sSup_mem (show M.Nonempty from ⟨_, S, Set.Subset.rfl, rfl⟩) hm
  refine ⟨R, hR, ?_⟩
  intro t ht
  by_contra hn
  have hpair : (insert t R.cells).Pairwise FinSplitting.Compat := by
    rintro a (rfl | ha) b (rfl | hb) h
    · exact (h rfl).elim
    · exact ht b hb
    · exact (ht a ha).symm
    exact R.compat ha hb h
  let U : SplittingSystem G := ⟨insert t R.cells, R.finite.insert _, Set.insert_nonempty _ _, hpair⟩
  have hle : (insert t R.cells).ncard ≤ sSup M :=
    le_csSup hm ⟨U, hR.trans (Set.subset_insert _ _), rfl⟩
  rw [Set.ncard_insert_of_notMem hn R.finite, he] at hle
  omega

end SplittingSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
