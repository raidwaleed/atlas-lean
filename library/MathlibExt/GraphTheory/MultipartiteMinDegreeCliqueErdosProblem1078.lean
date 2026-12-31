/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Haxell's degree condition for a transversal clique

We work in the graph of missing cross-part edges, where each vertex has degree at most half
of a part. To add a part to an independent partial transversal, let `X` be a set of candidate
vertices and `Y` the representatives adjacent to `X`. Choose a transversal with `Y` minimal
under inclusion, maintaining `|X| ≤ |Y|`. The parts of `Y` and the new part contain more
vertices than `X ∪ Y` can dominate. Add an undominated vertex to `X` and minimize again.
The old hits persist. If no new hit appears, the vertex either extends the transversal or
replaces a hit in its own part, contradicting the previous minimality. Thus `Y` must grow,
which is impossible for a state with the maximum number of hits.

## Reference

* P. E. Haxell, *A note on vertex list colouring*, Combinatorics, Probability and Computing
  10 (2001), 345–347.
-/

namespace MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted

open Finset SimpleGraph

/-- Haxell's theorem, the slack-free case of Erdős Problem 1078 (Bollobás, Erdős and Szemerédi): an
`r`-partite graph with `n ≥ 1` vertices in each part (vertex set `Fin r × Fin n`, no edges inside a
part) and minimum degree at least `(r - 3/2) n` contains a `K_r`. -/
@[expose] public def multipartiteMinDegreeClique : Prop :=
  ∀ r n : ℕ, 2 ≤ r → 0 < n → ∀ G : SimpleGraph (Fin r × Fin n),
    (∀ x y, G.Adj x y → x.1 ≠ y.1) →
    (∀ v, ((r : ℝ) - 3 / 2) * n ≤ (G.neighborSet v).ncard) →
    ¬ G.CliqueFree r

section Transversals

variable {I A : Type*}

private def reps (s : Finset I) (f : I → A) : Finset (I × A) :=
  s.map ⟨fun i => (i, f i), fun _ _ h => congrArg Prod.fst h⟩

private theorem mem_reps {s : Finset I} {f : I → A} {v : I × A} :
    v ∈ reps s f ↔ v.1 ∈ s ∧ f v.1 = v.2 := by
  constructor
  · rintro hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    exact ⟨hi,rfl⟩
  · rintro ⟨hi, hv⟩
    exact mem_map.mpr ⟨v.1, hi, Prod.ext rfl hv⟩

private def independent (G : SimpleGraph (I × A)) (s : Finset I) (f : I → A) : Prop :=
  ∀ u ∈ reps s f, ∀ v ∈ reps s f, ¬ G.Adj u v

private def near (G : SimpleGraph (I × A)) (X : Finset (I × A)) (v : I × A) : Prop :=
  ∃ x ∈ X, G.Adj x v

open Classical in
private noncomputable def hits (G : SimpleGraph (I × A)) (X : Finset (I × A)) (s : Finset I)
    (f : I → A) := (reps s f).filter (near G X)

-- Updating a single class introduces at most one new representative.
open Classical in
private theorem update_member (s : Finset I) (f : I → A) (x v : I × A)
    (hv : v ∈ reps s (Function.update f x.1 x.2)) :
    v = x ∨ (v ∈ reps s f ∧ v.1 ≠ x.1) := by
  obtain ⟨hi, he⟩ := mem_reps.mp hv
  by_cases hx : v.1 = x.1
  · left
    exact Prod.ext hx (by simpa [hx] using he.symm)
  · exact Or.inr ⟨mem_reps.mpr ⟨hi, by simpa [Function.update_of_ne hx] using he⟩, hx⟩

open Classical in
private theorem independent_insert {G : SimpleGraph (I × A)} {s : Finset I} {f : I → A}
    {x : I × A} (h : independent G s f) (hn : ¬ near G (reps s f) x) :
    independent G (insert x.1 s) (Function.update f x.1 x.2) := by
  classical
  have mem (v) (hv : v ∈ reps (insert x.1 s) (Function.update f x.1 x.2)) :
      v = x ∨ v ∈ reps s f := by
    rcases update_member _ _ _ _ hv with rfl | ⟨hm, he⟩
    · exact Or.inl rfl
    obtain ⟨hi, ha⟩ := mem_reps.mp hm
    exact Or.inr (mem_reps.mpr ⟨(mem_insert.mp hi).resolve_left he, ha⟩)
  intro a ha b hb hab
  have ha' := mem a ha
  have hb' := mem b hb
  rcases ha' with hax | ha' <;> rcases hb' with hbx | hb'
  · exact G.irrefl (hax ▸ hbx ▸ hab)
  · exact hn ⟨_, hb', hax ▸ hab.symm⟩
  · exact hn ⟨_, ha', hbx ▸ hab⟩
  · exact h _ ha' _ hb' hab

open Classical in
private theorem mem_hits {G : SimpleGraph (I × A)} {X : Finset (I × A)} {s : Finset I}
    {f : I → A} {v : I × A} : v ∈ hits G X s f ↔ v ∈ reps s f ∧ near G X v := mem_filter

open Classical in
private theorem swap_loses_hit {G : SimpleGraph (I × A)} {X : Finset (I × A)} {s : Finset I}
    {f : I → A} {x y : I × A} (hy : y ∈ hits G X s f) (hc : y.1 = x.1)
    (hfree : ¬ near G X x) :
    hits G X s (Function.update f x.1 x.2) ⊂ hits G X s f := by
  apply Finset.ssubset_iff_subset_ne.mpr
  have keep (u) (hu : u ∈ hits G X s (Function.update f x.1 x.2)) :
      u ∈ hits G X s f ∧ u.1 ≠ x.1 := by
    obtain ⟨hm, hn⟩ := mem_hits.mp hu
    obtain rfl | ⟨hum, hne⟩ := update_member s f x u hm
    · exact (hfree hn).elim
    exact ⟨mem_hits.mpr ⟨hum, hn⟩, hne⟩
  exact ⟨fun u hu => (keep u hu).1, fun h => (keep y (h.symm ▸ hy)).2 hc⟩

private theorem near_mono {G : SimpleGraph (I × A)} {X Z : Finset (I × A)} {v : I × A}
    (hs : X ⊆ Z) : near G X v → near G Z v := fun ⟨u, hu, h⟩ => ⟨u, hs hu, h⟩

open Classical in
/-- Enlarging the candidate set from `X` to a superset `Z` keeps every hit of `f` on `s`. -/
private theorem hits_mono {G : SimpleGraph (I × A)} {X Z : Finset (I × A)} (hs : X ⊆ Z)
    (s : Finset I) (f : I → A) : hits G X s f ⊆ hits G Z s f :=
  monotone_filter_right _ fun _ _ => near_mono hs

open Classical in
private theorem grow {G : SimpleGraph (I × A)} {s : Finset I} {root : I}
    (hno : ¬ ∃ f, independent G (insert root s) f) {X : Finset (I × A)} {f : I → A}
    (hm : MinimalFor (independent G s) (hits G X s) f) (x : I × A)
    (hc : x.1 = root ∨ ∃ y ∈ hits G X s f, y.1 = x.1)
    (hX : ¬ near G X x) (hY : ¬ near G (hits G X s f) x) :
    ∃ g, MinimalFor (independent G s) (hits G (insert x X) s) g ∧
      hits G X s f ⊂ hits G (insert x X) s g := by
  obtain ⟨g, ⟨hg, hsub⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g => independent G s g ∧ hits G (insert x X) s g ⊆ hits G (insert x X) s f)
    (hits G (insert x X) s) ⟨f, hm.1, Subset.rfl⟩
  -- Minimizing after inserting `x` can only shrink the old hits; their previous minimality
  -- forces equality, even though the partial transversal itself may change.
  have hle : hits G X s g ⊆ hits G X s f := fun v hv => mem_hits.mpr
    ⟨(mem_hits.mp (hsub (hits_mono (subset_insert ..) s g hv))).1, (mem_hits.mp hv).2⟩
  have hold := hle.antisymm (hm.2 hg hle)
  refine ⟨g, ⟨hg, fun a ha hag => hmin ⟨ha, hag.trans hsub⟩ hag⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨hold ▸ hits_mono (subset_insert ..) s g, fun heq => ?_⟩⟩
  have hn : ¬ near G (reps s g) x := by
    rintro ⟨v, hv, ha⟩
    exact hY ⟨v, heq ▸ mem_hits.mpr ⟨hv, x, mem_insert_self .., ha.symm⟩, ha⟩
  have hswap := independent_insert hg hn
  rcases hc with hr | ⟨y, hy, hcol⟩
  · exact hno ⟨_, hr ▸ hswap⟩
  · have hxs : x.1 ∈ s := hcol ▸ (mem_reps.mp (mem_hits.mp hy).1).1
    rw [insert_eq_of_mem hxs] at hswap
    have strict := swap_loses_hit (hold.symm ▸ hy) hcol hX
    exact strict.2 (hle.trans (hm.2 hswap (strict.subset.trans hle)))

open Classical in
private theorem escape [Fintype I] [Fintype A] [Nonempty A] (G : SimpleGraph (I × A))
    (hdeg : ∀ v, 2 * (G.neighborFinset v).card ≤ Fintype.card A)
    {s : Finset I} {root : I} (hr : root ∉ s) (X : Finset (I × A)) (f : I → A)
    (hsize : X.card ≤ (hits G X s f).card) :
    ∃ x : I × A, (x.1 = root ∨ ∃ y ∈ hits G X s f, y.1 = x.1) ∧
      ¬ near G X x ∧ ¬ near G (hits G X s f) x := by
  classical
  let Y := hits G X s f
  let C := insert root (Y.image Prod.fst)
  let D := X ∪ Y
  have hi : Set.InjOn Prod.fst (↑Y : Set (I × A)) := by
    intro u hu v hv huv
    have h₁ := (mem_reps.mp (mem_hits.mp hu).1).2
    have h₂ := (mem_reps.mp (mem_hits.mp hv).1).2
    exact Prod.ext huv (h₁.symm.trans ((congrArg f huv).trans h₂))
  have hrc : root ∉ Y.image Prod.fst := by
    rintro h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact hr (mem_reps.mp (mem_hits.mp hv).1).1
  have hC : C.card = Y.card + 1 := by rw [show C = insert root (Y.image Prod.fst) from rfl,
    card_insert_of_notMem hrc, card_image_of_injOn hi]
  have hD : D.card ≤ 2 * Y.card := (card_union_le ..).trans (by dsimp [Y]; omega)
  let T := C ×ˢ (univ : Finset A)
  let N := D.biUnion (fun v => G.neighborFinset v)
  have hlt : N.card < T.card := calc
    _ ≤ D.card * (Fintype.card A / 2) :=
      card_biUnion_le_card_mul _ _ _ fun v _ => by have := hdeg v; omega
    _ ≤ Y.card * (2 * (Fintype.card A / 2)) := by
      rw [← mul_assoc, mul_comm Y.card]
      exact Nat.mul_le_mul_right _ hD
    _ ≤ Y.card * Fintype.card A := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    _ < T.card := by simp [T, hC, Fintype.card_pos]
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hcol := (mem_product.mp hx).1
  have hfree : ¬ near G D x := by
    rintro ⟨v,hv,ha⟩
    exact hn (mem_biUnion.mpr ⟨v, hv, (G.mem_neighborFinset v x).mpr ha⟩)
  refine ⟨x, ?_, fun h => hfree (near_mono subset_union_left h),
    fun h => hfree (near_mono subset_union_right h)⟩
  exact (mem_insert.mp hcol).imp_right mem_image.mp

open Classical in
private theorem independent_transversal [Fintype I] [Fintype A] [Nonempty A]
    (G : SimpleGraph (I × A)) (hdeg : ∀ v, 2 * (G.neighborFinset v).card ≤ Fintype.card A)
    (s : Finset I) : ∃ f, independent G s f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary A, by simp [independent, reps]⟩
  | @insert root s hr ih =>
    by_contra hno
    let T := {p : Finset (I × A) × (I → A) |
      MinimalFor (independent G s) (hits G p.1 s) p.2 ∧ p.1.card ≤ (hits G p.1 s p.2).card}
    have hn : T.Nonempty :=
      have ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT _ (hits G ∅ s) ih
      ⟨(∅, g), hg, Nat.zero_le _⟩
    obtain ⟨⟨X, f⟩, ⟨hm, hxy⟩, hmax⟩ :=
      T.toFinite.exists_maximalFor (fun p => (hits G p.1 s p.2).card) T hn
    obtain ⟨x, hc, hX, hY⟩ := escape G hdeg hr X f hxy
    obtain ⟨g, hm', hlt⟩ := grow hno hm x hc hX hY
    have hcard := card_lt_card hlt
    exact hcard.not_ge (hmax (j := (insert x X, g))
      ⟨hm', (card_insert_le x X).trans ((Nat.succ_le_succ hxy).trans hcard)⟩ hcard.le)

end Transversals

private def missingAcross {r n : ℕ} (G : SimpleGraph (Fin r × Fin n)) :
    SimpleGraph (Fin r × Fin n) := (⊤ : SimpleGraph (Fin r)).comap Prod.fst \ G

open Classical in
private theorem cross_count {r n : ℕ} (G : SimpleGraph (Fin r × Fin n))
    (hg : ∀ u v, G.Adj u v → u.1 ≠ v.1) (u : Fin r × Fin n) :
    ((missingAcross G).neighborFinset u).card + (G.neighborSet u).ncard = (r - 1) * n := by
  classical
  have hM : (missingAcross G).neighborFinset u =
      ((univ.erase u.1) ×ˢ (univ : Finset (Fin n))) \ G.neighborFinset u := by
    ext v
    rw [mem_neighborFinset]
    simp [missingAcross, eq_comm]
  have hs : G.neighborFinset u ⊆ (univ.erase u.1) ×ˢ (univ : Finset (Fin n)) :=
    fun v hv => by simpa using (hg u v ((G.mem_neighborFinset u v).mp hv)).symm
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset, hM, card_sdiff_add_card_eq_card hs,
    card_product, card_erase_of_mem (mem_univ u.1)]
  simp

/-- Haxell's no-slack multipartite clique bound. In the complement across different parts,
all degrees are at most half a part; an independent transversal there is a clique here. -/
public theorem multipartiteMinDegreeClique_holds : multipartiteMinDegreeClique := by
  classical
  intro r n hr hn G hpart hmin
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hd (v : Fin r × Fin n) :
      2 * ((missingAcross G).neighborFinset v).card ≤ Fintype.card (Fin n) := by
    have hc := cross_count G hpart v
    have hc' : (((missingAcross G).neighborFinset v).card : ℝ) + (G.neighborSet v).ncard =
        ((r : ℝ) - 1) * n := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ r by omega)]
      exact_mod_cast hc
    rw [Fintype.card_fin]
    exact_mod_cast (show 2 * (((missingAcross G).neighborFinset v).card : ℝ) ≤ (n : ℝ) by
      linarith only [hc', hmin v])
  obtain ⟨f, hf⟩ := independent_transversal (missingAcross G) hd univ
  have hm (i : Fin r) : (i, f i) ∈ reps univ f := mem_reps.mpr ⟨mem_univ _,rfl⟩
  apply (not_cliqueFree_iff_top_isContained r).mpr
  refine ⟨⟨⟨fun i => (i, f i), ?_⟩, fun i j h => congrArg Prod.fst h⟩⟩
  intro i j hij
  by_contra h
  exact hf _ (hm i) _ (hm j) ⟨hij,h⟩

end MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted
