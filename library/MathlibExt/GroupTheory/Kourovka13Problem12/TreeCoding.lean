/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeTransport
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingRecovery
public import MathlibExt.GroupTheory.Kourovka13Problem12.TwoEnded
import Mathlib.Tactic.Group

/-!
# Finite patterns for systems of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open SimpleGraph MulAction Subgroup
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

namespace TreePattern

/- The patterns on fixed finite index sets with vertex groups and edge relations
ranging over finite sets form a finite set. -/
private theorem finite_patterns (I D : Type*) [Finite I] [Finite D] {L : Set (Subgroup G)}
    (hL : L.Finite) {F : Set G} (hF : F.Finite) :
    {P : TreePattern G I D | (∀ i, P.V i ∈ L) ∧ (∀ d, P.slide d ⊆ F ×ˢ F)}.Finite := by
  have : Finite L := hL.to_subtype
  have : Finite (𝒫 (F ×ˢ F)) := (hF.prod hF).powerset.to_subtype
  let f (x : (I → L) × (D → I) × (D → I) × (D → (𝒫 (F ×ˢ F)))) : TreePattern G I D :=
    ⟨fun i => (x.1 i).val, x.2.1, x.2.2.1, fun d => (x.2.2.2 d).val⟩
  refine (Set.finite_range f).subset ?_
  rintro p ⟨hp, hq⟩
  exact ⟨(fun i => ⟨_, hp i⟩, p.src, p.dst, fun d => ⟨_, hq d⟩), rfl⟩

/- A common finite window for finite subgroups of any group in the finite list of
hyperbolic vertex groups, allowing conjugation in the vertex group itself. -/
private theorem edge_window {L : Set (Subgroup G)} (hL : L.Finite)
    (hv : ∀ K ∈ L, Group.IsHyperbolic K) :
    ∃ F : Set G, F.Finite ∧ ∀ K ∈ L, ∀ J : Subgroup K, Finite J →
      ∃ a : G, a ∈ K ∧ ∀ b : J, a⁻¹ * (b.val.val * a) ∈ F := by
  have : Finite L := hL.to_subtype
  choose S hs hw using fun K : L => finite_conjugacy_window (hv _ K.property)
  refine ⟨⋃ K : L, K.val.subtype '' S K, Set.finite_iUnion (fun K => (hs K).image _), ?_⟩
  intro K hK J hJ
  obtain ⟨a, ha⟩ := hw ⟨K, hK⟩ J hJ 1
  exact ⟨a.val, a.property, fun b => Set.mem_iUnion.mpr ⟨⟨K, hK⟩, _, ha b, rfl⟩⟩

end TreePattern

namespace SplittingSystem

variable (S : SplittingSystem G)

private lemma choose_points {I : Type*} (e : I ≃ orbitRel.Quotient G S.Point)
    {L : Set (Subgroup G)} (hL : ∀ x : S.Point, ∃ g : G, stabilizer G (g • x) ∈ L) :
    ∃ q : I → S.Point, (∀ i, stabilizer G (q i) ∈ L) ∧
      (∀ x, ∃ i, ∃ g : G, x = g • q i) ∧
        ∀ i j (g h : G), g • q i = h • q j → i = j := by
  let π := Quotient.mk (orbitRel G S.Point)
  have hex (i : I) : ∃ x : S.Point, π x = e i ∧ stabilizer G x ∈ L := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e i)
    obtain ⟨g, hg⟩ := hL x
    exact ⟨g • x, (Quotient.sound ⟨g, rfl⟩ : π (g • x) = π x).trans hx, hg⟩
  choose q hq hs using hex
  refine ⟨q, hs, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := e.surjective (π x)
    obtain ⟨g, hg⟩ := Quotient.exact ((hq i).trans hi).symm
    exact ⟨i, g, hg.symm⟩
  intro i j g h he
  apply e.injective
  rw [← hq, ← hq]
  exact Quotient.sound ⟨g⁻¹ * h, by change (g⁻¹ * h) • q j = _; rw [mul_smul, ← he, inv_smul_smul]⟩

private lemma normalized_lift {L : Set (Subgroup G)} {F : Set G}
    (hw : ∀ K ∈ L, ∀ J : Subgroup K, Finite J →
      ∃ a : G, a ∈ K ∧ ∀ b : J, a⁻¹ * (b.val.val * a) ∈ F)
    (hp : S.Proper) (x y : S.Point) (hxy : S.graph.Adj x y) (q : S.Point)
    (hq : stabilizer G q ∈ L) (g : G) (hg : x = g • q) :
    ∃ r : G, x = r • q ∧ ∀ a : G, a • x = x → a • y = y → r⁻¹ * (a * r) ∈ F := by
  let K := stabilizer G q
  let J := (stabilizer G (g⁻¹ • y)).subgroupOf K
  have hadj : S.graph.Adj q (g⁻¹ • y) := by
    simpa only [hg, inv_smul_smul] using CerednikDrinfeld.Mumford.GraphAction.smul_adj g⁻¹ hxy
  have := S.edge_finite hp _ _ hadj
  have hJ : Finite J := Finite.of_injective
    (fun b : J => (⟨b.val.val, b.val.property, b.property⟩ :
      (stabilizer G q ⊓ stabilizer G (g⁻¹ • y) : Subgroup G)))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun z : (stabilizer G q ⊓ stabilizer G (g⁻¹ • y) : Subgroup G) => z.val) h)))
  obtain ⟨b, hb, h⟩ := hw K hq J hJ
  refine ⟨g * b, by rw [mul_smul, mem_stabilizer_iff.mp hb, hg], ?_⟩
  intro a ha hy
  have he : g⁻¹ * (a * g) ∈ K := by
    rw [show K = stabilizer G q from rfl, mem_stabilizer_iff, mul_smul, mul_smul, ← hg, ha,
      hg, inv_smul_smul]
  have ht : (⟨_, he⟩ : K) ∈ J := by
    change (g⁻¹ * (a * g)) • (g⁻¹ • y) = g⁻¹ • y
    rw [mul_smul, mul_smul, smul_inv_smul, hy]
  simpa only [mul_inv_rev, mul_assoc] using h ⟨_, ht⟩

private lemma normalize_slide (x y q r : S.Point) (a b : G) (F : Set G)
    (hx : x = a • q) (hy : y = b • r)
    (ha : ∀ h : G, h • x = x → h • y = y → a⁻¹ * (h * a) ∈ F)
    (hb : ∀ h : G, h • y = y → h • x = x → b⁻¹ * (h * b) ∈ F)
    (s t : G) (hs : s ∈ stabilizer G q) (ht : t ∈ stabilizer G r)
    (he : s * (a⁻¹ * b) = (a⁻¹ * b) * t) : s ∈ F ∧ t ∈ F := by
  have e : a * s * a⁻¹ = b * t * b⁻¹ := by
    calc _ = a * (s * (a⁻¹ * b)) * b⁻¹ := by group
      _ = _ := by rw [he]; group
  have hu : (a * s * a⁻¹) • x = x := by
    rw [hx, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hs]
  have hv : (b * t * b⁻¹) • y = y := by
    rw [hy, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp ht]
  constructor
  · simpa only [inv_mul_cancel_right, inv_mul_cancel_left] using ha _ hu (by rw [e]; exact hv)
  · simpa only [inv_mul_cancel_right, inv_mul_cancel_left] using hb _ hv (by rw [← e]; exact hu)

/- For fixed vertex and side orbit enumerations, vertex stabilizer representatives and
finite incidence windows give a chart whose edge relations lie inside the window. -/
private theorem chart_exists {I D : Type*} (e : I ≃ orbitRel.Quotient G S.Point)
    (d : D ≃ orbitRel.Quotient G S.sides) (hp : S.Proper) {L : Set (Subgroup G)} {F : Set G}
    (hL : ∀ x : S.Point, ∃ g : G, stabilizer G (g • x) ∈ L)
    (hw : ∀ K ∈ L, ∀ J : Subgroup K, Finite J →
      ∃ a : G, a ∈ K ∧ ∀ b : J, a⁻¹ * (b.val.val * a) ∈ F) :
    ∃ P : TreePattern G I D, (∀ i, P.V i ∈ L) ∧ (∀ k, P.slide k ⊆ F ×ˢ F) ∧
      Nonempty (P.Chart S.graph) := by
  obtain ⟨q, hq, hcov, hdis⟩ := S.choose_points e hL
  let side (k : D) := (d k).out
  have norm (x y : S.Point) (h : S.graph.Adj x y) : ∃ i, ∃ a : G,
      x = a • q i ∧ ∀ g : G, g • x = x → g • y = y → a⁻¹ * (g * a) ∈ F := by
    obtain ⟨i, g, hg⟩ := hcov x
    exact ⟨i, S.normalized_lift hw hp x y h _ (hq i) g hg⟩
  choose src a hx ha using fun k => norm _ _ (S.adjacent (side k))
  choose dst b hy hb using fun k => norm _ _ (S.adjacent (side k)).symm
  let t (k) := (a k)⁻¹ * b k
  let V (i) := stabilizer G (q i)
  let P : TreePattern G I D := ⟨V, src, dst, fun k =>
    {p | p.1 ∈ V (src k) ∧ p.2 ∈ V (dst k) ∧ p.1 * t k = t k * p.2}⟩
  have hs (k : D) (g : G) : g • q (src k) = S.tip ((g * (a k)⁻¹) • side k) := by
    rw [← smul_tip, hx, mul_smul, inv_smul_smul]
  have ht (k : D) (g : G) : (g * t k) • q (dst k) = S.mid ((g * (a k)⁻¹) • side k) := by
    rw [← smul_mid, hy, ← mul_smul, mul_assoc]
  refine ⟨P, hq, ?_, ⟨⟨q, t, hcov, hdis, fun _ => rfl, ?_, ?_, ?_, ?_, fun _ _ _ => Iff.rfl⟩⟩⟩
  · rintro k ⟨s, u⟩ ⟨hs', hu, he⟩
    exact S.normalize_slide _ _ _ _ _ _ _ (hx k) (hy k) (ha k) (hb k) s u hs' hu he
  · intro k g
    change S.graph.Adj (g • q (src k)) ((g * t k) • q (dst k))
    rw [hs, ht]; exact S.adjacent _
  · intro x y hxy
    obtain ⟨c, hc⟩ := hxy
    obtain ⟨k, hk⟩ := d.surjective (Quotient.mk (orbitRel G S.sides) c)
    obtain ⟨g, hg⟩ := Quotient.exact ((Quotient.out_eq (d k)).trans hk).symm
    have hgc : g • side k = c := hg
    refine ⟨k, g * a k, ?_⟩
    dsimp only [P]
    rw [hs, ht, mul_inv_cancel_right, hgc]
    exact hc
  · intro k l g h
    dsimp only [P]
    rw [hs, ht]
    exact S.tip_ne_mid _ _
  · intro k l g h h1 h2
    dsimp only [P] at h1 h2
    rw [hs, hs] at h1
    rw [ht, ht] at h2
    have he := S.side_unique h1 h2
    apply d.injective
    rw [← Quotient.out_eq (d k), ← Quotient.out_eq (d l)]
    exact Quotient.sound ⟨(g * (a k)⁻¹)⁻¹ * (h * (a l)⁻¹), by
      change _ • side l = side k
      rw [mul_smul, ← he, inv_smul_smul]⟩

attribute [local instance] normalConj

/- An edge of the subdivided tree separates the two different views of exactly one side. -/
theorem view_change {x y : S.Point} (h : S.graph.Adj x y) (a : S.sides) :
    ¬ (a ∈ x.view ↔ a ∈ y.view) ↔
      (x = S.tip a ∧ y = S.mid a) ∨ (y = S.tip a ∧ x = S.mid a) := by
  have aux (b : S.sides) : ¬ (a ∈ (S.tip b).view ↔ a ∈ (S.mid b).view) ↔ b = a := by
    by_cases h : b = a
    · subst b
      simp [S.self_mem_tip, S.self_notMem_mid]
    simp [S.tip_view, h, Ne.symm h]
  obtain ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [aux]
    exact ⟨fun e => Or.inl (by simp [e]), fun h => h.elim (fun h => S.side_unique h.1 h.2)
      (fun h => (S.tip_ne_mid b a h.2).elim)⟩
  rw [iff_comm (a := a ∈ (S.mid b).view), aux]
  exact ⟨fun e => Or.inr (by simp [e]), fun h => h.elim (fun h => (S.tip_ne_mid b a h.2).elim)
    (fun h => S.side_unique h.1 h.2)⟩

private lemma align_view (R : SplittingSystem G) (hd : S.Discrete)
    (f : S.Point → R.Point) (hi : Function.Injective f)
    (hf : ∀ x y, S.graph.Adj x y → R.graph.Adj (f x) (f y)) (a : S.sides) :
    ∃ b : R.sides, ∀ x, (a ∈ x.view ↔ b ∈ (f x).view) ↔ b ∈ (f (S.tip a)).view := by
  obtain ⟨b, hb⟩ := hf _ _ (S.adjacent a)
  refine ⟨b, fun x => ?_⟩
  have h := (reachable_iff_reflTransGen _ _).mp ((S.isTree hd).connected (S.tip a) x)
  induction h with
  | refl => simp [S.self_mem_tip]
  | @tail x y _ h ih =>
    have e : (¬ (a ∈ x.view ↔ a ∈ y.view)) ↔ ¬ (b ∈ (f x).view ↔ b ∈ (f y).view) := by
      rw [S.view_change h, R.view_change (hf _ _ h)]
      rcases hb with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [← hx, ← hy]; simp only [hi.eq_iff]
      rw [← hx, ← hy]; simp only [hi.eq_iff]; tauto
    tauto

/- Let the first of two systems with recovered sides be discrete. An injective graph map between
their trees which intertwines the actions through an automorphism carries each splitting of the
first system to one of the second. -/
private theorem maps_cells (R : SplittingSystem G) (hd : S.Discrete) (hr : S.Recovers)
    (hr' : R.Recovers)
    (φ : MulAut G) (f : S.Point → R.Point) (hi : Function.Injective f)
    (ha : ∀ (g : G) x, f (g • x) = φ g • f x)
    (hf : ∀ x y, S.graph.Adj x y → R.graph.Adj (f x) (f y)) :
    ∀ s ∈ S.cells, φ • s ∈ R.cells := by
  intro s hs
  obtain ⟨c, hc⟩ := s.exists_mem
  let a : S.sides := ⟨c, s, hs, hc⟩
  obtain ⟨b, h⟩ := S.align_view R hd f hi hf a
  obtain ⟨t, ht, hbt⟩ := b.property
  let x := S.tip a
  obtain ⟨h₁, e₁⟩ := hr x a
  obtain ⟨h₂, e₂⟩ := hr' (f x) b
  have eq (g : G) : (g ∈ (fun u => φ⁻¹ u) ⁻¹' S.traceSet x a ↔ g ∈ R.traceSet (f x) b) ↔
      b ∈ (f x).view := by
    change (a ∈ (φ⁻¹ g • x).view ↔ b ∈ (g • f x).view) ↔ b ∈ (f (S.tip a)).view
    simpa only [ha, MulAut.apply_inv_self] using h (φ⁻¹ g • x)
  have hm : φ • a.val ∈ t := by
    rw [← e₁, EndAlg.aut_smul_mk]
    by_cases he : b ∈ (f x).view
    · have e : (fun u => φ⁻¹ u) ⁻¹' S.traceSet x a = R.traceSet (f x) b :=
        Set.ext fun g => (eq g).mpr he
      rw [show EndAlg.mk _ (h₁.image φ) = EndAlg.mk _ h₂ by congr 1, e₂]
      exact hbt
    have e : (fun u => φ⁻¹ u) ⁻¹' S.traceSet x a = (R.traceSet (f x) b)ᶜ := by
      ext g
      rw [Set.mem_compl_iff]
      have := eq g
      tauto
    rw [show EndAlg.mk _ (h₁.image φ) = EndAlg.mk _ h₂.compl by congr 1,
      ← EndAlg.compl_mk (hA := h₂), e₂]
    exact FinSplitting.compl_mem hbt
  rw [FinSplitting.eq_of_mem (FinSplitting.aut_smul_mem hc) hm]
  exact ht

/- For a family of discrete systems with finite side stabilizers and recovered sides, with bounded
numbers of orbits and finitely many hyperbolic vertex stabilizers up to conjugacy, a single finite
set of splittings contains a translate of every system in the family. -/
theorem finite_models (A : Set (SplittingSystem G)) (N : ℕ) (L : Set (Subgroup G))
    (hL : L.Finite) (hh : ∀ K ∈ L, Group.IsHyperbolic K)
    (hA : ∀ S ∈ A, S.Discrete ∧ S.Proper ∧ S.Recovers ∧
      Nat.card (orbitRel.Quotient G S.Point) ≤ N ∧ Nat.card (orbitRel.Quotient G S.sides) ≤ N ∧
      ∀ x : S.Point, ∃ g : G, stabilizer G (g • x) ∈ L) :
    ∃ U : Set (FinSplitting G), U.Finite ∧ ∀ S ∈ A, ∃ p : Outer G, ∀ s ∈ S.cells, p • s ∈ U := by
  classical
  obtain ⟨F, hF, hw⟩ := TreePattern.edge_window hL hh
  let B := Fin (N + 1)
  let C (n m : B) := {P : TreePattern G (Fin n.val) (Fin m.val) |
    (∀ i, P.V i ∈ L) ∧ ∀ d, P.slide d ⊆ F ×ˢ F}
  have hC (n m : B) : Finite (C n m) := (TreePattern.finite_patterns _ _ hL hF).to_subtype
  let Code := Σ n : B, Σ m : B, C n m
  have hex (S : A) : ∃ c : Code, Nonempty (c.2.2.val.Chart S.val.graph) := by
    obtain ⟨-, hp, -, hn, hm, hv⟩ := hA S.val S.property
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (orbitRel.Quotient G S.val.Point)
    obtain ⟨m, ⟨d⟩⟩ := Finite.exists_equiv_fin (orbitRel.Quotient G S.val.sides)
    rw [Nat.card_congr e, Nat.card_fin] at hn
    rw [Nat.card_congr d, Nat.card_fin] at hm
    obtain ⟨P, hP, hf, hc⟩ := S.val.chart_exists e.symm d.symm hp hv hw
    exact ⟨⟨⟨n, by omega⟩, ⟨m, by omega⟩, P, hP, hf⟩, hc⟩
  choose code hc using hex
  have hf : (code '' Set.univ).Finite := Set.toFinite _
  obtain ⟨W, -, hW, he⟩ := hf.exists_subset_finite_image_eq (Set.Subset.refl _)
  refine ⟨⋃ R ∈ W, R.val.cells, hW.biUnion (fun R _ => R.val.finite), ?_⟩
  intro S hs
  let s : A := ⟨S, hs⟩
  obtain ⟨R, hR, eq⟩ := (show code s ∈ code '' W by rw [he]; exact ⟨s, Set.mem_univ _, rfl⟩)
  have hchart := hc R
  rw [eq] at hchart
  obtain ⟨hd, _, hr, _⟩ := hA S hs
  obtain ⟨hd', _, hr', _⟩ := hA R.val R.property
  obtain ⟨φ, f, hi, ha, ht⟩ := (hc s).some.transport hchart.some (S.isTree hd) (R.val.isTree hd')
  refine ⟨QuotientGroup.mk φ, fun t h => Set.mem_iUnion₂.mpr ⟨R, hR, ?_⟩⟩
  exact S.maps_cells R.val hd hr hr' φ f hi.injective ha ht t h

end SplittingSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
