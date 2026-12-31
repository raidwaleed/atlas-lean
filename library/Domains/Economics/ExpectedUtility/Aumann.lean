/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Expected utility respecting a possibly incomplete lottery preference

Use coordinate functions on the finite prize set for both the topology on distributions and
separation in a real vector space.

Source: R. J. Aumann, *Utility theory without the completeness axiom* (1962), Econometrica 30,
445 (not read; unverified).
-/

namespace MathlibExt.Economics.ExpectedUtility

open Set Filter Topology

variable {Z : Type*} [Fintype Z]

private def simplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {f : Z → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

local notation "S" => simplex Z

private theorem simplex_convex : Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

private def independent (R : (Z → ℝ) → (Z → ℝ) → Prop) :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ a b : ℝ, 0 < a → 0 ≤ b → a + b = 1 →
    (R p q ↔ R (a • p + b • r) (a • q + b • r))

private def coneOf (R : (Z → ℝ) → (Z → ℝ) → Prop) : Set (Z → ℝ) :=
  {v | ∃ p ∈ S, ∃ q ∈ S, R p q ∧ ∃ t : ℝ, 0 < t ∧ v = t • (p - q)}

variable {R : (Z → ℝ) → (Z → ℝ) → Prop}

private theorem recover (ind : independent R) {p q : Z → ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (h : p - q ∈ coneOf R) : R p q := by
  obtain ⟨r, hr, s, hs, hrs, t, ht, e⟩ := h
  let a := 1 / (1 + t)
  let b := t / (1 + t)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a + b = 1 := by unfold a b; field_simp
  have eq : a • p + b • s = a • q + b • r := by
    have h' : a • (p - q) = b • (r - s) := by
      rw [e, smul_smul, show a * t = b by unfold a b; ring]
    rw [smul_sub, smul_sub] at h'
    exact (sub_eq_sub_iff_add_eq_add.mp h').trans (add_comm _ _)
  apply (ind p hp q hq s hs a b ha hb.le hab).mpr
  rw [eq, add_comm (a • q), add_comm (a • q)]
  exact (ind r hr s hs q hq b a hb ha.le ((add_comm b a).trans hab)).mp hrs

private theorem convex_coneOf (ind : independent R)
    (tr : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, R p q → R q r → R p r) :
    Convex ℝ (coneOf R) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa [show b = 1 by simpa using hab] using hy
  rcases hb.eq_or_lt with h | hb
  · subst b
    simpa [show a = 1 by simpa using hab] using hx
  obtain ⟨p, hp, q, hq, pq, t, ht, rfl⟩ := hx
  obtain ⟨r, hr, s, hs, rs, u, hu, rfl⟩ := hy
  let v := a * t + b * u
  have hv : 0 < v := by unfold v; positivity
  let c := a * t / v
  let d := b * u / v
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : c + d = 1 := by unfold c d; rw [← add_div, div_self hv.ne']
  have mix := fun {l m} (hl : l ∈ S) (hm : m ∈ S) =>
    simplex_convex hl hm hc.le hd.le he
  refine ⟨_, mix hp hr, _, mix hq hs, tr _ (mix hp hr) _ (mix hq hr) _ (mix hq hs)
    ((ind p hp q hq r hr c d hc hd.le he).mp pq) ?_, v, hv, ?_⟩
  · rw [add_comm (c • q), add_comm (c • q)]
    exact (ind r hr s hs q hq d c hd hc.le ((add_comm d c).trans he)).mp rs
  · rw [add_sub_add_comm, ← smul_sub, ← smul_sub, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, show v * c = a * t by exact mul_div_cancel₀ _ hv.ne',
      show v * d = b * u by exact mul_div_cancel₀ _ hv.ne']

private theorem recover_closure (ind : independent R)
    (closed : IsClosed {z : (Z → ℝ) × (Z → ℝ) | z.1 ∈ S ∧ z.2 ∈ S ∧ R z.1 z.2})
    {p q : Z → ℝ} (hp : p ∈ S) (hq : q ∈ S) (h : p - q ∈ closure (coneOf R)) : R p q := by
  have : Nonempty Z := by
    by_contra! he
    have hz := hp.2
    simp at hz
  let r : Z → ℝ := fun _ => (Fintype.card Z : ℝ)⁻¹
  have pos (i : Z) : 0 < r i := by unfold r; positivity
  have hr : r ∈ S := by
    refine ⟨fun i => (pos i).le, ?_⟩
    simp [r, (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card Z : ℝ) ≠ 0)]
  let t : ℝ := 1 / 2
  have ht : 0 < t := by unfold t; norm_num
  have he : t + t = 1 := by unfold t; norm_num
  let y := t • q + t • r
  have hy : y ∈ S := simplex_convex hq hr ht.le ht.le he
  let F := fun v : Z → ℝ => y + t • v
  have eq : F (p - q) = t • p + t • r := by unfold F y; module
  have cont : Continuous F := by unfold F; fun_prop
  have ev : ∀ᶠ v in 𝓝 (p - q), ∀ i, 0 < F v i := by
    rw [eventually_all]
    intro i
    have hi : 0 < F (p - q) i := by
      rw [eq]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht.le (hp.1 i)) (mul_pos ht (pos i))
    exact ((continuous_apply i).comp cont).continuousAt.eventually (lt_mem_nhds hi)
  have freq : ∃ᶠ v in 𝓝 (p - q), F v ∈ S ∧ y ∈ S ∧ R (F v) y := by
    apply ((mem_closure_iff_frequently.mp h).and_eventually ev).mono
    rintro v ⟨⟨l, hl, m, hm, hrel, u, hu, rfl⟩, hv⟩
    have hh : F (u • (l - m)) ∈ S := by
      refine ⟨fun i => (hv i).le, ?_⟩
      simp only [F, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hl.2, hm.2, hy.2]
      ring
    refine ⟨hh, hy, recover ind hh hy ⟨l, hl, m, hm, hrel, t * u, mul_pos ht hu, ?_⟩⟩
    rw [← smul_smul, show F (u • (l - m)) = y + t • (u • (l - m)) from rfl, add_sub_cancel_left]
  have hc : Continuous (fun v => (F v, y)) := cont.prodMk continuous_const
  have out := closed.mem_of_frequently_of_tendsto (f := fun v => (F v, y)) freq hc.continuousAt
  apply (ind p hp q hq r hr t t ht ht.le he).mpr
  rw [← eq]
  exact out.2.2

private theorem supporting (ind : independent R)
    (tr : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, R p q → R q r → R p r)
    (closed : IsClosed {z : (Z → ℝ) × (Z → ℝ) | z.1 ∈ S ∧ z.2 ∈ S ∧ R z.1 z.2})
    (refl : ∀ p ∈ S, R p p) {p q : Z → ℝ} (hp : p ∈ S) (hq : q ∈ S) (hne : ¬ R q p) :
    ∃ f : (Z → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ coneOf R, 0 ≤ f v) ∧ 0 < f (p - q) := by
  obtain ⟨f, c, lt, h⟩ := geometric_hahn_banach_point_closed (convex_coneOf ind tr).closure
    isClosed_closure (fun hm => hne (recover_closure ind closed hq hp hm))
  have hz : (0 : Z → ℝ) ∈ coneOf R := ⟨p, hp, p, hp, refl p hp, 1, one_pos, by simp⟩
  have hc := h 0 (subset_closure hz)
  rw [map_zero] at hc
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · intro v hv
    change 0 ≤ f v
    by_contra! neg
    have mem : (c / f v) • v ∈ coneOf R := by
      obtain ⟨x, hx, y, hy, rel, t, ht, eq⟩ := hv
      refine ⟨x, hx, y, hy, rel, c / f v * t, mul_pos (div_pos_of_neg_of_neg hc neg) ht, ?_⟩
      rw [← smul_smul, ← eq]
    have absurd := h _ (subset_closure mem)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at absurd
    exact absurd.false
  · change 0 < f (p - q)
    rw [map_sub] at lt ⊢
    linarith

omit [Fintype Z] in
private theorem aggregate [Finite Z] (K : Set (Z → ℝ)) : ∃ g : (Z → ℝ) →ₗ[ℝ] ℝ,
    (∀ v ∈ K, 0 ≤ g v) ∧ ∀ v ∈ K, ∀ f : (Z → ℝ) →ₗ[ℝ] ℝ,
      (∀ w ∈ K, 0 ≤ f w) → 0 < f v → 0 < g v := by
  classical
  let : Fintype Z := Fintype.ofFinite Z
  let A := {f : (Z → ℝ) →ₗ[ℝ] ℝ | ∀ v ∈ K, 0 ≤ f v}
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) A).mp
    (IsNoetherian.noetherian _)
  refine ⟨∑ f ∈ s, f, ?_, ?_⟩
  · intro v hv
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun _ h => hs h v hv
  · intro v hv f hf pos
    rw [LinearMap.sum_apply]
    have nn : ∀ g ∈ s, 0 ≤ g v := fun _ hg => hs hg v hv
    refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun eq => pos.ne' ?_
    have zero := (Finset.sum_eq_zero_iff_of_nonneg nn).mp eq.symm
    have mem : f ∈ Submodule.span ℝ (s : Set ((Z → ℝ) →ₗ[ℝ] ℝ)) := by
      rw [← he]
      exact Submodule.subset_span hf
    clear hf pos
    induction mem using Submodule.span_induction with
    | mem g h => exact zero g h
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]

open Convexity

/-- **Aumann's one-way expected utility theorem.** On lotteries over a finite prize set let $R$
be reflexive, transitive and invariant in both directions under mixing with the same lottery
at any common positive weight on the original lotteries. Suppose the graph is closed in pairs
of probability vectors with their coordinate topology. Then some real prize values give
strictly larger expectation to the strictly preferred lottery in every strict comparison and
equal expectations to indifferent lotteries. No comparison is required for incomparable pairs.

Source: Aumann (1962), Econometrica 30, 445 (not read; unverified). -/
public theorem aumann_utility (P : StdSimplex ℝ Z → StdSimplex ℝ Z → Prop)
    (refl : ∀ p, P p p) (tr : ∀ p q r, P p q → P q r → P p r)
    (ind : SatisfiesIndependence P)
    (closed : IsClosed {z : (Z → ℝ) × (Z → ℝ) | ∃ p q, P p q ∧
      (⇑p.weights, ⇑q.weights) = z}) :
    ∃ u : Z → ℝ, ∀ p q, (StrictPref P p q → expectedUtility u q < expectedUtility u p) ∧
      (P p q ∧ P q p → expectedUtility u p = expectedUtility u q) := by
  classical
  let W := fun p : StdSimplex ℝ Z => ⇑p.weights
  have inj : Function.Injective W := fun _ _ h => StdSimplex.ext (Finsupp.ext (congrFun h))
  have range_eq : range W = S := by
    unfold W
    rw [StdSimplex.range_toFun_comp_weights]
    ext f
    simp [simplex]
  have mem (p) : W p ∈ S := range_eq ▸ (mem_range_self p : W p ∈ range W)
  let R := fun x y => ∃ p q, P p q ∧ (W p, W q) = (x, y)
  have iff (p q) : R (W p) (W q) ↔ P p q := by
    constructor
    · rintro ⟨a, b, h, e⟩
      obtain rfl := inj (Prod.mk.inj e).1
      obtain rfl := inj (Prod.mk.inj e).2
      exact h
    · exact fun h => ⟨p, q, h, rfl⟩
  have all (x) (h : x ∈ S) : ∃ p, W p = x := by
    rw [← range_eq] at h
    exact h
  have rf : ∀ p ∈ S, R p p := by
    intro p hp
    obtain ⟨a, rfl⟩ := all p hp
    exact (iff a a).mpr (refl a)
  have tc : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, R p q → R q r → R p r := by
    intro p hp q hq r hr
    obtain ⟨a, rfl⟩ := all p hp
    obtain ⟨b, rfl⟩ := all q hq
    obtain ⟨c, rfl⟩ := all r hr
    simp only [iff]
    exact tr a b c
  have ci : independent R := by
    intro p hp q hq r hr a b ha hb hab
    obtain ⟨i, rfl⟩ := all p hp
    obtain ⟨j, rfl⟩ := all q hq
    obtain ⟨k, rfl⟩ := all r hr
    have h1 : a ≤ 1 := by linarith
    have mix_eq (l) : a • W l + b • W k = W (mix a ha.le h1 l k) := by
      unfold W
      rw [mix_weights, show b = 1 - a by linarith]
      ext z
      simp
    rw [mix_eq, mix_eq, iff, iff]
    exact ind i j k a ha h1
  have cl : IsClosed {z : (Z → ℝ) × (Z → ℝ) | z.1 ∈ S ∧ z.2 ∈ S ∧ R z.1 z.2} := by
    convert closed using 1
    ext ⟨x, y⟩
    exact ⟨fun h => h.2.2, fun ⟨p, q, h, e⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨mem p, mem q, (iff p q).mpr h⟩⟩
  obtain ⟨g, nn, gt⟩ := aggregate (coneOf R)
  let u := fun z => g (Pi.single z 1)
  have eu (p) : expectedUtility u p = g (W p) := by
    have vec : W p = ∑ z, p.weights z • Pi.single z (1 : ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single (W p)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [vec, map_sum]
    simp only [expectedUtility, map_smul, smul_eq_mul, u]
  have diff (p q) (h : P p q) : W p - W q ∈ coneOf R :=
    ⟨_, mem p, _, mem q, (iff p q).mpr h, 1, one_pos, by simp⟩
  refine ⟨u, fun p q => ?_⟩
  rw [eu, eu]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨f, hf, pos⟩ := supporting ci tc cl rf (mem p) (mem q) (fun e => hn ((iff q p).mp e))
    exact sub_pos.mp (by rw [← map_sub]; exact gt _ (diff p q h) f hf pos)
  · rintro ⟨hp, hq⟩
    have a := nn _ (diff p q hp)
    have b := nn _ (diff q p hq)
    rw [map_sub] at a b
    exact le_antisymm (sub_nonneg.mp b) (sub_nonneg.mp a)

end MathlibExt.Economics.ExpectedUtility
