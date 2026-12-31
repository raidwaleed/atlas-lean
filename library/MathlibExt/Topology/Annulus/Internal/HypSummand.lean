/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.HypEmbedding
public import MathlibExt.Topology.Annulus.Internal.StripIdempotents
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Summands of hyperbolic modules near a wall

If nonsingular forms over `X` are stably hyperbolic and bounded idempotents over `X` are stably
trivial, then the image of a self-adjoint idempotent of a hyperbolic module near a wall in `X × ℝ`
is stably a hyperbolic module.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N] {δ : ℤ}

-- If all nonsingular forms over `X` are stably hyperbolic, then so are the nonsingular forms over a
-- strip of bounded height in `X × ℝ`.
private theorem triv_strip (hF : ∀ {M' : Type} [AddCommGroup M'] (A' : Geo X M') (θ : BHom A' A'),
    IsNonsing δ θ → Triv δ θ)
    {c : ℝ} (hc : 0 ≤ c) {A : Geo (X × ℝ) M} (hA : ∀ i, |(A.pos i).2| ≤ c) (θ : BHom A A)
    (hθ : IsNonsing δ θ) :
    ∃ (K₁ : Type) (_ : AddCommGroup K₁) (k₁ : Geo (X × ℝ) K₁) (K₂ : Type) (_ : AddCommGroup K₂)
      (k₂ : Geo (X × ℝ) K₂), (∀ i, (k₁.pos i).2 = 0) ∧ (∀ i, (k₂.pos i).2 = 0) ∧
        QIso δ (osum θ (hyp k₁)) (hyp k₂) := by
  have hpA := locallyFiniteFamily_fst_of_strip A.lf hA
  have hAA' : CoarseCompat (A := A) (B := A) (fun i => (A.pos i).1) fun i => (A.pos i).1 :=
    CoarseCompat.of_le fun i k => dist_fst_le' _ _
  have h1 : IsNonsing δ (θ.transport hpA hpA hAA') := by
    obtain ⟨ν, h2, h3⟩ := hθ
    exact ⟨ν.transport hpA hpA hAA', h2, h3⟩
  obtain ⟨K₁, _, k₁, K₂, _, k₂, U, V, h2, h3, χ, h4⟩ := hF _ _ h1
  have h0 : |(0 : ℝ)| ≤ c := by rw [abs_zero]; exact hc
  have hp₁ : LocallyFiniteFamily fun i => ((k₁.pos i, 0) : X × ℝ) :=
    locallyFiniteFamily_withZero k₁.lf
  have hp₂ : LocallyFiniteFamily fun i => ((k₂.pos i, 0) : X × ℝ) :=
    locallyFiniteFamily_withZero k₂.lf
  -- the positions
  let S := (A.withPos _ hpA).prod (k₁.prod k₁)
  let pS : S.ι → X × ℝ := Sum.elim A.pos (Sum.elim (fun i => (k₁.pos i, 0)) fun i => (k₁.pos i, 0))
  let pT : (k₂.prod k₂).ι → X × ℝ := Sum.elim (fun i => (k₂.pos i, 0)) fun i => (k₂.pos i, 0)
  have hS : ∀ x, S.pos x = (pS x).1 ∧ |(pS x).2| ≤ c := fun x => by
    rcases x with x | x | x
    · exact ⟨rfl, hA x⟩
    · exact ⟨rfl, h0⟩
    · exact ⟨rfl, h0⟩
  have hT : ∀ x, (k₂.prod k₂).pos x = (pT x).1 ∧ |(pT x).2| ≤ c := fun x => by
    rcases x with x | x
    · exact ⟨rfl, h0⟩
    · exact ⟨rfl, h0⟩
  have hpS : LocallyFiniteFamily pS := A.lf.sumElim (hp₁.sumElim hp₁)
  have hpT : LocallyFiniteFamily pT := hp₂.sumElim hp₂
  have hST : CoarseCompat (A := S) (B := k₂.prod k₂) pS pT := CoarseCompat.of_le (c := 2 * c)
      fun i k => by
    rw [(hS i).1, (hT k).1]
    exact dist_strip_le (x := (pS i).1) (x' := (pT k).1) (hS i).2 (hT k).2
  have hSS : CoarseCompat (A := S) (B := S) pS pS := CoarseCompat.of_le (c := 2 * c) fun i k => by
    rw [(hS i).1, (hS k).1]
    exact dist_strip_le (x := (pS i).1) (x' := (pS k).1) (hS i).2 (hS k).2
  exact ⟨K₁, _, k₁.withPos _ hp₁, K₂, _, k₂.withPos _ hp₂, fun i => rfl, fun i => rfl,
    U.transport hpS hpT hST, V.transport hpT hpS hST.symm, h2, h3, χ.transport hpS hpS hSS, h4⟩

/-- The map that forgets one pair of brackets. -/
private noncomputable def assocB {Y : Type} [PseudoMetricSpace Y] {M N L : Type} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup L]
    (A : Geo Y M) (B : Geo Y N) (C : Geo Y L) : BHom ((A.prod B).prod C) (A.prod (B.prod C)) :=
  BHom.blocks (BHom.fst A B) 0 ((BHom.inl B C).comp (BHom.snd A B)) (BHom.inr B C)

private theorem assocB_apply {Y : Type} [PseudoMetricSpace Y] {M N L : Type} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup L]
    {A : Geo Y M} {B : Geo Y N} {C : Geo Y L} (x : (M × N) × L) : assocB A B C x =
    (x.1.1, (x.1.2, x.2)) := by
  simp [assocB]

private theorem star_assocB_apply {Y : Type} [PseudoMetricSpace Y] {M N L : Type} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup L]
    {A : Geo Y M} {B : Geo Y N} {C : Geo Y L} (x : M × (N × L)) :
    (assocB A B C).star x = ((x.1, x.2.1), x.2.2) := by
  simp [assocB]

-- Summands near a wall are stably hyperbolic.
theorem exists_hyp_summand (hδ : δ * δ = 1)
    (hF : ∀ {M' : Type} [AddCommGroup M'] (A' : Geo X M') (θ : BHom A' A'), IsNonsing δ θ →
      Triv δ θ)
    (hI : IdempotentsStablyTrivial X ℤ) {c : ℝ} (hc : 0 ≤ c) {G : Geo (X × ℝ) N}
    (hG : ∀ i, |(G.pos i).2| ≤ c)
    (e : BHom (G.prod G) (G.prod G)) (he : ∀ x, e (e x) = e x)
    (heL : ∀ x, lam δ (hyp G) (e x) = e.star (lam δ (hyp G) x)) :
    ∃ (K : Type) (_ : AddCommGroup K) (k : Geo (X × ℝ) K) (L : Type) (_ : AddCommGroup L)
      (l : Geo (X × ℝ) L)
      (w : BHom ((G.prod G).prod (k.prod k)) (l.prod l))
      (w' : BHom (l.prod l) ((G.prod G).prod (k.prod k))),
      (∀ i, (k.pos i).2 = 0) ∧ (∀ i, (l.pos i).2 = 0) ∧ (∀ y, w (w' y) = y) ∧
      (∀ x, w' (w x) = (e x.1, x.2)) ∧
        QEq δ (hyp l) (pull w' (osum (hyp G) (hyp k))) := by
  have hGG : ∀ i, |((G.prod G).pos i).2| ≤ c := fun i => by rcases i with i | i <;> exact hG i
  obtain ⟨κ, q, hq, hq0, T, S, ι₀, ι₀', h01, h02, h03⟩ := exists_basis_idem_strip hI hc hGG e he
  let K₀ := Geo.ofPos q hq
  let iT := BHom.incl K₀ T
  let iT' := BHom.incl K₀ Tᶜ
  have ht1 : ∀ x, iT (iT.star x) + iT' (iT'.star x) = x := BHom.incl_add_incl (A := K₀) T
  have ht2 : ∀ x, iT.star (iT x) = x := BHom.star_incl_incl (A := K₀) T
  have ht3 : ∀ x, iT'.star (iT' x) = x := BHom.star_incl_incl (A := K₀) Tᶜ
  have ht4 : ∀ x, iT.star (iT' x) = 0 := BHom.star_incl_incl_compl (A := K₀) T
  have ht5 : ∀ x, iT'.star (iT x) = 0 := BHom.star_incl_compl_incl (A := K₀) T
  have h02' : ∀ x : (N × N) × (κ →₀ ℤ), (e x.1, iT (iT.star x.2)) = x → ι₀ (ι₀' x) = x := h02
  have h03' : ∀ a, (e (ι₀ a).1, iT (iT.star (ι₀ a).2)) = ι₀ a := h03
  -- the free module and its embedding
  let F := (((G.prod G).prod K₀).sub S).prod ((K₀.sub Tᶜ).prod K₀)
  let J : BHom F ((G.prod G).prod (K₀.prod K₀)) :=
    (BHom.inl _ _).comp ((BHom.fst (G.prod G) K₀).comp (ι₀.comp (BHom.fst _ _))) +
      (BHom.inr _ _).comp
        ((BHom.inl K₀ K₀).comp ((BHom.snd (G.prod G) K₀).comp (ι₀.comp (BHom.fst _ _)) +
        iT'.comp ((BHom.fst _ _).comp (BHom.snd _ _))) + (BHom.inr K₀ K₀).comp
          ((BHom.snd _ _).comp (BHom.snd _ _)))
  have hJ : ∀ y, J y = ((ι₀ y.1).1, ((ι₀ y.1).2 + iT' y.2.1, y.2.2)) := fun y => by simp [J]
  let J' : BHom ((G.prod G).prod (K₀.prod K₀)) F :=
    (BHom.inl _ _).comp (ι₀'.comp ((BHom.inl (G.prod G) K₀).comp (e.comp (BHom.fst _ _)) +
      (BHom.inr (G.prod G) K₀).comp (iT.comp (iT.star.comp ((BHom.fst _ _).comp (BHom.snd _ _))))))
        +
        (BHom.inr _ _).comp
          ((BHom.inl (K₀.sub Tᶜ) K₀).comp (iT'.star.comp ((BHom.fst _ _).comp (BHom.snd _ _))) +
          (BHom.inr (K₀.sub Tᶜ) K₀).comp ((BHom.snd _ _).comp (BHom.snd _ _)))
  have hJ' : ∀ x, J' x = (ι₀' (e x.1, iT (iT.star x.2.1)), (iT'.star x.2.1, x.2.2)) :=
    fun x => by simp [J']
  have hJJ' : ∀ x, J (J' x) = (e x.1, x.2) := fun x => by
    rw [hJ', hJ]
    simp only
    rw [h02' _ (by simp only [he, ht2])]
    simp only
    rw [ht1]
  have hJ'J : ∀ y, J' (J y) = y := fun y => by
    have h1 : iT (iT.star (ι₀ y.1).2) = (ι₀ y.1).2 := congrArg Prod.snd (h03' y.1)
    have h2 : iT'.star (ι₀ y.1).2 = 0 := by rw [← h1, ht5]
    rw [hJ, hJ']
    simp only [BHom.map_add, ht4, ht3, h2, add_zero, zero_add]
    rw [h03', h01]
  -- the form
  let Θ : BHom ((G.prod G).prod (K₀.prod K₀)) ((G.prod G).prod (K₀.prod K₀)) :=
    osum (hyp G) (hyp K₀)
  have hΘ : IsNonsing δ Θ := (isNonsing_hyp hδ G).osum (isNonsing_hyp hδ K₀)
  have hV : IsNonsing δ (pull J Θ) := hΘ.of_summand J J' hJ'J fun y => by
    have h1 : J.comp J' = osum e (BHom.id _) := BHom.ext fun x => by
      rw [BHom.comp_apply, hJJ', osum_apply]
      rfl
    have h2 : J'.star (J.star (lam δ Θ y)) = (J.comp J').star (lam δ Θ y) := rfl
    rw [h2, h1, hJJ', star_osum, lam_osum, osum_apply, osum_apply, osum_apply, heL]
    rfl
  have hq' : ∀ k, |(q k).2| ≤ c := fun k => by rw [hq0, abs_zero]; exact hc
  have hFpos : ∀ i, |(F.pos i).2| ≤ c := fun i => by
    rcases i with ⟨(i | i) | i, _⟩ | ⟨i, _⟩ | i
    · exact hG i
    · exact hG i
    · exact hq' i
    · exact hq' i
    · exact hq' i
  obtain ⟨K₁, _, k₁, K₂, _, k₂, hk₁, hk₂, W, W', hW1, hW2, hW3⟩ := triv_strip hF hc hFpos _ hV
  -- the rearrangement
  let ρ : BHom ((G.prod G).prod ((K₀.prod k₁).prod (K₀.prod k₁)))
      (((G.prod G).prod (K₀.prod K₀)).prod (k₁.prod k₁)) :=
    (assocB _ _ _).star.comp (BHom.blocks (BHom.id _) 0 0 (swap4 K₀ k₁ K₀ k₁))
  have hρ : ∀ x, ρ x = ((x.1, (x.2.1.1, x.2.2.1)), (x.2.1.2, x.2.2.2)) := fun x => by
    simp only [ρ, BHom.comp_apply, star_assocB_apply, BHom.blocks_apply, BHom.id_apply,
      BHom.zero_apply, add_zero, zero_add, swap4_apply]
  have hρ' : ∀ z, ρ.star z = (z.1.1, ((z.1.2.1, z.2.1), (z.1.2.2, z.2.2))) := fun z => by
    simp only [ρ, BHom.star_comp, BHom.star_star, BHom.comp_apply, assocB_apply, BHom.star_blocks,
      BHom.blocks_apply, BHom.star_id, BHom.id_apply, BHom.star_zero, BHom.zero_apply, add_zero,
      zero_add, star_swap4_apply]
  refine ⟨_, _, K₀.prod k₁, _, _, k₂, W.comp ((BHom.blocks J' 0 0 (BHom.id _)).comp ρ),
    ρ.star.comp ((BHom.blocks J 0 0 (BHom.id _)).comp W'), fun i => ?_, hk₂, fun y => ?_, fun x =>
      ?_, ?_⟩
  · rcases i with i | i
    · exact hq0 i
    · exact hk₁ i
  · have h1 : ∀ z, ρ (ρ.star z) = z := fun z => by rw [hρ', hρ]
    simp only [BHom.comp_apply, h1, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
      zero_add, hJ'J, Prod.mk.eta, hW1]
  · simp only [BHom.comp_apply, hW2, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
      zero_add, hJJ', hρ, hρ', Prod.mk.eta]
  · have h1 : pull ρ.star (osum (hyp G) (hyp (K₀.prod k₁))) = osum Θ (hyp k₁) :=
        BHom.ext fun z => by
      rw [pull_apply, hρ', osum_apply, hyp_apply, hyp_apply, BHom.star_star, hρ]
      simp only [Θ, osum_apply, hyp_apply]
      rfl
    have h2 := (hW3.pull W').symm
    rw [pull_pull, show W.comp W' = BHom.id _ from BHom.ext hW1, pull_id] at h2
    have h3 : pull (ρ.star.comp ((BHom.blocks J 0 0 (BHom.id _)).comp W'))
      (osum (hyp G) (hyp (K₀.prod k₁))) =
        pull W' (osum (pull J Θ) (hyp k₁)) := by
      rw [← pull_pull, h1, ← pull_pull, pull_osum, pull_id]
    rw [h3]
    exact h2

end MathlibExt.Topology.Annulus.Internal
