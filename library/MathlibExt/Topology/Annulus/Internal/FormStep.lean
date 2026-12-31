/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.BoundaryIso
public import MathlibExt.Topology.Annulus.Internal.StripIdempotents
public import MathlibExt.Topology.Annulus.Internal.GlueAug
/-!
# Forms over a product with the line

If every isometry of hyperbolic modules over `X` is reachable and bounded idempotents over `X` are
stably trivial, then every nonsingular form over `X × ℝ` is stably hyperbolic.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {M : Type} [AddCommGroup M]

private theorem repr_incl {A : Geo X M} (S : Set A.ι) (y : S →₀ ℤ) (k : A.ι) (hk : k ∉ S) :
    A.basis.repr (BHom.incl A S y) k = 0 := by
  have h1 : BHom.incl A S y = A.basis.repr.symm (Finsupp.mapDomain Subtype.val y) := by
    change Finsupp.linearCombination ℤ (fun i : S => A.basis i) y = _
    rw [Basis.repr_symm_apply, Finsupp.linearCombination_mapDomain]
    rfl
  rw [h1, LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hk)

-- The coupling of the two halves is supported near the wall.
private theorem coupling_near_wall {A : Geo (X × ℝ) M} (Λ : BHom A A) {d : ℝ}
    (hd : ∀ i k, A.basis.repr (Λ (A.basis i)) k ≠ 0 → dist (A.pos i) (A.pos k) ≤ d)
    (y : (({i | (A.pos i).2 < 0}ᶜ :
      Set A.ι)) →₀ ℤ) :
    BHom.incl (A.sub {i | (A.pos i).2 < 0}) {i | -d ≤ ((A.sub {i | (A.pos i).2 < 0}).pos i).2}
      ((BHom.incl (A.sub {i | (A.pos i).2 < 0})
        {i | -d ≤ ((A.sub {i | (A.pos i).2 < 0}).pos i).2}).star
        ((BHom.incl A {i | (A.pos i).2 < 0}).star (Λ (BHom.incl A {i | (A.pos i).2 < 0}ᶜ y)))) =
      (BHom.incl A {i | (A.pos i).2 < 0}).star (Λ (BHom.incl A {i | (A.pos i).2 < 0}ᶜ y)) := by
  let S : Set A.ι := {i | (A.pos i).2 < 0}
  let S' : Set (A.sub S).ι := {i | -d ≤ ((A.sub S).pos i).2}
  let z := (BHom.incl A S).star (Λ (BHom.incl A Sᶜ y))
  have h1 := BHom.incl_add_incl (A := A.sub S) S' z
  have h2 : (BHom.incl (A.sub S) S'ᶜ).star z = 0 := by
    ext i
    rw [BHom.star_incl_apply, Finsupp.zero_apply]
    change A.basis.repr (Λ (BHom.incl A Sᶜ y)) i.val.val = 0
    rw [Λ.repr_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ∈ Sᶜ
    · have h3 : A.basis.repr (Λ (A.basis k)) i.val.val = 0 := by
        by_contra h4
        have h5 := hd k _ h4
        have h6 : (A.pos i.val.val).2 < -d := by
          have := i.2
          simp only [S', Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at this
          exact this
        have h7 : 0 ≤ (A.pos k).2 := by simpa [S] using hk
        have h8 : |(A.pos k).2 - (A.pos i.val.val).2| ≤ d := by
          rw [← Real.dist_eq]
          exact (le_max_right _ _).trans h5
        have h9 := (abs_le.1 h8).2
        linarith
      rw [h3, zero_mul]
    · rw [repr_incl _ _ _ hk, mul_zero]
  rw [h2, BHom.map_zero, add_zero] at h1
  exact h1

-- Forms over a product with the line.
theorem triv_prod_real {ε : ℤ} (hε : ε * ε = 1)
    (hR : ∀ {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] (A' : Geo X M') (B' : Geo X N')
      (U' : HIso (-ε) A' B'), Reach U') (hI : IdempotentsStablyTrivial X ℤ) {A : Geo (X × ℝ) M}
        (θ : BHom A A)
    (hθ : IsNonsing ε θ) : Triv ε θ := by
  classical
  -- the propagation of the symmetrisation
  obtain ⟨d₀, hd₀⟩ := (lam ε θ).bdd
  let d := max d₀ 0
  have hd : ∀ i k, A.basis.repr (lam ε θ (A.basis i)) k ≠ 0 → dist (A.pos i) (A.pos k) ≤ d :=
      fun i k h =>
    (hd₀ i k h).trans (le_max_left _ _)
  have hd0 : 0 ≤ d := le_max_right _ _
  -- the two halves and the port near the wall
  let S : Set A.ι := {i | (A.pos i).2 < 0}
  let C := A.sub S
  let E := A.sub Sᶜ
  let α := pull (BHom.incl A S) θ
  let T := pull (BHom.incl A Sᶜ) θ
  let π₀ : BHom E C := (BHom.incl A S).star.comp ((lam ε θ).comp (BHom.incl A Sᶜ))
  let S' : Set C.ι := {i | -d ≤ (C.pos i).2}
  let B := C.sub S'
  let j := BHom.incl C S'
  let π : BHom E B := j.star.comp π₀
  have hjπ : j.comp π = π₀ := BHom.ext fun y => coupling_near_wall (lam ε θ) hd y
  have hglue : glue α j T π = glue α (BHom.id C) T π₀ := by
    have h1 : (BHom.id C).comp π₀ = π₀ := BHom.ext fun _ => rfl
    simp only [glue]
    rw [hjπ, h1]
  have hiso1 : QIso ε θ (glue α j T π) := by
    rw [hglue]
    exact QIso.glue_cut θ S
  obtain ⟨ν, hν1, hν2⟩ := hiso1.symm.isNonsing hε hθ
  -- the positions of the port
  have hB : ∀ i, |(B.pos i).2| ≤ d := fun i => by
    have h1 : (A.pos i.val.val).2 < 0 := i.val.2
    have h2 : -d ≤ (A.pos i.val.val).2 := i.2
    exact abs_le.2 ⟨h2, by linarith⟩
  have hBB : ∀ i, |((B.prod B).pos i).2| ≤ d := fun i => by
    rcases i with i | i <;> exact hB i
  obtain ⟨κ, q, hq, hq0, Tset, S'', ι₀, ι₀', h01, h02, h03⟩ :=
    exists_basis_idem_strip hI hd0 hBB (bdryIdem ε j π ν) (bdryIdem_idem hν1 hν2)
  obtain ⟨U, hU⟩ := exists_hiso_boundary' hε hν1 hν2 q hq Tset S'' ι₀ ι₀' h01 h02 h03
  have hq' : ∀ k, |(q k).2| ≤ d := fun k => by rw [hq0, abs_zero]; exact hd0
  have hBK : ∀ i, |((B.prod (Geo.ofPos q hq)).pos i).2| ≤ d := fun i => by
    rcases i with i | i
    · exact hB i
    · exact hq' i
  have hA' : ∀ i, |(((((B.prod B).prod (Geo.ofPos q hq)).sub S'').prod
      ((Geo.ofPos q hq).sub Tsetᶜ)).pos i).2| ≤ d :=
    fun i => by
      rcases i with ⟨(i | i) | i, _⟩ | ⟨i, _⟩
      · exact hB i
      · exact hB i
      · exact hq' i
      · exact hq' i
  obtain ⟨P, _, D, T₂, π₂, hreal, hD0⟩ := reach_strip hR hd0 hA' hBK U
  -- the augmented forms
  let K' := Geo.ofPos q hq
  let ιT := BHom.incl K' Tset
  let α' := BHom.blocks α 0 0 (0 : BHom (K'.sub Tset) (K'.sub Tset))
  let j'' : BHom (B.prod K') (C.prod (K'.sub Tset)) := BHom.blocks j 0 0 ιT.star
  let T' := BHom.blocks T 0 0 (0 : BHom (K'.sub Tset) (K'.sub Tset))
  let π'' : BHom (E.prod (K'.sub Tset)) (B.prod K') := BHom.blocks π 0 0 ιT
  have haug : QIso ε (glue α' j'' T' π'') (osum (glue α j T π) (hyp (K'.sub Tset))) :=
    qiso_glue_aug α j T π ιT (BHom.star_incl_incl (A := K') Tset)
  have hn' : IsNonsing ε (glue α' j'' T' π'') :=
    haug.isNonsing hε (IsNonsing.osum (θ := glue α j T π) ⟨ν, hν1, hν2⟩ (isNonsing_hyp hε _))
  have hT : ∀ v ξ, lam ε T' v = π''.star ξ → (U.g (π'' v, ξ)).2 = 0 := fun v ξ h => by
    have h1 : lam ε T v.1 = π.star ξ.1 := by
      have := congrArg Prod.fst h
      simpa [T', π'', lam] using this
    have h2 : ιT.star ξ.2 = 0 := by
      have := congrArg Prod.snd h
      simpa [T', π'', lam] using this.symm
    have h3 := hU v.1 v.2 ξ.1 ξ.2 h1 h2
    have h4 : π'' v = (π v.1, ιT v.2) := by simp [π'']
    rw [h4]
    exact h3
  have hn₂ : IsNonsing ε (glue α' j'' T₂ π₂) := IsNonsing.glue hε hn' hT hreal
  -- the new form lies over the left half space
  have ht₂ : Triv ε (glue α' j'' T₂ π₂) := by
    refine Triv.of_halfSpace hε (s := -1) (c := 0) (Or.inr rfl) (fun i => ?_) hn₂
    rcases i with (i | i) | i
    · have h1 : (A.pos i.val).2 < 0 := i.2
      change 0 ≤ -1 * (A.pos i.val).2
      linarith
    · change 0 ≤ -1 * (q i.val).2
      rw [hq0]
      simp
    · change 0 ≤ -1 * (D.pos i).2
      rw [hD0]
      simp
  have ht₁ : Triv ε (glue α' j'' T' π'') := by
    refine Triv.of_glue_pair hε α' j'' T' π'' T₂ π₂ hn' hn₂ ht₂ (c := 0) fun i => ?_
    rcases i with (i | i) | i
    · have h1 : ¬ (A.pos i.val).2 < 0 := i.2
      change 0 ≤ (A.pos i.val).2
      linarith
    · change 0 ≤ (q i.val).2
      rw [hq0]
    · change 0 ≤ (D.pos i).2
      rw [hD0]
  exact Triv.of_iso hiso1 (Triv.of_iso haug.symm ht₁).of_osum_hyp

end MathlibExt.Topology.Annulus.Internal
