/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.MatrixGeo
public import MathlibExt.Topology.Annulus.Internal.ReachPointMoves
/-!
# Bases of images of idempotents

If bounded idempotents are stably trivial, the image of a bounded idempotent together with a
coordinate subspace has a basis.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix MathlibExt.LinearAlgebra.BoundedMatrix.Internal

variable {X : Type} [PseudoMetricSpace X] {N K : Type} [AddCommGroup N] [AddCommGroup K]
  {H : Geo X N} {G : Geo X K}

-- The geometric module with a given family of positions.
@[nolint docBlame]
noncomputable abbrev Geo.ofPos {κ : Type} (q : κ → X) (hq : LocallyFiniteFamily q) :
    Geo X (κ →₀ ℤ) :=
  ⟨κ, Finsupp.basisSingleOne, q, hq⟩

private theorem BHom.mat_proj (S : Set H.ι) : (HIso.proj H S).mat = indicatorMatrix ℤ S := by
  classical
  ext i k
  change H.basis.repr (HIso.proj H S (H.basis k)) i = _
  rw [repr_proj, indicatorMatrix_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases h1 : i = k
  · subst h1
    simp
  · simp [h1, Ne.symm h1]

-- The coefficients of a vector of a product at the indices of the first factor.
theorem prod_repr_inl (x : N × K) (i : H.ι) : (H.prod G).basis.repr x (Sum.inl i) =
    H.basis.repr x.1 i :=
  Basis.prod_repr_inl _ _ _ _

-- The coefficients of a vector of a product at the indices of the second factor.
theorem prod_repr_inr (x : N × K) (i : G.ι) : (H.prod G).basis.repr x (Sum.inr i) =
    G.basis.repr x.2 i :=
  Basis.prod_repr_inr _ _ _ _

private theorem BHom.mat_blocks_diag (a : BHom H H) (d : BHom G G) :
    (BHom.blocks a 0 0 d).mat = Matrix.fromBlocks a.mat 0 0 d.mat := by
  ext (i | i) (k | k)
  · change (H.prod G).basis.repr (BHom.blocks a 0 0 d ((H.prod G).basis (Sum.inl k))) (Sum.inl i) =
      _
    rw [Geo.prod_basis_inl, BHom.blocks_apply, prod_repr_inl]
    simp [BHom.mat, Basis.toMatrix_apply]
  · change (H.prod G).basis.repr (BHom.blocks a 0 0 d ((H.prod G).basis (Sum.inr k))) (Sum.inl i) =
      _
    rw [Geo.prod_basis_inr, BHom.blocks_apply, prod_repr_inl]
    simp
  · change (H.prod G).basis.repr (BHom.blocks a 0 0 d ((H.prod G).basis (Sum.inl k))) (Sum.inr i) =
      _
    rw [Geo.prod_basis_inl, BHom.blocks_apply, prod_repr_inr]
    simp
  · change (H.prod G).basis.repr (BHom.blocks a 0 0 d ((H.prod G).basis (Sum.inr k))) (Sum.inr i) =
      _
    rw [Geo.prod_basis_inr, BHom.blocks_apply, prod_repr_inr]
    simp [BHom.mat, Basis.toMatrix_apply]

-- A basis of the image of a stabilised idempotent.
theorem exists_basis_idem (hX : IdempotentsStablyTrivial X ℤ) (e : BHom H H)
    (he : ∀ x, e (e x) = e x) :
    ∃ (κ : Type) (q : κ → X) (hq : LocallyFiniteFamily q) (T : Set κ) (S : Set (H.ι ⊕ κ))
      (ι₀ : BHom ((H.prod (Geo.ofPos q hq)).sub S) (H.prod (Geo.ofPos q hq)))
      (ι₀' : BHom (H.prod (Geo.ofPos q hq)) ((H.prod (Geo.ofPos q hq)).sub S)),
      (∀ a, ι₀' (ι₀ a) = a) ∧ (∀ x, (e x.1, HIso.proj (Geo.ofPos q hq) T x.2) = x → ι₀ (ι₀' x) = x)
      ∧
        ∀ a, (e (ι₀ a).1, HIso.proj (Geo.ofPos q hq) T (ι₀ a).2) = ι₀ a := by
  classical
  have hE : IsBoundedMatrix H.pos H.pos e.mat := e.isBoundedMatrix_mat
  have hEE : bmul e.mat e.mat = e.mat := by
    rw [← BHom.mat_comp]
    congr 1
    exact BHom.ext fun x => he x
  obtain ⟨κ, q, T, S, U, V, hq, hU, hV, hUV, hVU, hconj⟩ := hX H.ι H.pos e.mat H.lf hE hEE
  set Kq := Geo.ofPos q hq
  set G' := H.prod Kq
  have hU' : IsBoundedMatrix G'.pos G'.pos U := hU
  have hV' : IsBoundedMatrix G'.pos G'.pos V := hV
  let u := BHom.ofMat _ _ hU'
  let v := BHom.ofMat _ _ hV'
  have huv : u.comp v = BHom.id G' := BHom.ext_mat (by
    rw [BHom.mat_comp, BHom.mat_ofMat, BHom.mat_ofMat, BHom.mat_id]
    convert hUV)
  have hvu : v.comp u = BHom.id G' := BHom.ext_mat (by
    rw [BHom.mat_comp, BHom.mat_ofMat, BHom.mat_ofMat, BHom.mat_id]
    convert hVU)
  let P : BHom G' G' := BHom.blocks e 0 0 (HIso.proj Kq T)
  have hP : (u.comp P).comp v = HIso.proj G' S := BHom.ext_mat (by
    rw [BHom.mat_comp, BHom.mat_comp, BHom.mat_ofMat, BHom.mat_ofMat, BHom.mat_blocks_diag,
      BHom.mat_proj, BHom.mat_proj]
    convert hconj)
  have huv' : ∀ x, u (v x) = x := fun x => congrArg (fun F : BHom G' G' => F x) huv
  have hvu' : ∀ x, v (u x) = x := fun x => congrArg (fun F : BHom G' G' => F x) hvu
  have hPx : ∀ x, P x = v (HIso.proj G' S (u x)) := fun x => by
    have h1 := congrArg (fun F : BHom G' G' => F (u x)) hP
    simp only [BHom.comp_apply, hvu'] at h1
    rw [← h1, hvu']
  refine ⟨κ, q, hq, T, S, v.comp (BHom.incl G' S), (BHom.incl G' S).star.comp u, fun a =>
    ?_, fun x hx => ?_,
    fun a => ?_⟩
  · simp only [BHom.comp_apply, huv']
    exact BHom.star_incl_incl (A := G') S a
  · have hPa : ∀ y, P y = (e y.1, HIso.proj Kq T y.2) := fun y => by
      change BHom.blocks e 0 0 (HIso.proj Kq T) y = _
      rw [BHom.blocks_apply, BHom.zero_apply, BHom.zero_apply, add_zero, zero_add]
    have h1 : P x = x := by rw [hPa]; exact hx
    have h2 : v (HIso.proj G' S (u x)) = x := by rw [← hPx, h1]
    exact h2
  · have hPa : ∀ y, P y = (e y.1, HIso.proj Kq T y.2) := fun y => by
      change BHom.blocks e 0 0 (HIso.proj Kq T) y = _
      rw [BHom.blocks_apply, BHom.zero_apply, BHom.zero_apply, add_zero, zero_add]
    have h1 : P (v (BHom.incl G' S a)) = v (BHom.incl G' S a) := by
      rw [hPx, huv', HIso.proj_incl]
    rw [hPa] at h1
    exact h1

end MathlibExt.Topology.Annulus.Internal
