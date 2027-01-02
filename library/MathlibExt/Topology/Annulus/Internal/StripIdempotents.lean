/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.IdemBasis
public import MathlibExt.Topology.Annulus.Internal.GeoTransport
/-!
# Bases of idempotents in a strip

If bounded idempotents over `X` are stably trivial, the image of a bounded idempotent on a module
whose positions lie in a strip of `X × ℝ`, together with a coordinate subspace at height zero, has a
basis.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {N : Type} [AddCommGroup N]

-- Bases of idempotents in a strip.
theorem exists_basis_idem_strip (hX : IdempotentsStablyTrivial X ℤ) {c : ℝ} (hc : 0 ≤ c)
    {H : Geo (X × ℝ) N}
    (hH : ∀ i, |(H.pos i).2| ≤ c) (e : BHom H H) (he : ∀ x, e (e x) = e x) :
    ∃ (κ : Type) (q : κ → X × ℝ) (hq : LocallyFiniteFamily q) (_ : ∀ k, (q k).2 = 0) (T : Set κ)
      (S : Set (H.ι ⊕ κ)) (ι₀ : BHom ((H.prod (Geo.ofPos q hq)).sub S) (H.prod (Geo.ofPos q hq)))
      (ι₀' : BHom (H.prod (Geo.ofPos q hq)) ((H.prod (Geo.ofPos q hq)).sub S)),
      (∀ a, ι₀' (ι₀ a) = a) ∧ (∀ x, (e x.1, HIso.proj (Geo.ofPos q hq) T x.2) = x → ι₀ (ι₀' x) = x)
      ∧
        ∀ a, (e (ι₀ a).1, HIso.proj (Geo.ofPos q hq) T (ι₀ a).2) = ι₀ a := by
  have hpH := locallyFiniteFamily_fst_of_strip H.lf hH
  let eX := e.transport hpH hpH (CoarseCompat.of_le fun i k => dist_fst_le' _ _)
  obtain ⟨κ, q, hq, T, S₀, ι₀, ι₀', h1, h2, h3⟩ := exists_basis_idem hX eX he
  have hqY : LocallyFiniteFamily fun k => ((q k, 0) : X × ℝ) :=
    locallyFiniteFamily_withZero hq
  -- the positions of the enlarged module
  have h0 : |(0 : ℝ)| ≤ c := by rw [abs_zero]; exact hc
  have hcomp : ∀ x y : H.ι ⊕ κ, dist (Sum.elim H.pos (fun k => ((q k, 0) : X × ℝ)) x)
      (Sum.elim H.pos (fun k => ((q k, 0) : X × ℝ)) y) ≤
        dist (((H.withPos _ hpH).prod (Geo.ofPos q hq)).pos x)
          (((H.withPos _ hpH).prod (Geo.ofPos q hq)).pos y) + 2 * c := by
    intro x y
    rcases x with x | x <;> rcases y with y | y
    · exact dist_strip_le (hH x) (hH y)
    · exact dist_strip_le (x' := q y) (hH x) h0
    · exact dist_strip_le (x := q x) h0 (hH y)
    · exact dist_strip_le h0 h0
  have hCs : CoarseCompat (A := ((H.withPos _ hpH).prod (Geo.ofPos q hq)).sub S₀)
    (B := (H.withPos _ hpH).prod (Geo.ofPos q hq))
      (fun x : S₀ => Sum.elim H.pos (fun k => ((q k, 0) : X × ℝ)) x)
        (Sum.elim H.pos fun k => ((q k, 0) : X × ℝ)) := CoarseCompat.of_le fun x y => hcomp x y
  have hCs' : CoarseCompat (A := (H.withPos _ hpH).prod (Geo.ofPos q hq))
    (B := ((H.withPos _ hpH).prod (Geo.ofPos q hq)).sub S₀)
      (Sum.elim H.pos fun k => ((q k, 0) : X × ℝ))
        (fun x : S₀ => Sum.elim H.pos (fun k => ((q k, 0) : X × ℝ)) x) :=
          CoarseCompat.of_le fun x y => hcomp x y
  have hlf : LocallyFiniteFamily (Sum.elim H.pos fun k => ((q k, 0) : X × ℝ)) := H.lf.sumElim hqY
  have hlfS : LocallyFiniteFamily (fun x : S₀ => Sum.elim H.pos (fun k => ((q k, 0) : X × ℝ)) x) :=
    hlf.comp_injective Subtype.val_injective
  refine ⟨κ, fun k => ((q k, 0) : X × ℝ), hqY, fun k => rfl, T, S₀, ι₀.transport hlfS hlf hCs,
    ι₀'.transport hlf hlfS hCs', h1, h2, h3⟩

end MathlibExt.Topology.Annulus.Internal
