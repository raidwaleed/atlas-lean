/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineProfile

/-!
# Algebraic and geometric hypotheses on the pieces of a transverse covering
-/

@[expose] public section

universe u v

open Set MulAction Metric
open scoped Pointwise

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G V : Type v} [Group G] [Group V] {T : Type u} [MetricSpace T]
  [MulAction G T] [MulAction V T] {A : Subgroup G}

-- The action preserves an unordered pair of distinct points.
def PreservesPair (V : Type v) [Group V] (T : Type u) [MulAction V T] : Prop :=
  ∃ x y : T, x ≠ y ∧ ∀ g : V, (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x)

-- A finitely presented group with small abelian subgroups and a finite list of
-- elliptic groups containing all elliptic subgroups up to conjugation.
structure Peripheral (V : Type v) [Group V] (T : Type u) [MulAction V T] : Prop where
  -- The group is finitely generated.
  fg : Group.FG V
  -- Abelian subgroups are finitely generated.
  abelian : SmallAbelian V
  -- The whole piece stabilizer admits a finite presentation.
  presented : Group.IsFinitelyPresented V
  -- Elliptic subgroups are finitely generated.
  elliptic : ∀ E ∈ Elliptic V T, E.FG
  -- Elliptic subgroups lie in conjugates of the given finitely many elliptic groups.
  cover : ∃ M : Set (Subgroup V), M.Finite ∧ M ⊆ Elliptic V T ∧
    ∀ E ∈ Elliptic V T, ∃ C ∈ M, ∃ g : V, E ≤ C.map (MulAut.conj g).toMonoidHom

-- Piece stabilizers preserve an endpoint pair, act axially, or have recurrent markings and
-- peripheral subgroups.
def PieceKind (V : Type v) [Group V] (T : Type u) [MetricSpace T] [MulAction V T] : Prop :=
  PreservesPair V T ∨ Axial V T (Elliptic V T) ∨
    (Recurrent V T (Elliptic V T) ∧ Peripheral V T)

-- An isometric action preserving a pair fixes its midpoint.
theorem PreservesPair.fixed [IsIsometricSMul V T] (h : PreservesPair V T) (ht : IsRealTree T) :
    ∃ t : T, ∀ g : V, g • t = t := by
  obtain ⟨x, y, _, hg⟩ := h
  obtain ⟨z, hz, he⟩ := ht.1.exists_between x y (t := dist x y / 2)
    (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  have hd : dist y z = dist x z := by rw [dist_comm y z]; linarith
  refine ⟨z, fun g => ?_⟩
  have h₁ := dist_smul g x z
  have h₂ := dist_smul g y z
  rcases hg g with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx] at h₁ <;> rw [hy] at h₂ <;>
    refine eq_of_dist_add_dist_eq ht.2 ?_ he ?_ <;> linarith [dist_comm y (g • z)]

-- The three geometric cases provide the actions used by the shortening argument.
theorem PieceKind.basic [IsIsometricSMul V T] (h : PieceKind V T) (ht : IsRealTree T) :
    BasicAction V T := by
  rcases h with h | h | ⟨hr, hp⟩
  · exact Or.inl (h.fixed ht)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hr, hp.elliptic⟩)

-- In a tame action of a group with small commutators, a subgroup preserving a pair of distinct
-- points is virtually abelian.
theorem PreservesPair.virt (h : PreservesPair A T) (ht : Tame G T)
    (hc : SmallCommutators G) : VirtAb A := by
  obtain ⟨x, y, hne, ha⟩ := h
  let E := Metric.TreeAction.Internal.arc G x y
  let B := E.comap A.subtype
  have hi : B.FiniteIndex := by
    let r : (A ⧸ B) → A := Quotient.out
    let f (u : A ⧸ B) := r u • x
    have hf : (range f).Finite := by
      refine ((finite_singleton y).insert x).subset ?_
      rintro _ ⟨u, rfl⟩
      exact (ha (r u)).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hinj : Function.Injective f := by
      intro u v he
      have hx : r u • x = r v • x := he
      have hy : r u • y = r v • y := by
        rcases ha (r u) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases ha (r v) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> grind
      have hm : (r u)⁻¹ * r v ∈ B := by
        change ((r u)⁻¹ * r v) • x = x ∧ ((r u)⁻¹ * r v) • y = y
        rw [mul_smul, mul_smul, ← hx, ← hy, inv_smul_smul, inv_smul_smul]
        exact ⟨rfl, rfl⟩
      exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hm).trans (Quotient.out_eq v))
    have : Finite (range f) := hf.to_subtype
    have : Finite (A ⧸ B) := Finite.of_injective (Set.rangeFactorization f)
      (fun _ _ h => hinj (congrArg Subtype.val h))
    exact Subgroup.finiteIndex_of_finite_quotient
  let p : B →* E := (A.subtype.comp B.subtype).codRestrict E fun g => g.2
  exact VirtAb.up (A := B) ((ht.virt_arc hc hne).pull p fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : E => z.val) he)))

end MathlibExt.GroupTheory.Shortening.Internal
