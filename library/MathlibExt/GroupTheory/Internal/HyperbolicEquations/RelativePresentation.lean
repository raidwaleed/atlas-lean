/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CentralizerGrowth
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitGerm
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.RelativeMinimum

/-!
# Presentations relative to marked subgroups, with conjugacy relations
-/

@[expose] public section

open Group.Generators (finite_conjugator_test)

open Set Filter Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G U Γ : Type*} [Group G] [Group U] [Group Γ]

-- Free words on a copy of `G` and separate symbols for the elements of each marked subgroup.
abbrev Words (H : Set (Subgroup G)) := FreeGroup (G ⊕ Σ A : H, A.val)

namespace Words

variable {H : Set (Subgroup G)}

-- A symbol for an element in the copy of `G`.
def base (H : Set (Subgroup G)) (x : G) : Words H := FreeGroup.of (.inl x)

-- A symbol in the alphabet of one marked subgroup.
def letter (A : H) (a : A.val) : Words H := FreeGroup.of (.inr ⟨A, a⟩)

-- Evaluation in a group, using `g` on base letters and conjugates of `f` on the marked
-- letters.
def eval (f g : G →* U) (c : H → U) : Words H →* U :=
  FreeGroup.lift (Sum.elim g (fun p => c p.1 * f p.2 * (c p.1)⁻¹))

-- Evaluation on a base letter uses the second homomorphism.
theorem eval_base (f g : G →* U) (c : H → U) (x : G) : eval f g c (base H x) = g x :=
  FreeGroup.lift_apply_of

-- Evaluation on a marked letter uses the prescribed conjugator.
theorem eval_letter (f g : G →* U) (c : H → U) (A : H) (a : A.val) :
    eval f g c (letter A a) = c A * f a * (c A)⁻¹ := FreeGroup.lift_apply_of

-- The map reading every letter as its underlying element.
def read (H : Set (Subgroup G)) : Words H →* G :=
  FreeGroup.lift (Sum.elim id (fun p => (p.2 : G)))

-- Reading a base letter recovers its element.
theorem read_base (x : G) : read H (base H x) = x := FreeGroup.lift_apply_of

-- Reading a marked letter recovers the underlying subgroup element.
theorem read_letter (A : H) (a : A.val) : read H (letter A a) = a := FreeGroup.lift_apply_of

-- Under the conjugacy hypotheses evaluation factors through reading.
theorem eval_eq_comp {f g : G →* U} {c : H → U}
    (h : ∀ A : H, ∀ x ∈ A.val, g x = c A * f x * (c A)⁻¹) :
    eval f g c = g.comp (read H) := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro (x | ⟨A, x⟩)
  · exact (eval_base f g c x).trans (congrArg g (read_base (H := H) x).symm)
  · rw [show FreeGroup.of (Sum.inr ⟨A, x⟩) = letter A x from rfl, eval_letter,
      MonoidHom.comp_apply, read_letter, h A x x.2]

-- Relations on the marked subgroup alphabets and on the base alphabet alone, all interpreted
-- modulo `K` on the marked alphabets and in `G` on the base alphabet.
def tables (K : Subgroup G) (H : Set (Subgroup G)) : Set (Words H) :=
  {w | (w ∈ Subgroup.closure (range (base H)) ∧ read H w = 1) ∨
    ∃ A : H, w ∈ Subgroup.closure (range (letter A)) ∧ read H w ∈ K}

-- The table relations vanish for the specified evaluation.
theorem tables_le {K : Subgroup G} {f : G →* U} (h : K ≤ f.ker) (g : G →* U) (c : H → U) :
    tables K H ⊆ (eval f g c).ker := by
  rintro w (⟨hw, he⟩ | ⟨A, hw, he⟩)
  · have hbase : EqOn (eval f g c) (g.comp (read H)) (range (base H)) := by
      rintro _ ⟨x, rfl⟩; rw [eval_base, MonoidHom.comp_apply, read_base]
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.eqOn_closure hbase hw,
      MonoidHom.comp_apply, he, map_one]
  · let l := ((MulAut.conj (c A)).toMonoidHom.comp f).comp (read H)
    have ha : EqOn (eval f g c) l (range (letter A)) := by
      rintro _ ⟨x, rfl⟩; rw [eval_letter]; unfold l; rw [MonoidHom.comp_apply, read_letter]; rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.eqOn_closure ha hw]
    change c A * f (read H w) * (c A)⁻¹ = 1
    rw [MonoidHom.mem_ker.mp (h he), mul_one, mul_inv_cancel]

-- A family of relations identifying pairs from two alphabets by a common conjugator.
structure Link (H : Set (Subgroup G)) where
  -- The marked subgroup containing the first entries of the pairs.
  source : H
  -- The marked subgroup containing the second entries of the pairs.
  target : H
  -- The common conjugator.
  connector : Words H
  -- The pairs to be identified.
  pairs : Set (source.val × target.val)

namespace Link

variable (e : Link H)

-- The word comparing two letters joined by a link.
def rel (p : e.source.val × e.target.val) : Words H :=
  e.connector * letter e.source p.1 * e.connector⁻¹ * (letter e.target p.2)⁻¹

-- The conjugator associated with a link under evaluation.
def conjugator (f g : G →* U) (c : H → U) : U :=
  (c e.target)⁻¹ * eval f g c e.connector * c e.source

-- A link relation evaluates to one exactly when the conjugacy identity holds.
theorem rel_iff (f g : G →* U) (c : H → U) (p : e.source.val × e.target.val) :
    eval f g c (e.rel p) = 1 ↔
      e.conjugator f g c * f p.1 * (e.conjugator f g c)⁻¹ = f p.2 := by
  rw [rel, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, eval_letter, eval_letter]
  let a := eval f g c e.connector
  let b := c e.target
  have hi : Function.Injective (fun x => b⁻¹ * x * b) := fun x y h => by simpa using h
  rw [← hi.eq_iff]
  change b⁻¹ * (a * (c e.source * f p.1 * (c e.source)⁻¹) * a⁻¹) * b =
      b⁻¹ * (b * f p.2 * b⁻¹) * b ↔
    b⁻¹ * a * c e.source * f p.1 * (b⁻¹ * a * c e.source)⁻¹ = f p.2
  group

-- Provided one pair of homomorphisms and conjugators satisfies the link relations, a finite
-- subfamily suffices for all new assignments with the same first homomorphism into an ultrapower
-- of a hyperbolic group.
theorem finite_test {ω : Ultrafilter ℕ} {ι : Type*} [Finite ι] {P : Group.Generators Γ ι}
    {δ : ℝ} (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (f : G →* Germ (ω : Filter ℕ) Γ) {g : G →* Germ (ω : Filter ℕ) Γ}
    {c : H → Germ (ω : Filter ℕ) Γ} (hc : ∀ p ∈ e.pairs, eval f g c (e.rel p) = 1) :
    ∃ D : Set (Words H), D.Finite ∧ D ⊆ e.rel '' e.pairs ∧
      ∀ (v : G →* Germ (ω : Filter ℕ) Γ) (b : H → Germ (ω : Filter ℕ) Γ),
      D ⊆ (eval f v b).ker → e.rel '' e.pairs ⊆ (eval f v b).ker := by
  obtain ⟨d, hd⟩ := finite_conjugator_test hP (fun i : e.pairs => f i.val.1)
    (fun i : e.pairs => f i.val.2) (c := e.conjugator f g c) fun i =>
      (e.rel_iff f g c _).mp (hc _ i.property)
  refine ⟨(fun i : e.pairs => e.rel i.val) '' (d : Set e.pairs), d.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩; exact ⟨i.val, i.property, rfl⟩
  · rintro v b hb _ ⟨p, hp, rfl⟩
    refine (e.rel_iff f v b p).mpr (hd (e.conjugator f v b) ?_ ⟨p, hp⟩)
    exact fun i hi => (e.rel_iff f v b _).mp (hb ⟨i, hi, rfl⟩)

end Link

end Words

end MathlibExt.GroupTheory.Shortening.Internal
