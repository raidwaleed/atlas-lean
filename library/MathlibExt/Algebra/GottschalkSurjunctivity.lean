/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Constructions
import MathlibExt.GroupTheory.FreeGroupHyperbolic
import MathlibExt.GroupTheory.PrimeOrderSubgroups.Projection
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A counterexample to Gottschalk's surjunctivity conjecture

`MathlibExt.Algebra.GottschalkSurjunctivityWanted.conjecture` says that, for every group `G` and
every finite discrete `A`, an injective continuous self-map of `G → A` which commutes with
`MathlibExt.Algebra.GottschalkSurjunctivityWanted.shiftMap` is surjective.
`MathlibExt.Algebra.GottschalkSurjunctivityWanted.conjecture_refuted` proves the negation. The
group is the group of all permutations of an infinite set, `A` is a finite space of vectors over a
finite field of characteristic two, and the map is linear.

## Proof outline

* The design. A point is a sequence of `M` matrices of size two over a finite field `k` of
  characteristic two. A step of length `t` in the direction `c` adds to every entry `t` times the
  product of the previous entry (the identity before the first one) with the nilpotent matrix
  `!![c, -c ^ 2; 1, -c]`. The steps in one direction from a point give a line. For an odd prime `l`,
  use `l + 1` directions. No sequence of at most `M` steps with nonzero lengths and different
  consecutive directions closes up, because its power series has a nonzero top coefficient. The
  holes are the points of height zero whose other coordinates lie in a fixed finite set, and every
  line contains at most one hole. A block is a line without holes, or a pair of lines through one
  hole without this hole. The product of the interpolation functions of two holes has sum zero over
  every block. Its sum over all points which are not holes is one when the two holes are equal, and
  zero otherwise.
* The embedding. Every point gets a copy of the plane over the integers modulo `l`, whose `l + 1`
  lines through the origin belong to the `l + 1` directions, and the points of one block share the
  corresponding lines. Closed chains of blocks are long, so small cancellation in a semidirect
  product of a free group with a finite group shows that all these copies embed in one group `N`.
* The automaton. The sum over the points of the products of the interpolation functions, times the
  sums over the copies of the plane, is the identity matrix. In the group of permutations of the
  product of `N`, the natural numbers, the plane and the integers modulo `l`, every copy of the
  plane, together with the translations of the last factor, is conjugate to a group of translations,
  sheared by any chosen vector. The shears give orthogonal idempotents. There are more pairs of a
  hole and an idempotent than points, so the resulting operator has a left inverse and misses a
  vector.

## References

The first disproof of Gottschalk's surjunctivity conjecture itself is claimed in OpenAI,
*A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*
(manuscript dated 23 September 2026, not read; unverified; exposition and proof followed here:
A. Jaikin-Zapirain, arXiv:2611.08268, §3). Over a finite field, a failure of Kaplansky's direct
finiteness conjecture yields an injective non-surjective cellular automaton. This proof makes no
claim of independence or priority.

Source: W. Gottschalk, Some general dynamical notions, in Recent Advances in Topological Dynamics,
Lecture Notes in Math. 318, Springer, 1973, 120–125, https://doi.org/10.1007/BFb0061728.
UnsolvedMath record `ALG-015`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.Algebra.GottschalkSurjunctivityWanted

@[expose] public section

-- Shift action of G on configurations A^G : (g • x)(h) = x(g⁻¹ * h)
/-- The left shift action of `g : G` on a configuration `x : G → A`, given by
`shiftMap G g x h = x (g⁻¹ * h)`. -/
def shiftMap (G : Type) [Group G] {A : Type} (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

-- Surjunctivity question: every continuous equivariant injective self-map of A^G is surjective,
-- quantified over all groups G and all finite alphabets A.
-- Continuity is with respect to the prodiscrete (product of discrete) topology on A^G,
-- i.e. Pi.topologicalSpace coming from the discrete topology on A.
-- Equivariance is with respect to the shift action defined above.
/-- The surjunctivity statement as encoded: for every group `G : Type` and every finite type `A`
with the discrete topology, every self-map of `G → A` that is continuous for the product
topology, commutes with `shiftMap`, and is injective is also surjective. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (φ : (G → A) → (G → A)),
    @Continuous (G → A) (G → A)
      (Pi.topologicalSpace : TopologicalSpace (G → A))
      (Pi.topologicalSpace : TopologicalSpace (G → A)) φ →
    (∀ (g : G) (x : G → A), φ (shiftMap G g x) = shiftMap G g (φ x)) →
    Function.Injective φ → Function.Surjective φ

end

section Embedding

open PrimeOrderSubgroups

/-! ### Free groups -/

section Free

variable {X : Type} [DecidableEq X]

private theorem norm_symm (u v : FreeGroup X) : (u⁻¹ * v).norm = (v⁻¹ * u).norm := by
  rw [← FreeGroup.norm_inv_eq]
  simp

private theorem norm_tri (u v w : FreeGroup X) :
    (u⁻¹ * w).norm ≤ (u⁻¹ * v).norm + (v⁻¹ * w).norm := by
  simpa [mul_assoc] using FreeGroup.norm_mul_le (u⁻¹ * v) (v⁻¹ * w)

private theorem four_norm (x y z w : FreeGroup X) :
    (x⁻¹ * z).norm + (y⁻¹ * w).norm ≤ (x⁻¹ * y).norm + (z⁻¹ * w).norm ∨
      (x⁻¹ * z).norm + (y⁻¹ * w).norm ≤ (x⁻¹ * w).norm + (y⁻¹ * z).norm := by
  let P : Group.Generators (FreeGroup X) X := ⟨FreeGroup.of, FreeGroup.closure_range_of X⟩
  let _ := P.normedGroup
  have hP (v : FreeGroup X) : P.wordLength v = v.norm := by
    have ev (l : List (X × Bool)) : P.wordProd l = FreeGroup.mk l := FreeGroup.lift_of_apply _
    apply le_antisymm
    · exact (P.wordLength_le_iff v).2 ⟨v.toWord, le_rfl, (ev _).trans FreeGroup.mk_toWord⟩
    · obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic v
      rw [hl.eq, ev]
      exact FreeGroup.norm_mk_le
  have hd (u v : FreeGroup X) : dist u v = ((u⁻¹ * v).norm : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    exact congrArg Nat.cast (hP _)
  have h := (MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero X
    ).four_point x y z w
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, Metric.gromovProduct_eq] at h
  simp only [hd, sub_zero, min_le_iff] at h
  have e1 := norm_symm y x
  have e2 := norm_symm z x
  have e3 := norm_symm w x
  have e4 := norm_symm z y
  rify
  rify at e1 e2 e3 e4
  rcases h with h | h
  · right
    linarith
  · left
    linarith

private theorem norm_fin [Finite X] (n : ℕ) : {x : FreeGroup X | x.norm ≤ n}.Finite :=
  Set.Finite.preimage FreeGroup.toWord_injective.injOn (List.finite_length_le (X × Bool) n)

private theorem toWord_split {z x : FreeGroup X} (h : z.norm + (z⁻¹ * x).norm = x.norm) :
    x.toWord = z.toWord ++ (z⁻¹ * x).toWord := by
  have h1 := FreeGroup.toWord_mul_sublist z (z⁻¹ * x)
  rw [mul_inv_cancel_left] at h1
  exact h1.eq_of_length (by simpa [FreeGroup.norm] using h.symm)

private theorem norm_equiv (f : X ≃ X) (x : FreeGroup X) :
    (FreeGroup.freeGroupCongr f x).norm = x.norm := by
  have key : ∀ (f : X ≃ X) (x : FreeGroup X), (FreeGroup.freeGroupCongr f x).norm ≤ x.norm := by
    intro f x
    conv_lhs => rw [← x.mk_toWord]
    rw [FreeGroup.freeGroupCongr_apply, FreeGroup.map.mk]
    exact FreeGroup.norm_mk_le.trans (by simp [FreeGroup.norm])
  apply le_antisymm (key f x)
  have := key f.symm (FreeGroup.freeGroupCongr f x)
  rwa [← FreeGroup.freeGroupCongr_symm, MulEquiv.symm_apply_apply] at this

end Free

/-! ### The free group with a finite group permuting its basis -/

section Semi

variable {E B : Type} [Group B] (L : Subgroup B)

/-- The action of `B` on the basis. -/
private def act (b : B) : E × (B ⧸ L) ≃ E × (B ⧸ L) :=
  Equiv.prodCongr (Equiv.refl E) (MulAction.toPerm b)

/-- The action of `B` on the free group. -/
private def phi : B →* MulAut (FreeGroup (E × (B ⧸ L))) where
  toFun b := FreeGroup.freeGroupCongr (act L b)
  map_one' := by
    have : act (E := E) L 1 = Equiv.refl _ := by
      ext x <;> simp [act]
    rw [this, FreeGroup.freeGroupCongr_refl]
    rfl
  map_mul' a b := by
    have : act (E := E) L (a * b) = (act L b).trans (act L a) := by
      ext x <;> simp [act, mul_smul]
    rw [this, ← FreeGroup.freeGroupCongr_trans]
    rfl

variable (E) in
/-- The semidirect product of the free group with `B`. -/
private abbrev P : Type := FreeGroup (E × (B ⧸ L)) ⋊[phi (E := E) L] B

open Classical in
/-- The length on the semidirect product: the length of the reduced word of the free part, plus one
when the part in `B` is not trivial. -/
private noncomputable def len [Finite E] [Finite B] : Len (P E L) where
  l p := p.left.norm + if p.right = 1 then 0 else 1
  one := by simp
  eq_one p h := by
    have h1 : p.left.norm = 0 := by omega
    have h2 : p.right = 1 := by
      by_contra h2
      simp [h2] at h
    ext1
    · simpa using h1
    · simpa using h2
  inv p := by
    have : (p⁻¹).left.norm = p.left.norm := by
      rw [SemidirectProduct.inv_left]
      change (FreeGroup.freeGroupCongr _ _).norm = _
      rw [norm_equiv, FreeGroup.norm_inv_eq]
    rw [this]
    simp
  mul p q := by
    have h1 : (p * q).left.norm ≤ p.left.norm + q.left.norm := by
      rw [SemidirectProduct.mul_left]
      refine (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_left (le_of_eq ?_) _)
      exact norm_equiv _ _
    have h2 : (if (p * q).right = 1 then 0 else 1) ≤
        (if p.right = 1 then 0 else 1) + if q.right = 1 then 0 else 1 := by
      by_cases hp : p.right = 1 <;> by_cases hq : q.right = 1 <;> simp [hp, hq]
      split_ifs <;> omega
    omega
  geod p k hk := by
    by_cases h : k ≤ p.left.norm
    · refine ⟨⟨FreeGroup.mk (p.left.toWord.take k), 1⟩, ?_, ?_⟩
      · have : FreeGroup.IsReduced (p.left.toWord.take k) :=
          FreeGroup.isReduced_toWord.infix (List.take_prefix _ _).isInfix
        simp only [FreeGroup.norm, FreeGroup.toWord_mk, this.reduce_eq, ite_true, add_zero]
        exact List.length_take_of_le h
      · have hi : FreeGroup.IsReduced (p.left.toWord.drop k) :=
          FreeGroup.isReduced_toWord.infix (List.drop_suffix _ _).isInfix
        have e : (FreeGroup.mk (p.left.toWord.take k))⁻¹ * p.left =
            FreeGroup.mk (p.left.toWord.drop k) := by
          rw [inv_mul_eq_iff_eq_mul, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
        have e1 : ((⟨FreeGroup.mk (p.left.toWord.take k), 1⟩ : P E L)⁻¹ * p).left =
            FreeGroup.mk (p.left.toWord.drop k) := by
          rw [← e]
          simp
        have e2 : ((⟨FreeGroup.mk (p.left.toWord.take k), 1⟩ : P E L)⁻¹ * p).right = p.right := by
          simp
        rw [e1, e2]
        have : (FreeGroup.mk (p.left.toWord.drop k)).norm = p.left.norm - k := by
          simp [FreeGroup.norm, FreeGroup.toWord_mk, hi.reduce_eq]
        omega
    · refine ⟨p, ?_, ?_⟩
      · split_ifs at hk ⊢ <;> omega
      · simp
        split_ifs at hk ⊢ <;> omega
  fin n := by
    refine Set.Finite.subset (((norm_fin (X := E × (B ⧸ L)) n).prod
      (Set.finite_univ (α := B))).image fun q => (⟨q.1, q.2⟩ : P E L)) ?_
    intro p hp
    exact ⟨(p.left, p.right), ⟨by
      have : p.left.norm + _ ≤ n := hp
      change p.left.norm ≤ n
      omega, trivial⟩, rfl⟩

open Classical in
private theorem D_eq_aux [Finite E] [Finite B] (p q : P E L) :
    (len L).D p q = (p.left⁻¹ * q.left).norm + if p.right = q.right then 0 else 1 := by
  have h1 : (p⁻¹ * q).left.norm = (p.left⁻¹ * q.left).norm := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      ← map_mul]
    exact norm_equiv _ _
  have h2 : (p⁻¹ * q).right = 1 ↔ p.right = q.right := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, inv_mul_eq_one]
  change (p⁻¹ * q).left.norm + (if (p⁻¹ * q).right = 1 then 0 else 1) = _
  rw [h1]
  simp only [h2]

private theorem D_eq [Finite E] [Finite B] [DecidableEq (E × (B ⧸ L))] [DecidableEq B]
    (p q : P E L) :
    (len L).D p q = (p.left⁻¹ * q.left).norm + if p.right = q.right then 0 else 1 := by
  convert D_eq_aux L p q

private theorem hyp [Finite E] [Finite B] : (len (E := E) L).Hyp 2 := by
  classical
  intro x y z w
  simp only [D_eq]
  have := four_norm x.left y.left z.left w.left
  split_ifs <;> omega

end Semi

/-! ### Chains of jumps and their labels -/

section Chains

variable {V Λ F B : Type} [Group B]

/-- A chain of jumps from `v` to `v'`: each jump leaves a point along one label and arrives at a
point along another label of the same block. -/
private def Ch (β : V × Λ → F) : V → V → List ((V × Λ) × (V × Λ)) → Prop
  | v, v', [] => v = v'
  | v, v', j :: ν => j.1.1 = v ∧ β j.1 = β j.2 ∧ Ch β j.2.1 v' ν

/-- A chain does not backtrack. -/
private def NB {E : Type} (ν : List (E × E)) : Prop :=
  (∀ j ∈ ν, j.1 ≠ j.2) ∧ ν.IsChain (fun i j => i.2 ≠ j.1)

variable (β : V × Λ → F) (L : Subgroup B) (θ : Λ → B)

/-- The generator of a point with a label. It conjugates `L` as `θ` does. -/
private def gen (e : V × Λ) : P (V × Λ) L :=
  ⟨FreeGroup.of (e, (θ e.2 : B ⧸ L)), θ e.2⟩

/-- The label of a jump. -/
private def jl (j : (V × Λ) × (V × Λ)) : P (V × Λ) L := gen L θ j.1 * (gen L θ j.2)⁻¹

/-- The label of a chain. -/
private def lab (ν : List ((V × Λ) × (V × Λ))) : P (V × Λ) L := (ν.map (jl L θ)).prod

/-- The word of the free part of the label of a chain which starts at `y`. -/
private def W : B → List ((V × Λ) × (V × Λ)) → List (((V × Λ) × (B ⧸ L)) × Bool)
  | _, [] => []
  | y, j :: ν => ((j.1, ((y * θ j.1.2 : B) : B ⧸ L)), true) ::
      ((j.2, ((y * θ j.1.2 : B) : B ⧸ L)), false) :: W (y * (θ j.1.2 * (θ j.2.2)⁻¹)) ν

variable {β L θ}

private theorem lab_cons (j : (V × Λ) × (V × Λ)) (ν : List ((V × Λ) × (V × Λ))) :
    lab L θ (j :: ν) = jl L θ j * lab L θ ν := by simp [lab]

private theorem lab_append (ν μ : List ((V × Λ) × (V × Λ))) :
    lab L θ (ν ++ μ) = lab L θ ν * lab L θ μ := by simp [lab]

private theorem mul_gen (p : P (V × Λ) L) (e : V × Λ) :
    p * gen L θ e =
      ⟨p.left * FreeGroup.of (e, ((p.right * θ e.2 : B) : B ⧸ L)), p.right * θ e.2⟩ := by
  ext1
  · rw [SemidirectProduct.mul_left]
    congr 1
  · rfl

private theorem mul_jl (p : P (V × Λ) L) (j : (V × Λ) × (V × Λ)) :
    p * jl L θ j = ⟨p.left * FreeGroup.mk [((j.1, ((p.right * θ j.1.2 : B) : B ⧸ L)), true),
      ((j.2, ((p.right * θ j.1.2 : B) : B ⧸ L)), false)], p.right * (θ j.1.2 * (θ j.2.2)⁻¹)⟩ := by
  have h : ∀ x : (V × Λ) × (B ⧸ L), ∀ y : (V × Λ) × (B ⧸ L),
      FreeGroup.mk [(x, true), (y, false)] = FreeGroup.of x * (FreeGroup.of y)⁻¹ := fun x y => rfl
  rw [jl, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_gen, mul_gen, h]
  ext1
  · simp [mul_assoc]
  · simp [mul_assoc]

private theorem jl_right (j : (V × Λ) × (V × Λ)) :
    (jl L θ j).right = θ j.1.2 * (θ j.2.2)⁻¹ := rfl

private theorem mul_lab (ν : List ((V × Λ) × (V × Λ))) : ∀ p : P (V × Λ) L,
    (p * lab L θ ν).left = p.left * FreeGroup.mk (W L θ p.right ν) := by
  induction ν with
  | nil =>
    intro p
    simp [lab, W, ← FreeGroup.one_eq_mk]
  | cons j ν ih =>
    intro p
    rw [lab_cons, ← mul_assoc, ih, mul_jl, W]
    simp only [mul_assoc, FreeGroup.mul_mk]
    rfl

private theorem W_length (ν : List ((V × Λ) × (V × Λ))) : ∀ y : B,
    (W L θ y ν).length = 2 * ν.length := by
  induction ν with
  | nil => intro y; rfl
  | cons j ν ih => intro y; simp only [W, List.length_cons, ih]; omega

private theorem W_append (ν μ : List ((V × Λ) × (V × Λ))) : ∀ y : B,
    W L θ y (ν ++ μ) = W L θ y ν ++ W L θ (y * (lab L θ ν).right) μ := by
  induction ν with
  | nil => intro y; simp [W, lab]
  | cons j ν ih =>
    intro y
    simp only [List.cons_append, W, ih, lab_cons, SemidirectProduct.mul_right, jl_right,
      mul_assoc]

private theorem W_reduced (ν : List ((V × Λ) × (V × Λ))) : ∀ y : B, NB ν →
    FreeGroup.IsReduced (W L θ y ν) := by
  induction ν with
  | nil => intro y _; exact List.IsChain.nil
  | cons j ν ih =>
    intro y h
    have h1 := ih (y * (θ j.1.2 * (θ j.2.2)⁻¹)) ⟨fun k hk => h.1 k (by simp [hk]), h.2.tail⟩
    have h2 := h.1 j (by simp)
    cases ν with
    | nil =>
      simp only [W, FreeGroup.IsReduced]
      simp [h2]
    | cons k ν =>
      have h3 : j.2 ≠ k.1 := (List.isChain_cons_cons.1 h.2).1
      simp only [W, FreeGroup.IsReduced] at h1 ⊢
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨by simp [h2], by simp [h3], h1⟩

private theorem W_split (μ : List ((V × Λ) × (V × Λ))) : ∀ (y : B)
    (T₁ T₂ : List (((V × Λ) × (B ⧸ L)) × Bool)) (s₁ s₂ : (V × Λ) × (B ⧸ L)),
    W L θ y μ = T₁ ++ (s₁, false) :: (s₂, true) :: T₂ →
    ∃ μ₁ k₁ k₂ μ₂, μ = μ₁ ++ k₁ :: k₂ :: μ₂ ∧ T₁ ++ [(s₁, false)] = W L θ y (μ₁ ++ [k₁]) ∧
      s₁ = (k₁.2, ((y * (lab L θ (μ₁ ++ [k₁])).right * θ k₁.2.2 : B) : B ⧸ L)) ∧
      s₂ = (k₂.1, ((y * (lab L θ (μ₁ ++ [k₁])).right * θ k₂.1.2 : B) : B ⧸ L)) := by
  induction μ with
  | nil => intro y T₁ T₂ s₁ s₂ h; simp [W] at h
  | cons k μ ih =>
    intro y T₁ T₂ s₁ s₂ h
    match T₁, h with
    | [], h => simp [W] at h
    | [t], h =>
      cases μ with
      | nil => simp [W] at h
      | cons k₂ μ₂ =>
        simp only [W, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
          and_true] at h
        refine ⟨[], k, k₂, μ₂, rfl, ?_, ?_, ?_⟩
        · simp [W, ← h.1, ← h.2.1]
        · rw [← h.2.1]
          simp [lab, jl_right, mul_assoc]
        · rw [← h.2.2.1]
          simp [lab, jl_right, mul_assoc]
    | t :: t' :: T₁, h =>
      simp only [W, List.cons_append, List.cons.injEq] at h
      obtain ⟨μ₁, k₁, k₂, μ₂, rfl, h1, h2, h3⟩ := ih _ _ _ _ _ h.2.2
      refine ⟨k :: μ₁, k₁, k₂, μ₂, rfl, ?_, ?_, ?_⟩
      · simp only [List.cons_append, W, h1, h.1, h.2.1]
      · rw [h2]
        simp [lab_cons, jl_right, mul_assoc]
      · rw [h3]
        simp [lab_cons, jl_right, mul_assoc]

/-! ### Labels of chains between two points -/

private theorem Ch.append {v v' v'' : V} {ν μ : List ((V × Λ) × (V × Λ))} (h : Ch β v v' ν)
    (h' : Ch β v' v'' μ) : Ch β v v'' (ν ++ μ) := by
  induction ν generalizing v with
  | nil => rw [show v = v' from h]; exact h'
  | cons j ν ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

private theorem Ch.split {v v'' : V} {ν μ : List ((V × Λ) × (V × Λ))}
    (h : Ch β v v'' (ν ++ μ)) : ∃ v', Ch β v v' ν ∧ Ch β v' v'' μ := by
  induction ν generalizing v with
  | nil => exact ⟨v, rfl, h⟩
  | cons j ν ih =>
    obtain ⟨v', h1, h2⟩ := ih h.2.2
    exact ⟨v', ⟨h.1, h.2.1, h1⟩, h2⟩

variable (β L θ) in
/-- `p` is the label of a chain from `u` to `v`. -/
private def At (u v : V) (p : P (V × Λ) L) : Prop := ∃ ν, Ch β u v ν ∧ p = lab L θ ν

private theorem At.one (u : V) : At β L θ u u 1 := ⟨[], rfl, rfl⟩

private theorem At.mul {u v w : V} {p q : P (V × Λ) L} (h : At β L θ u v p)
    (h' : At β L θ v w q) : At β L θ u w (p * q) := by
  obtain ⟨ν, h1, rfl⟩ := h
  obtain ⟨μ, h2, rfl⟩ := h'
  exact ⟨ν ++ μ, h1.append h2, (lab_append _ _).symm⟩

private theorem At.jump {e e' : V × Λ} (h : β e = β e') :
    At β L θ e.1 e'.1 (jl L θ (e, e')) := ⟨[(e, e')], ⟨rfl, h, rfl⟩, by simp [lab]⟩

private theorem At.inv {u v : V} {p : P (V × Λ) L} (h : At β L θ u v p) :
    At β L θ v u p⁻¹ := by
  obtain ⟨ν, h1, rfl⟩ := h
  induction ν generalizing u with
  | nil =>
    obtain rfl : u = v := h1
    simpa [lab] using At.one u
  | cons j ν ih =>
    obtain ⟨rfl, h2, h3⟩ := h1
    rw [lab_cons, mul_inv_rev]
    refine (ih h3).mul ?_
    have : (jl L θ j)⁻¹ = jl L θ (j.2, j.1) := by simp [jl]
    rw [this]
    exact At.jump h2.symm

private theorem At.exists_nb {u v : V} {p : P (V × Λ) L} (h : At β L θ u v p) :
    ∃ ν, Ch β u v ν ∧ NB ν ∧ p = lab L θ ν := by
  obtain ⟨ν, h1, rfl⟩ := h
  induction ν generalizing u with
  | nil => exact ⟨[], h1, ⟨by simp, List.IsChain.nil⟩, rfl⟩
  | cons j ν ih =>
    obtain ⟨rfl, h2, h3⟩ := h1
    obtain ⟨μ, h4, h5, h6⟩ := ih h3
    rw [lab_cons, h6]
    by_cases hj : j.1 = j.2
    · refine ⟨μ, by rw [hj]; exact h4, h5, ?_⟩
      simp [jl, hj]
    · match μ, h4, h5 with
      | [], h4, h5 =>
        exact ⟨[j], ⟨rfl, h2, h4⟩, ⟨by simpa using hj, List.isChain_singleton _⟩,
          by simp [lab]⟩
      | k :: μ, h4, h5 =>
        by_cases hk : j.2 = k.1
        · have e : jl L θ j * lab L θ (k :: μ) = jl L θ (j.1, k.2) * lab L θ μ := by
            rw [lab_cons, ← mul_assoc]
            congr 1
            simp [jl, hk, mul_assoc]
          have hμ : NB μ := ⟨fun i hi => h5.1 i (by simp [hi]), h5.2.tail⟩
          rw [e]
          by_cases hk' : j.1 = k.2
          · refine ⟨μ, by rw [hk']; exact h4.2.2, hμ, ?_⟩
            simp [jl, hk']
          · refine ⟨(j.1, k.2) :: μ, ⟨rfl, h2.trans ((congrArg β hk).trans h4.2.1), h4.2.2⟩,
              ⟨?_, ?_⟩, (lab_cons _ _).symm⟩
            · intro i hi
              rcases List.mem_cons.1 hi with rfl | hi
              · exact hk'
              · exact hμ.1 i hi
            · cases μ with
              | nil => exact List.isChain_singleton _
              | cons i μ =>
                have := h5.2
                rw [List.isChain_cons_cons] at this ⊢
                exact this
        · refine ⟨j :: k :: μ, ⟨rfl, h2, h4⟩, ⟨?_, List.isChain_cons_cons.2 ⟨hk, h5.2⟩⟩,
            (lab_cons _ _).symm⟩
          intro i hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hj
          · exact h5.1 i hi

private theorem norm_lab [DecidableEq ((V × Λ) × (B ⧸ L))] {ν : List ((V × Λ) × (V × Λ))}
    (h : NB ν) (p : P (V × Λ) L) :
    (p.left⁻¹ * (p * lab L θ ν).left).toWord = W L θ p.right ν := by
  rw [mul_lab, inv_mul_cancel_left, FreeGroup.toWord_mk, (W_reduced ν _ h).reduce_eq]

private theorem gen_conj (e : V × Λ) {s : B} (hs : s ∈ L) :
    gen L θ e * SemidirectProduct.inr s =
      SemidirectProduct.inr (θ e.2 * s * (θ e.2)⁻¹) * gen L θ e := by
  have h1 : ((θ e.2 * s * (θ e.2)⁻¹ * θ e.2 : B) : B ⧸ L) = (θ e.2 : B ⧸ L) := by
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using L.inv_mem hs
  rw [mul_gen]
  ext1
  · simp only [SemidirectProduct.right_inr, SemidirectProduct.left_inr, h1, one_mul,
      SemidirectProduct.mul_left, map_one, mul_one]
    rfl
  · simp [gen]

private theorem jump_conj {e e' : V × Λ} {s : B} (hs : s ∈ L) :
    jl L θ (e, e') * SemidirectProduct.inr (θ e'.2 * s * (θ e'.2)⁻¹) * (jl L θ (e, e'))⁻¹ =
      SemidirectProduct.inr (θ e.2 * s * (θ e.2)⁻¹) := by
  have h1 := gen_conj (L := L) (θ := θ) e hs
  have h2 := gen_conj (L := L) (θ := θ) e' hs
  have h3 : (gen L θ e')⁻¹ * SemidirectProduct.inr (θ e'.2 * s * (θ e'.2)⁻¹) =
      SemidirectProduct.inr s * (gen L θ e')⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
  rw [mul_inv_eq_iff_eq_mul]
  simp only [jl]
  rw [← mul_assoc _ (gen L θ e), ← h1, mul_assoc, h3, mul_assoc]

end Chains

/-! ### Small cancellation for the labels of closed chains -/

section Cancel

/-- In a free group, let the path through `a`, `p`, `q`, `b` be a geodesic up to `K`, and let `r`
and `s` lie in this order on a geodesic from `p` to `q`, at distance more than `K` from its ends.
Then `r` and `s` lie in this order on a geodesic from `a` to `b`. -/
private theorem tree_mid {X : Type} [DecidableEq X] {a b p q r s : FreeGroup X} {K : ℕ}
    (h : (a⁻¹ * p).norm + (p⁻¹ * q).norm + (q⁻¹ * b).norm ≤ (a⁻¹ * b).norm + K)
    (h1 : (p⁻¹ * r).norm + (r⁻¹ * s).norm + (s⁻¹ * q).norm = (p⁻¹ * q).norm)
    (hr : K < (p⁻¹ * r).norm) (hs : K < (s⁻¹ * q).norm) :
    (a⁻¹ * r).norm + (r⁻¹ * s).norm = (a⁻¹ * s).norm ∧
      (a⁻¹ * s).norm + (s⁻¹ * b).norm = (a⁻¹ * b).norm := by
  have f1 := four_norm a p r q
  have f2 := four_norm a p s q
  have f3 := four_norm a q s b
  have f4 := four_norm a s q b
  have t1 := norm_tri a q b
  have t2 := norm_tri a r q
  have t3 := norm_tri a s q
  have t4 := norm_tri a r s
  have t5 := norm_tri a s b
  have t6 := norm_tri p r q
  have t7 := norm_tri p s q
  have t8 := norm_tri p r s
  have t9 := norm_tri r s q
  have t10 := norm_tri a p q
  have t11 := norm_tri s q b
  have s1 := norm_symm r p
  have s2 := norm_symm q s
  have s3 := norm_symm s p
  omega

variable {V Λ F B : Type} [Group B] {β : V × Λ → F} {L : Subgroup B} {θ : Λ → B}

/-- If the labels of the chains from `v₀` have a long piece in common with their translates by `g`,
then `g` is the label of a closed chain at `v₀`. -/
private theorem overlap
    (hθ : ∀ c c', c ≠ c' → ∀ s ∈ L, ∀ t ∈ L, θ c * s * (θ c)⁻¹ = θ c' * t * (θ c')⁻¹ → s = 1)
    [DecidableEq ((V × Λ) × (B ⧸ L))]
    {v₀ u u' v v' : V} {g b p : P (V × Λ) L} {K : ℕ} {ν μ : List ((V × Λ) × (V × Λ))}
    (hp : At β L θ v₀ v p) (hb : At β L θ v₀ u b) (hν : Ch β v v' ν) (hν' : NB ν)
    (hμ : Ch β u u' μ) (hμ' : NB μ) (hK : 2 * K + 4 ≤ ν.length)
    (h : ((g * b).left⁻¹ * p.left).norm + (p.left⁻¹ * (p * lab L θ ν).left).norm +
      ((p * lab L θ ν).left⁻¹ * (g * b * lab L θ μ).left).norm ≤
        ((g * b).left⁻¹ * (g * b * lab L θ μ).left).norm + K) :
    At β L θ v₀ v₀ g := by
  obtain ⟨ν₁, j₁, j₂, ν₂, rfl, h1, h2⟩ : ∃ ν₁ j₁ j₂ ν₂, ν = ν₁ ++ j₁ :: j₂ :: ν₂ ∧
      K < ν₁.length ∧ K < ν₂.length := by
    refine ⟨ν.take (K + 1), ν[K + 1], ν[K + 2], ν.drop (K + 3), ?_, ?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop (K + 1) ν]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    · simp; omega
    · simp; omega
  set A := g * b with hA
  set q := p * lab L θ (ν₁ ++ j₁ :: j₂ :: ν₂) with hq
  set b' := A * lab L θ μ with hb'
  set U := W L θ p.right ν₁ with hU
  set y := p.right * (lab L θ ν₁).right with hy
  set y' := y * (θ j₁.1.2 * (θ j₁.2.2)⁻¹) with hy'
  -- the word from `p` to `q`
  have hw : (p.left⁻¹ * q.left).toWord = W L θ p.right (ν₁ ++ j₁ :: j₂ :: ν₂) := norm_lab hν' p
  have hw' : W L θ p.right (ν₁ ++ j₁ :: j₂ :: ν₂) =
      (U ++ [((j₁.1, ((y * θ j₁.1.2 : B) : B ⧸ L)), true)]) ++
      ([((j₁.2, ((y * θ j₁.1.2 : B) : B ⧸ L)), false),
        ((j₂.1, ((y' * θ j₂.1.2 : B) : B ⧸ L)), true)] ++
      (((j₂.2, ((y' * θ j₂.1.2 : B) : B ⧸ L)), false) ::
        W L θ (y' * (θ j₂.1.2 * (θ j₂.2.2)⁻¹)) ν₂)) := by
    rw [W_append]
    simp [W, ← hU, ← hy, ← hy']
  rw [hw'] at hw
  have hred := FreeGroup.isReduced_toWord (x := p.left⁻¹ * q.left)
  rw [hw] at hred
  generalize hx₁ : U ++ [((j₁.1, ((y * θ j₁.1.2 : B) : B ⧸ L)), true)] = x₁ at hw hred
  generalize hx₂ : [((j₁.2, ((y * θ j₁.1.2 : B) : B ⧸ L)), false),
        ((j₂.1, ((y' * θ j₂.1.2 : B) : B ⧸ L)), true)] = x₂ at hw hred
  generalize hx₃ : (((j₂.2, ((y' * θ j₂.1.2 : B) : B ⧸ L)), false) ::
        W L θ (y' * (θ j₂.1.2 * (θ j₂.2.2)⁻¹)) ν₂) = x₃ at hw hred
  have r1 : FreeGroup.IsReduced x₁ := hred.infix (List.prefix_append _ _).isInfix
  have r23 : FreeGroup.IsReduced (x₂ ++ x₃) := hred.infix (List.suffix_append _ _).isInfix
  have r2 : FreeGroup.IsReduced x₂ := r23.infix (List.prefix_append _ _).isInfix
  have r3 : FreeGroup.IsReduced x₃ := r23.infix (List.suffix_append _ _).isInfix
  have hqw : q.left = p.left * FreeGroup.mk (x₁ ++ (x₂ ++ x₃)) := by
    rw [← hw, FreeGroup.mk_toWord, mul_inv_cancel_left]
  set r := p.left * FreeGroup.mk x₁ with hr
  set s := r * FreeGroup.mk x₂ with hs
  have e1 : (p.left⁻¹ * r).toWord = x₁ := by
    rw [hr, inv_mul_cancel_left, FreeGroup.toWord_mk, r1.reduce_eq]
  have e2 : (r⁻¹ * s).toWord = x₂ := by
    rw [hs, inv_mul_cancel_left, FreeGroup.toWord_mk, r2.reduce_eq]
  have e3 : (s⁻¹ * q.left).toWord = x₃ := by
    rw [hqw, hs, hr, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    rw [show (p.left * FreeGroup.mk x₁ * FreeGroup.mk x₂)⁻¹ *
      (p.left * (FreeGroup.mk x₁ * (FreeGroup.mk x₂ * FreeGroup.mk x₃))) = FreeGroup.mk x₃ by group,
      FreeGroup.toWord_mk, r3.reduce_eq]
  have l1 : x₁.length = 2 * ν₁.length + 1 := by
    rw [← hx₁, List.length_append, hU, W_length]; rfl
  have l3 : x₃.length = 2 * ν₂.length + 1 := by
    rw [← hx₃, List.length_cons, W_length]
  obtain ⟨m1, m2⟩ := tree_mid (a := A.left) (b := b'.left) (p := p.left) (q := q.left)
    (r := r) (s := s) (K := K) h (by
      simp only [FreeGroup.norm, e1, e2, e3, hw, List.length_append]; omega)
    (by simp only [FreeGroup.norm, e1]; omega) (by simp only [FreeGroup.norm, e3]; omega)
  -- the word from `A` to `b'`
  have w1 : (A.left⁻¹ * s).toWord = (A.left⁻¹ * r).toWord ++ x₂ := by
    have := toWord_split (z := A.left⁻¹ * r) (x := A.left⁻¹ * s) (by
      rw [show (A.left⁻¹ * r)⁻¹ * (A.left⁻¹ * s) = r⁻¹ * s by group]; exact m1)
    rwa [show (A.left⁻¹ * r)⁻¹ * (A.left⁻¹ * s) = r⁻¹ * s by group, e2] at this
  have w2 : (A.left⁻¹ * b'.left).toWord = (A.left⁻¹ * s).toWord ++ (s⁻¹ * b'.left).toWord := by
    have := toWord_split (z := A.left⁻¹ * s) (x := A.left⁻¹ * b'.left) (by
      rw [show (A.left⁻¹ * s)⁻¹ * (A.left⁻¹ * b'.left) = s⁻¹ * b'.left by group]; exact m2)
    rwa [show (A.left⁻¹ * s)⁻¹ * (A.left⁻¹ * b'.left) = s⁻¹ * b'.left by group] at this
  have w3 : (A.left⁻¹ * b'.left).toWord = W L θ A.right μ := norm_lab hμ' A
  rw [w3, w1, ← hx₂, List.append_assoc] at w2
  obtain ⟨μ₁, k₁, k₂, μ₂, rfl, h3, h4, h5⟩ := W_split μ _ _ _ _ _ w2
  -- the two middle points
  obtain ⟨w, c1, c2⟩ := Ch.split hν
  obtain ⟨w', c1', c2'⟩ := Ch.split hμ
  have a1 : At β L θ v₀ j₁.2.1 (p * lab L θ (ν₁ ++ [j₁])) :=
    hp.mul ⟨_, c1.append (v'' := j₁.2.1) (μ := [j₁]) ⟨c2.1, c2.2.1, rfl⟩, rfl⟩
  have a2 : At β L θ v₀ k₁.2.1 (b * lab L θ (μ₁ ++ [k₁])) :=
    hb.mul ⟨_, c1'.append (v'' := k₁.2.1) (μ := [k₁]) ⟨c2'.1, c2'.2.1, rfl⟩, rfl⟩
  rw [Prod.mk.injEq] at h4 h5
  have hv : j₂.1.1 = j₁.2.1 := c2.2.2.1
  have hj : j₁.2 ≠ j₂.1 := by
    have := hν'.2
    rw [List.isChain_append] at this
    exact (List.isChain_cons_cons.1 this.2.1).1
  have hc : j₁.2.2 ≠ j₂.1.2 := fun e => hj (Prod.ext hv.symm e)
  have rm : (p * lab L θ (ν₁ ++ [j₁])).right = y' := by
    rw [lab_append, hy', hy]
    simp [lab, jl_right, mul_assoc]
  have rm' : (A * lab L θ (μ₁ ++ [k₁])).right = A.right * (lab L θ (μ₁ ++ [k₁])).right := rfl
  have key : p * lab L θ (ν₁ ++ [j₁]) = A * lab L θ (μ₁ ++ [k₁]) := by
    have hright : (p * lab L θ (ν₁ ++ [j₁])).right = (A * lab L θ (μ₁ ++ [k₁])).right := by
      rw [rm, rm']
      have g1 := QuotientGroup.eq.1 h4.2
      have g2 := QuotientGroup.eq.1 h5.2
      rw [← h4.1] at g1
      rw [← h5.1] at g2
      set z := A.right * (lab L θ (μ₁ ++ [k₁])).right with hz
      have := hθ _ _ hc _ g1 _ g2 (by rw [hy']; group)
      have e : y * θ j₁.1.2 = y' * θ j₁.2.2 := by rw [hy']; group
      rw [e] at this
      have h6 := inv_mul_eq_one.1 this
      exact mul_right_cancel h6
    ext1
    · rw [mul_lab, mul_lab, W_append, ← h3, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        FreeGroup.mk_toWord, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left, hr, ← hx₁]
      simp only [W, ← hU, ← hy]
      rw [mul_assoc p.left (FreeGroup.mk _) (FreeGroup.mk _),
        mul_assoc p.left (FreeGroup.mk _) (FreeGroup.mk _), FreeGroup.mul_mk, FreeGroup.mul_mk,
        List.append_assoc]
      rfl
    · exact hright
  have e4 : g = p * lab L θ (ν₁ ++ [j₁]) * (b * lab L θ (μ₁ ++ [k₁]))⁻¹ := by
    rw [key, hA]; group
  rw [e4]
  have hk : j₁.2.1 = k₁.2.1 := congrArg Prod.fst h4.1
  exact a1.mul (hk ▸ a2.inv)

end Cancel

section Embed

variable {V Λ F B : Type} [Group B] {β : V × Λ → F} {L : Subgroup B} {θ : Λ → B}

variable (β L θ) in
/-- The labels of the closed chains at `v₀`. -/
private def clo (v₀ : V) : Subgroup (P (V × Λ) L) where
  carrier := {p | At β L θ v₀ v₀ p}
  one_mem' := At.one v₀
  mul_mem' h h' := h.mul h'
  inv_mem' h := h.inv

variable (β L θ) in
/-- The labels of the chains which start at `v₀`. -/
private def cha (v₀ : V) : Set (P (V × Λ) L) := {p | ∃ v, At β L θ v₀ v p}

private theorem qc [Finite V] [Finite Λ] [Finite B] (v₀ : V) :
    (len (E := V × Λ) L).QC (cha β L θ v₀) 2 := by
  classical
  rintro p ⟨v, hp⟩ q ⟨v', hq⟩ m hm
  obtain ⟨ν, h1, h2, h3⟩ := (hp.inv.mul hq).exists_nb
  obtain rfl : q = p * lab L θ ν := by rw [← h3, mul_inv_cancel_left]
  simp only [D_eq] at hm
  have t := norm_tri p.left m.left (p * lab L θ ν).left
  have hz : (p.left⁻¹ * m.left).norm + (m.left⁻¹ * (p * lab L θ ν).left).norm =
      (p.left⁻¹ * (p * lab L θ ν).left).norm := by
    by_cases a1 : p.right = m.right
    · rw [a1] at hm
      simp only [ite_true, add_zero] at hm
      omega
    · simp only [a1, ite_false] at hm
      split_ifs at hm <;> omega
  have hs := toWord_split (z := p.left⁻¹ * m.left) (x := p.left⁻¹ * (p * lab L θ ν).left) (by
    rw [show (p.left⁻¹ * m.left)⁻¹ * (p.left⁻¹ * (p * lab L θ ν).left) =
      m.left⁻¹ * (p * lab L θ ν).left by group]; exact hz)
  rw [norm_lab h2 p] at hs
  obtain ⟨z, hz⟩ : ∃ z, z = (p.left⁻¹ * m.left).toWord := ⟨_, rfl⟩
  have hm' : m.left = p.left * FreeGroup.mk z := by
    rw [hz, FreeGroup.mk_toWord, mul_inv_cancel_left]
  rw [← hz] at hs
  have hl := congrArg List.length hs
  rw [W_length, List.length_append] at hl
  obtain ⟨i, hi⟩ : ∃ i, i = z.length / 2 := ⟨_, rfl⟩
  obtain ⟨t', hsp⟩ : ∃ t', W L θ p.right ν = W L θ p.right (ν.take i) ++ t' := by
    refine ⟨W L θ (p.right * (lab L θ (ν.take i)).right)
      (ν.drop i), ?_⟩
    rw [← W_append, List.take_append_drop]
  have hlen : (W L θ p.right (ν.take i)).length = 2 * i := by
    rw [W_length, List.length_take_of_le (by omega)]
  obtain ⟨x, hx⟩ : W L θ p.right (ν.take i) <+: z :=
    List.prefix_of_prefix_length_le (l₃ := W L θ p.right ν) ⟨_, hsp.symm⟩ ⟨_, hs.symm⟩ (by omega)
  have hxl : x.length ≤ 1 := by
    have := congrArg List.length hx
    rw [List.length_append] at this
    omega
  obtain ⟨w, c1, -⟩ := Ch.split ((List.take_append_drop i ν).symm ▸ h1)
  refine ⟨p * lab L θ (ν.take i), ⟨w, hp.mul ⟨_, c1, rfl⟩⟩, ?_⟩
  rw [(len L).D_comm, D_eq, mul_lab, hm', ← hx, ← FreeGroup.mul_mk, ← mul_assoc p.left,
    inv_mul_cancel_left]
  have := FreeGroup.norm_mk_le (L₁ := x)
  split_ifs <;> omega

private theorem sc [Finite V] [Finite Λ] [Finite B]
    (hθ : ∀ c c', c ≠ c' → ∀ s ∈ L, ∀ t ∈ L, θ c * s * (θ c)⁻¹ = θ c' * t * (θ c')⁻¹ → s = 1)
    (h : ∀ v ν, Ch β v v ν → NB ν → ν ≠ [] → 505000 < ν.length) (v₀ : V) :
    SC (len (E := V × Λ) L) (clo β L θ v₀) (clo β L θ v₀) (cha β L θ v₀) 100 1010000 := by
  classical
  have hpr : (len (E := V × Λ) L).PR (cha β L θ v₀) 20 := (qc v₀).pr (hyp L)
  refine ⟨⟨1, v₀, At.one v₀⟩, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · rintro e he b ⟨v, hb⟩
    exact ⟨v, At.mul he hb⟩
  · intro u v p q hp hq
    have := hpr u v p q hp hq
    omega
  · rintro g hg b ⟨u, hb⟩ b' ⟨u', hb'⟩ p q hp hq
    by_contra hC
    obtain ⟨v, hp'⟩ := hp.1
    obtain ⟨v', hq'⟩ := hq.1
    obtain ⟨ν, h1, h2, h3⟩ := (hp'.inv.mul hq').exists_nb
    obtain rfl : q = p * lab L θ ν := by rw [← h3, mul_inv_cancel_left]
    obtain ⟨μ, h4, h5, h6⟩ := (hb.inv.mul hb').exists_nb
    obtain rfl : b' = b * lab L θ μ := by rw [← h6, mul_inv_cancel_left]
    have h7 := hpr _ _ _ _ hp hq
    have h8 : (p.left⁻¹ * (p * lab L θ ν).left).norm = 2 * ν.length := by
      rw [FreeGroup.norm, norm_lab h2 p, W_length]
    rw [← mul_assoc] at h7
    simp only [D_eq] at h7 hC
    refine hg (overlap hθ hp' hb h1 h2 h4 h5 (K := 21) ?_ ?_)
    · split_ifs at hC <;> omega
    · split_ifs at hC h7 <;> omega
  · intro e he ρ hρ
    exact mul_mem (mul_mem he hρ) (inv_mem he)
  · rintro ρ hρ hρ1 b ⟨v, hb⟩
    obtain ⟨ν, h1, h2, h3⟩ := ((hb.inv.mul hρ).mul hb).exists_nb
    have h4 : ρ * b = b * lab L θ ν := by rw [← h3]; group
    have h5 : ν ≠ [] := by
      rintro rfl
      apply hρ1
      have : b * lab L θ ([] : List ((V × Λ) × (V × Λ))) = b := by simp [lab]
      rw [this] at h4
      exact mul_eq_right.1 h4
    have h6 := h v ν h1 h2 h5
    rw [h4, D_eq]
    have h8 : (b.left⁻¹ * (b * lab L θ ν).left).norm = 2 * ν.length := by
      rw [FreeGroup.norm, norm_lab h2 b, W_length]
    omega
  · intro u n
    have hf : {x : P (V × Λ) L | (len L).D u x ≤ n}.Finite :=
      ((len (E := V × Λ) L).fin n).preimage (f := fun x => u⁻¹ * x)
        (mul_right_injective u⁻¹).injOn
    let c : V → P (V × Λ) L := fun v => if h : ∃ p, At β L θ v₀ v p then h.choose else 1
    refine ((hf.prod (Set.finite_univ (α := V))).image
      fun q => ((q.1 * (c q.2)⁻¹ : P (V × Λ) L) : P (V × Λ) L ⧸ clo β L θ v₀)).subset ?_
    rintro _ ⟨g, b, rfl, ⟨v, hb⟩, hn⟩
    refine ⟨(g * b, v), ⟨hn, trivial⟩, ?_⟩
    rw [eq_comm, QuotientGroup.eq]
    have hc : At β L θ v₀ v (c v) := by
      have : ∃ p, At β L θ v₀ v p := ⟨b, hb⟩
      simp only [c, this, dite_true]
      exact this.choose_spec
    have : g⁻¹ * (g * b * (c v)⁻¹) = b * (c v)⁻¹ := by group
    rw [this]
    exact hb.mul hc.inv

/-- The finite group `B` embeds in the quotient by the labels of the closed chains at `v₀`, when
closed chains are long. -/
private theorem inr_notMem [Finite V] [Finite Λ] [Finite B]
    (hθ : ∀ c c', c ≠ c' → ∀ s ∈ L, ∀ t ∈ L, θ c * s * (θ c)⁻¹ = θ c' * t * (θ c')⁻¹ → s = 1)
    (h : ∀ v ν, Ch β v v ν → NB ν → ν ≠ [] → 505000 < ν.length) (v₀ : V) {b : B}
    (hb : (SemidirectProduct.inr b : P (V × Λ) L) ∈
      Subgroup.normalClosure (clo β L θ v₀ : Set (P (V × Λ) L))) : b = 1 := by
  classical
  by_contra hb1
  have S := sc hθ h v₀
  obtain ⟨a, p, q, h1, h2, h3⟩ := S.gl (by norm_num) hb
    (fun e => hb1 (SemidirectProduct.inr_injective (e.trans (map_one _).symm))) 1
  have h4 := S.pr_A a _ _ _ _ h1 h2
  have h5 : (len (E := V × Λ) L).D 1 (SemidirectProduct.inr b * 1) ≤ 1 := by
    rw [D_eq]
    simp
    split_ifs <;> omega
  omega

/-- When closed chains are long, copies of `B`, one for each point, embed in one group in such a way
that the conjugates of `L` by `θ` agree along the blocks. -/
private theorem embedding [Finite V] [Finite Λ] [Finite B]
    (hθ : ∀ c c', c ≠ c' → ∀ s ∈ L, ∀ t ∈ L, θ c * s * (θ c)⁻¹ = θ c' * t * (θ c')⁻¹ → s = 1)
    (h : ∀ v ν, Ch β v v ν → NB ν → ν ≠ [] → 505000 < ν.length) :
    ∃ (N : Type) (_ : Group N) (κ : V → B →* N), (∀ v, Function.Injective (κ v)) ∧
      ∀ e e' : V × Λ, β e = β e' → ∀ s ∈ L,
        κ e.1 (θ e.2 * s * (θ e.2)⁻¹) = κ e'.1 (θ e'.2 * s * (θ e'.2)⁻¹) := by
  classical
  let R : V → Subgroup (P (V × Λ) L) := fun v₀ =>
    Subgroup.normalClosure (clo β L θ v₀ : Set (P (V × Λ) L))
  let κ : V → B →* (∀ v₀ : V, P (V × Λ) L ⧸ R v₀) := fun v => MonoidHom.pi fun v₀ =>
    if h : ∃ p, At β L θ v₀ v p then
      (QuotientGroup.mk' (R v₀)).comp ((MulAut.conj h.choose).toMonoidHom.comp
        SemidirectProduct.inr)
    else 1
  have hκ : ∀ {v₀ v : V} {p : P (V × Λ) L}, At β L θ v₀ v p → ∀ b,
      κ v b v₀ = QuotientGroup.mk' (R v₀) (p * SemidirectProduct.inr b * p⁻¹) := by
    intro v₀ v p hp b
    have hex : ∃ p, At β L θ v₀ v p := ⟨p, hp⟩
    have e1 : κ v b v₀ = QuotientGroup.mk' (R v₀)
        (hex.choose * SemidirectProduct.inr b * hex.choose⁻¹) := by
      simp only [κ, MonoidHom.pi_apply, hex, dite_true]
      rfl
    have e2 : QuotientGroup.mk' (R v₀) hex.choose = QuotientGroup.mk' (R v₀) p := by
      rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2
        (Subgroup.subset_normalClosure (hp.mul hex.choose_spec.inv))
    rw [e1]
    simp only [map_mul, map_inv, e2]
  refine ⟨∀ v₀ : V, P (V × Λ) L ⧸ R v₀, inferInstance, κ, ?_, ?_⟩
  · intro v
    rw [injective_iff_map_eq_one]
    intro b hb
    have h1 := congrFun hb v
    rw [hκ (At.one v)] at h1
    have h2 := (QuotientGroup.eq_one_iff _).1 h1
    rw [one_mul, inv_one, mul_one] at h2
    exact inr_notMem hθ h v h2
  · intro e e' hee s hs
    funext v₀
    by_cases hex : ∃ p, At β L θ v₀ e.1 p
    · obtain ⟨p, hp⟩ := hex
      rw [hκ hp, hκ (hp.mul (At.jump hee))]
      congr 1
      rw [← jump_conj (e := e) (e' := e') hs]
      group
    · have hex' : ¬ ∃ p, At β L θ v₀ e'.1 p := fun ⟨p, hp⟩ =>
        hex ⟨_, hp.mul (At.jump hee.symm)⟩
      simp [κ, hex, hex']

end Embed

end Embedding

/-! ### Points and steps -/

section Points

open Matrix

variable {k : Type} [Field k] {M : ℕ}

/-- The points: sequences of `M` matrices of size two. -/
private abbrev Pt (k : Type) (M : ℕ) : Type := Fin M → Matrix (Fin 2) (Fin 2) k

/-- A nilpotent matrix of rank one. -/
private def nil (c : k) : Matrix (Fin 2) (Fin 2) k := !![c, -c ^ 2; 1, -c]

private theorem nil_sq (c : k) : nil c * nil c = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nil, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The entry before the `i`-th one, with the identity matrix before the first one. -/
private def prev (p : Pt k M) (i : Fin M) : Matrix (Fin 2) (Fin 2) k :=
  if i.val = 0 then 1 else p ⟨i.val - 1, by omega⟩

/-- The step of length `t` in the direction `c`. -/
private def step (c t : k) (p : Pt k M) : Pt k M := fun i => p i + t • (prev p i * nil c)

private theorem prev_step (c t : k) (p : Pt k M) (i : Fin M) :
    prev (step c t p) i * nil c = prev p i * nil c := by
  unfold prev
  split_ifs with h
  · rfl
  · rw [step, add_mul, smul_mul_assoc, mul_assoc, nil_sq, mul_zero, smul_zero, add_zero]

private theorem step_step (c s t : k) (p : Pt k M) :
    step c t (step c s p) = step c (s + t) p := by
  funext i
  change step c s p i + t • (prev (step c s p) i * nil c) = _
  rw [prev_step, step, step, add_smul, add_assoc]

private theorem step_zero (c : k) (p : Pt k M) : step c 0 p = p := by
  funext i
  simp [step]

/-- The coordinate which every step changes by its length. -/
private def ht (hM : 0 < M) (p : Pt k M) : k := p ⟨0, hM⟩ 1 0

private theorem ht_step (hM : 0 < M) (c t : k) (p : Pt k M) :
    ht hM (step c t p) = ht hM p + t := by
  simp [ht, step, prev, nil]

/-- The point of height zero on the line through `p` in the direction `c`. -/
private def foot (hM : 0 < M) (c : k) (p : Pt k M) : Pt k M := step c (-ht hM p) p

private theorem ht_foot (hM : 0 < M) (c : k) (p : Pt k M) : ht hM (foot hM c p) = 0 := by
  rw [foot, ht_step, add_neg_cancel]

private theorem step_foot (hM : 0 < M) (c : k) (p : Pt k M) :
    step c (ht hM p) (foot hM c p) = p := by
  rw [foot, step_step, neg_add_cancel, step_zero]

private theorem foot_step (hM : 0 < M) (c t : k) (p : Pt k M) :
    foot hM c (step c t p) = foot hM c p := by
  rw [foot, foot, step_step, ht_step]
  congr 1
  ring

private theorem foot_of_ht (hM : 0 < M) (c : k) {p : Pt k M} (h : ht hM p = 0) :
    foot hM c p = p := by
  rw [foot, h, neg_zero, step_zero]

/-! ### Sequences of steps do not close up -/

/-- The end of a sequence of steps. -/
private def walk (p : Pt k M) : List (k × k) → Pt k M
  | [] => p
  | s :: l => walk (step s.1 s.2 p) l

/-- The power series of a point. -/
private def ser (p : Pt k M) : PowerSeries (Matrix (Fin 2) (Fin 2) k) :=
  PowerSeries.mk fun n => if n = 0 then 1 else if h : n - 1 < M then p ⟨n - 1, h⟩ else 0

/-- The power series of a sequence of steps. -/
private noncomputable def gser : List (k × k) → PowerSeries (Matrix (Fin 2) (Fin 2) k)
  | [] => 1
  | s :: l => (1 + PowerSeries.C (s.2 • nil s.1) * PowerSeries.X) * gser l

private theorem coeff_ser_step (c t : k) (p : Pt k M) {n : ℕ} (hn : n ≤ M) :
    PowerSeries.coeff n (ser (step c t p)) =
      PowerSeries.coeff n (ser p * (1 + PowerSeries.C (t • nil c) * PowerSeries.X)) := by
  rw [mul_add, mul_one, ← mul_assoc, map_add]
  cases n with
  | zero => simp [ser]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
    have h : n < M := hn
    simp only [ser, PowerSeries.coeff_mk, Nat.add_sub_cancel, h, dite_true, step, prev,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [mul_smul_comm]
    by_cases h0 : n = 0
    · simp [h0]
    · have h1 : n - 1 < M := by omega
      simp [h0, h1]

private theorem coeff_congr {R : Type} [Ring R] {a b : PowerSeries R}
    (h : ∀ n ≤ M, PowerSeries.coeff n a = PowerSeries.coeff n b) (g : PowerSeries R) :
    ∀ n ≤ M, PowerSeries.coeff n (a * g) = PowerSeries.coeff n (b * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_antidiagonal.1 hx
  rw [h _ (by omega)]

private theorem coeff_walk (l : List (k × k)) : ∀ (p : Pt k M), ∀ n ≤ M,
    PowerSeries.coeff n (ser (walk p l)) = PowerSeries.coeff n (ser p * gser l) := by
  induction l with
  | nil => intro p n _; simp [walk, gser]
  | cons s l ih =>
    intro p n hn
    rw [walk, ih _ n hn, gser, ← mul_assoc]
    exact coeff_congr (a := ser (step s.1 s.2 p))
      (b := ser p * (1 + PowerSeries.C (s.2 • nil s.1) * PowerSeries.X))
      (fun m hm => coeff_ser_step s.1 s.2 p hm) (gser l) n hn

private theorem coeff_eq_zero_of_mul (p : Pt k M) {u : PowerSeries (Matrix (Fin 2) (Fin 2) k)}
    (h : ∀ n ≤ M, PowerSeries.coeff n (ser p * u) = 0) : ∀ n ≤ M, PowerSeries.coeff n u = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := h n hn
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, n) (by simp)] at h1
    · simpa [ser] using h1
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = n := by simpa using hab
      have : b < n := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact absurd (by simpa using hab') hne
        · omega
      rw [ih b this (by omega), mul_zero]

private theorem coeff_gser_mul (s : k × k) (g : PowerSeries (Matrix (Fin 2) (Fin 2) k)) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 + PowerSeries.C (s.2 • nil s.1) * PowerSeries.X) * g) =
      PowerSeries.coeff (n + 1) g + (s.2 • nil s.1) * PowerSeries.coeff n g := by
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

private theorem coeff_gser_high (l : List (k × k)) : ∀ n, l.length < n →
    PowerSeries.coeff n (gser l) = 0 := by
  induction l with
  | nil =>
    intro n hn
    rw [gser, PowerSeries.coeff_one, ite_eq_right (by simp at hn; omega)]
  | cons s l ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.length_cons] at hn
    rw [gser, coeff_gser_mul, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

private theorem coeff_gser_top (l : List (k × k)) : ∀ s : k × k,
    (∀ i ∈ s :: l, i.2 ≠ 0) → (s :: l).IsChain (fun i j => i.1 ≠ j.1) →
    ∃ a b : k, a ≠ 0 ∧ PowerSeries.coeff (l.length + 1) (gser (s :: l)) =
      !![s.1 * a, s.1 * b; a, b] := by
  induction l with
  | nil =>
    intro s h1 _
    refine ⟨s.2, -(s.2 * s.1), h1 s (by simp), ?_⟩
    rw [gser, coeff_gser_mul, gser]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nil, PowerSeries.coeff_one] <;> ring
  | cons s' l ih =>
    intro s h1 h2
    obtain ⟨a, b, ha, hab⟩ := ih s' (fun i hi => h1 i (by simp [hi])) h2.tail
    have h3 : s.1 ≠ s'.1 := (List.isChain_cons_cons.1 h2).1
    refine ⟨s.2 * (s'.1 - s.1) * a, s.2 * (s'.1 - s.1) * b,
      mul_ne_zero (mul_ne_zero (h1 s (by simp)) (sub_ne_zero.2 h3.symm)) ha, ?_⟩
    rw [gser, coeff_gser_mul, coeff_gser_high _ _ (by simp), List.length_cons, hab, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nil, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem walk_ne (p : Pt k M) {l : List (k × k)} (h0 : l ≠ []) (hl : l.length ≤ M)
    (h1 : ∀ i ∈ l, i.2 ≠ 0) (h2 : l.IsChain (fun i j => i.1 ≠ j.1)) : walk p l ≠ p := by
  intro h
  have h3 : ∀ n ≤ M, PowerSeries.coeff n (ser p * (gser l - 1)) = 0 := by
    intro n hn
    rw [mul_sub, mul_one, map_sub, ← coeff_walk l p n hn, h, sub_self]
  have h4 := coeff_eq_zero_of_mul p h3 l.length hl
  obtain ⟨s, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  obtain ⟨a, b, ha, hab⟩ := coeff_gser_top l s h1 h2
  rw [List.length_cons, map_sub, hab, PowerSeries.coeff_one, ite_eq_right (by omega),
    sub_zero] at h4
  exact ha (by simpa using congrFun (congrFun h4 1) 0)

end Points

/-! ### Blocks -/

section Blocks

variable {k : Type} [Field k] {M : ℕ} {Λ J : Type}

open Classical in
/-- The block of a point outside `H` with a direction: the line through the point in this
direction, or, when the point of height zero on this line is in `H`, a pair of lines through that
point. -/
private noncomputable def blk (hM : 0 < M) (γ : Λ → k) (e : Λ ≃ J × Bool) (H : Set (Pt k M))
    (x : {p // p ∉ H} × Λ) : Pt k M × (Λ ⊕ J) :=
  (foot hM (γ x.2) x.1.1,
    if foot hM (γ x.2) x.1.1 ∈ H then Sum.inr (e x.2).1 else Sum.inl x.2)

variable {hM : 0 < M} {γ : Λ → k} {e : Λ ≃ J × Bool} {H : Set (Pt k M)}

private theorem blk_jump {x x' : {p // p ∉ H} × Λ} (h : blk hM γ e H x = blk hM γ e H x')
    (hne : x ≠ x') :
    (x.2 = x'.2 ∧ ∃ t : k, t ≠ 0 ∧ step (γ x.2) t x.1.1 = x'.1.1) ∨
      (x.2 ≠ x'.2 ∧ ∃ t t' : k, t ≠ 0 ∧ t' ≠ 0 ∧
        step (γ x'.2) t' (step (γ x.2) t x.1.1) = x'.1.1) := by
  have h1 : foot hM (γ x.2) x.1.1 = foot hM (γ x'.2) x'.1.1 := congrArg Prod.fst h
  by_cases hc : x.2 = x'.2
  · refine Or.inl ⟨hc, ht hM x'.1.1 - ht hM x.1.1, ?_, ?_⟩
    · intro h0
      apply hne
      refine Prod.ext (Subtype.ext ?_) hc
      rw [← step_foot hM (γ x.2) x.1.1, h1, ← sub_eq_zero.1 h0, hc, step_foot]
    · rw [← step_foot hM (γ x'.2) x'.1.1, ← h1, foot, hc, step_step, ← hc]
      rw [ht_step]
      congr 1
      ring
  · refine Or.inr ⟨hc, -ht hM x.1.1, ht hM x'.1.1, ?_, ?_, ?_⟩
    · intro h0
      have h2 : foot hM (γ x.2) x.1.1 = x.1.1 := foot_of_ht hM _ (neg_eq_zero.1 h0)
      have h3 : foot hM (γ x.2) x.1.1 ∈ H := by
        by_contra h3
        have h4 := congrArg Prod.snd h
        simp only [blk, h3, ← h1, ite_false, Sum.inl.injEq] at h4
        exact hc h4
      exact x.1.2 (h2 ▸ h3)
    · intro h0
      have h2 : foot hM (γ x'.2) x'.1.1 = x'.1.1 := foot_of_ht hM _ h0
      have h3 : foot hM (γ x.2) x.1.1 ∈ H := by
        by_contra h3
        have h4 := congrArg Prod.snd h
        simp only [blk, h3, ← h1, ite_false, Sum.inl.injEq] at h4
        exact hc h4
      exact x'.1.2 (h2 ▸ h1 ▸ h3)
    · change step _ _ (foot hM (γ x.2) x.1.1) = _
      rw [h1, step_foot]

private theorem chain_walk (hγ : Function.Injective γ)
    (ν : List (({p // p ∉ H} × Λ) × ({p // p ∉ H} × Λ))) : ∀ v v' : {p // p ∉ H},
    Ch (blk hM γ e H) v v' ν → NB ν → ∃ l : List (k × k), walk v.1 l = v'.1 ∧
      (∀ i ∈ l, i.2 ≠ 0) ∧ l.IsChain (fun i j => i.1 ≠ j.1) ∧ ν.length ≤ l.length ∧
      l.length ≤ 2 * ν.length ∧ ∀ i ∈ l.head?, ∃ j ∈ ν.head?, i.1 = γ j.1.2 := by
  induction ν with
  | nil =>
    intro v v' h _
    exact ⟨[], congrArg Subtype.val h, by simp, List.IsChain.nil, by simp, by simp, by simp⟩
  | cons j ν ih =>
    intro v v' h hν
    obtain ⟨rfl, h1, h2⟩ := h
    obtain ⟨l, a1, a2, a3, a4, a5, a6⟩ :=
      ih _ _ h2 ⟨fun i hi => hν.1 i (by simp [hi]), hν.2.tail⟩
    have hhead : ∀ i ∈ l.head?, γ j.2.2 ≠ i.1 := by
      intro i hi
      obtain ⟨j', hj', hij⟩ := a6 i hi
      cases ν with
      | nil => simp at hj'
      | cons j'' ν =>
        obtain rfl : j'' = j' := by simpa using hj'
        rw [hij]
        intro e1
        exact (List.isChain_cons_cons.1 hν.2).1 (Prod.ext h2.1.symm (hγ e1))
    rcases blk_jump h1 (hν.1 j (by simp)) with ⟨hc, t, ht0, hs⟩ | ⟨hc, t, t', ht0, ht0', hs⟩
    · refine ⟨(γ j.1.2, t) :: l, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [walk, hs, a1]
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ht0
        · exact a2 i hi
      · refine List.isChain_cons.2 ⟨fun i hi => ?_, a3⟩
        change γ j.1.2 ≠ _
        rw [hc]
        exact hhead i hi
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · intro i hi
        obtain rfl : (γ j.1.2, t) = i := by simpa using hi
        exact ⟨j, by simp, rfl⟩
    · refine ⟨(γ j.1.2, t) :: (γ j.2.2, t') :: l, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [walk, walk, hs, a1]
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ht0
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact ht0'
          · exact a2 i hi
      · refine List.isChain_cons_cons.2 ⟨fun e1 => hc (hγ e1),
          List.isChain_cons.2 ⟨fun i hi => hhead i hi, a3⟩⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · intro i hi
        obtain rfl : (γ j.1.2, t) = i := by simpa using hi
        exact ⟨j, by simp, rfl⟩

/-- Nonempty closed chains of blocks without backtracking are long. -/
private theorem blk_girth (hγ : Function.Injective γ) {n₀ : ℕ} (hn : 2 * n₀ ≤ M)
    (v : {p // p ∉ H}) (ν : List (({p // p ∉ H} × Λ) × ({p // p ∉ H} × Λ)))
    (h : Ch (blk hM γ e H) v v ν) (h' : NB ν) (h0 : ν ≠ []) : n₀ < ν.length := by
  by_contra hlt
  obtain ⟨l, a1, a2, a3, a4, a5, -⟩ := chain_walk hγ ν v v h h'
  have := List.length_pos_iff.2 h0
  exact walk_ne v.1 (l := l) (by
    rintro rfl
    exact h0 (List.length_eq_zero_iff.1 (Nat.le_zero.1 a4))) (by omega) a2 a3 a1

variable [Fintype k] [CharP k 2]

open Classical in
private theorem line_sum (hH : ∀ p ∈ H, ht hM p = 0) {r : Pt k M → k}
    (hr : ∀ (c : k) (p : Pt k M), ∑ t : k, r (step c t p) = 0) (c : k) (a : Pt k M) :
    ∑ v : {p // p ∉ H}, (if foot hM c v.1 = a then r v.1 else 0) =
      if a ∈ H then r a else 0 := by
  by_cases h0 : ht hM a = 0
  · have h1 : ∑ v : {p // p ∉ H}, (if foot hM c v.1 = a then r v.1 else 0) =
        ∑ t : k, if step c t a ∈ H then 0 else r (step c t a) := by
      have h2 : ∀ t : k, (if step c t a ∈ H then 0 else r (step c t a)) =
          if step c t a ∉ H then r (step c t a) else 0 := fun t => by
        split_ifs <;> rfl
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun t _ => h2 t, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun t ht => ⟨step c t a, (Finset.mem_filter.1 ht).2⟩) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [foot_step, foot_of_ht hM c h0]⟩
      · intro t _ t' _ htt
        have := congrArg (fun v : {p // p ∉ H} => ht hM v.1) htt
        simpa [ht_step] using this
      · intro v hv
        have hv' := (Finset.mem_filter.1 hv).2
        have h2 : step c (ht hM v.1) a = v.1 := by rw [← hv', step_foot]
        exact ⟨ht hM v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h2]; exact v.2⟩,
          Subtype.ext h2⟩
      · intro t _; rfl
    have h2 : ∑ t : k, (if step c t a ∈ H then r (step c t a) else 0) =
        if a ∈ H then r a else 0 := by
      rw [Finset.sum_eq_single 0, step_zero]
      · intro t _ ht0
        refine ite_eq_right fun h => ht0 ?_
        have := hH _ h
        rwa [ht_step, h0, zero_add] at this
      · simp
    have h3 : ∑ t : k, (if step c t a ∈ H then 0 else r (step c t a)) +
        ∑ t : k, (if step c t a ∈ H then r (step c t a) else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ => ?_).trans (hr c a)
      split_ifs <;> simp
    rw [h1, ← h2]
    exact CharTwo.add_eq_zero.1 h3
  · rw [ite_eq_right fun h => h0 (hH a h)]
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => h0 ?_
    rw [← h, ht_foot]

open Classical in
private theorem blk_sum [Fintype Λ] (hH : ∀ p ∈ H, ht hM p = 0) {r : Pt k M → k}
    (hr : ∀ (c : k) (p : Pt k M), ∑ t : k, r (step c t p) = 0) (f : Pt k M × (Λ ⊕ J)) :
    ∑ x : {p // p ∉ H} × Λ, (if blk hM γ e H x = f then r x.1.1 else 0) = 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  obtain ⟨a, d | j⟩ := f
  · by_cases ha : a ∈ H
    · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ => ite_eq_right fun h => ?_
      have h1 : foot hM (γ c) v.1 = a := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [blk, h1, ha] at h2
    · rw [Finset.sum_eq_single d]
      · have := line_sum (hM := hM) hH hr (γ d) a
        rw [ite_eq_right ha] at this
        refine (Finset.sum_congr rfl fun v _ => ?_).trans this
        have : blk hM γ e H (v, d) = (a, Sum.inl d) ↔ foot hM (γ d) v.1 = a := by
          constructor
          · exact fun h => congrArg Prod.fst h
          · intro h
            simp [blk, h, ha]
        simp only [this]
      · intro c _ hc
        refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => ?_
        have h1 : foot hM (γ c) v.1 = a := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [blk, h1, ha, ite_false, Sum.inl.injEq] at h2
        exact hc h2
      · simp
  · by_cases ha : a ∈ H
    · have key : ∀ c, ∑ v : {p // p ∉ H},
          (if blk hM γ e H (v, c) = (a, Sum.inr j) then r v.1 else 0) =
            if (e c).1 = j then r a else 0 := by
        intro c
        by_cases hc : (e c).1 = j
        · rw [ite_eq_left hc]
          have := line_sum (hM := hM) hH hr (γ c) a
          rw [ite_eq_left ha] at this
          rw [← this]
          refine Finset.sum_congr rfl fun v _ => ?_
          have : blk hM γ e H (v, c) = (a, Sum.inr j) ↔ foot hM (γ c) v.1 = a := by
            constructor
            · exact fun h => congrArg Prod.fst h
            · intro h
              simp [blk, h, ha, hc]
          simp only [this]
        · rw [ite_eq_right hc]
          refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hc ?_
          have h1 : foot hM (γ c) v.1 = a := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simpa [blk, h1, ha] using h2
      simp only [key]
      have : Finite J := Finite.of_surjective (fun c => (e c).1)
        (Prod.fst_surjective.comp e.surjective)
      have := Fintype.ofFinite J
      rw [Fintype.sum_equiv e _ (fun x : J × Bool => if x.1 = j then r a else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp [CharTwo.add_self_eq_zero]
    · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v _ => ite_eq_right fun h => ?_
      have h1 : foot hM (γ c) v.1 = a := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [blk, h1, ha] at h2

end Blocks

/-! ### Holes and interpolation -/

section Holes

variable {k : Type} [Field k] {M : ℕ}

/-- The coordinates other than the height. -/
private abbrev Idx (hM : 0 < M) : Type :=
  {i : Fin M × Fin 2 × Fin 2 // i ≠ (⟨0, hM⟩, 1, 0)}

/-- The point of height zero whose other coordinates are given. -/
private def hole (hM : 0 < M) (A : Finset k) (o : Idx hM → A) : Pt k M := fun i =>
  Matrix.of fun a b => if h : (i, a, b) ≠ (⟨0, hM⟩, 1, 0) then (o ⟨(i, a, b), h⟩ : k) else 0

private theorem hole_apply (hM : 0 < M) (A : Finset k) (o : Idx hM → A) (i : Idx hM) :
    hole hM A o i.1.1 i.1.2.1 i.1.2.2 = o i := by
  obtain ⟨⟨i, a, b⟩, h⟩ := i
  simp only [hole, Matrix.of_apply]
  rw [dite_eq_left h]

private theorem ht_hole (hM : 0 < M) (A : Finset k) (o : Idx hM → A) : ht hM (hole hM A o) = 0 := by
  simp [ht, hole]

private theorem hole_inj (hM : 0 < M) (A : Finset k) : Function.Injective (hole hM A) := by
  intro o o' h
  funext i
  have := congrFun (congrFun (congrFun h i.1.1) i.1.2.1) i.1.2.2
  rw [hole_apply, hole_apply] at this
  exact Subtype.ext this

variable [DecidableEq k]

/-- The interpolation function of a hole: a product of Lagrange basis polynomials for the set `A`,
one for each coordinate other than the height. -/
private noncomputable def lag (hM : 0 < M) (A : Finset k) (o : Idx hM → A) (p : Pt k M) : k :=
  ∏ i : Idx hM, (Lagrange.basis A id (o i : k)).eval (p i.1.1 i.1.2.1 i.1.2.2)

private theorem lag_hole (hM : 0 < M) (A : Finset k) (o o' : Idx hM → A) :
    lag hM A o (hole hM A o') = if o = o' then 1 else 0 := by
  unfold lag
  simp only [hole_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ =>
      Lagrange.eval_basis_self (v := id) Function.injective_id.injOn (o i).2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact Lagrange.eval_basis_of_ne (v := id) (fun e => hi (Subtype.ext e)) (o' i).2

open Polynomial in
private theorem lag_step (hM : 0 < M) (A : Finset k) (o : Idx hM → A) (c : k) (p : Pt k M) :
    ∃ f : k[X], f.natDegree ≤ (4 * M - 1) * (A.card - 1) ∧
      ∀ t, lag hM A o (step c t p) = f.eval t := by
  refine ⟨∏ i : Idx hM, (Lagrange.basis A id (o i : k)).comp
    (C (p i.1.1 i.1.2.1 i.1.2.2) + C ((prev p i.1.1 * nil c) i.1.2.1 i.1.2.2) * X), ?_, ?_⟩
  · refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (A.card - 1) fun i _ => ?_).trans ?_
    · refine natDegree_comp_le.trans ?_
      rw [Lagrange.natDegree_basis (v := id) Function.injective_id.injOn (o i).2]
      calc (A.card - 1) * _ ≤ (A.card - 1) * 1 := Nat.mul_le_mul_left _ (by compute_degree)
        _ = A.card - 1 := mul_one _
    · rw [smul_eq_mul, Finset.card_univ]
      refine Nat.mul_le_mul_right _ (le_of_eq ?_)
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp only [Fintype.card_prod, Fintype.card_fin]
      omega
  · intro t
    rw [eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_comp]
    congr 1
    rw [eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm]
    rfl

variable [Fintype k]

omit [DecidableEq k] in
open Polynomial in
private theorem sum_eval_eq_zero {f : k[X]} (hf : f.natDegree < Fintype.card k - 1) :
    ∑ t, f.eval t = 0 := by
  simp only [eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ i, mul_zero]
  have := Finset.mem_range.1 hi
  omega

private theorem lag_line (hM : 0 < M) (A : Finset k)
    (hA : 2 * ((4 * M - 1) * (A.card - 1)) < Fintype.card k - 1) (o o' : Idx hM → A) (c : k)
    (p : Pt k M) : ∑ t, lag hM A o (step c t p) * lag hM A o' (step c t p) = 0 := by
  obtain ⟨f, h1, h2⟩ := lag_step hM A o c p
  obtain ⟨g, h3, h4⟩ := lag_step hM A o' c p
  simp only [h2, h4, ← Polynomial.eval_mul]
  refine sum_eval_eq_zero (lt_of_le_of_lt Polynomial.natDegree_mul_le ?_)
  omega

private theorem lag_all [CharP k 2] (hM : 0 < M) (A : Finset k) (o o' : Idx hM → A) :
    ∑ p, lag hM A o p * lag hM A o' p = 0 := by
  let u : Pt k M := fun i => Matrix.of fun a b => if (i, a, b) = (⟨0, hM⟩, 1, 0) then 1 else 0
  have hu : ∀ o (p : Pt k M), lag hM A o (p + u) = lag hM A o p := by
    intro o p
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (p + u) i.1.1 i.1.2.1 i.1.2.2 = p i.1.1 i.1.2.1 i.1.2.2 := by
      have h := i.2
      change _ + (if (i.1.1, i.1.2.1, i.1.2.2) = _ then (1 : k) else 0) = _
      rw [ite_eq_right h, add_zero]
    rw [this]
  refine Finset.sum_involution (fun p _ => p + u) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro p _
    rw [hu, hu, CharTwo.add_self_eq_zero]
  · intro p _ _ h
    have h1 : u = 0 := by simpa using h
    have := congrFun (congrFun (congrFun h1 ⟨0, hM⟩) 1) 0
    simp [u] at this
  · intro p _
    have : u + u = 0 := by
      funext i
      ext a b
      exact CharTwo.add_self_eq_zero _
    rw [add_assoc, this, add_zero]

open Classical in
private theorem lag_sum [CharP k 2] (hM : 0 < M) (A : Finset k) {H : Set (Pt k M)}
    (hH : ∀ p, p ∈ H ↔ ∃ o, hole hM A o = p) (o o' : Idx hM → A) [Decidable (o = o')] :
    ∑ v : {p // p ∉ H}, lag hM A o v.1 * lag hM A o' v.1 = if o = o' then 1 else 0 := by
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun p => p ∈ H)
    (fun p => lag hM A o p * lag hM A o' p)
  rw [lag_all] at h1
  refine (CharTwo.add_eq_zero.1 h1).symm.trans ?_
  let g : (Idx hM → A) → {p // p ∈ H} := fun o => ⟨hole hM A o, (hH _).2 ⟨o, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => hole_inj hM A (congrArg Subtype.val hab), fun x => ?_⟩
    obtain ⟨a, ha⟩ := (hH _).1 x.2
    exact ⟨a, Subtype.ext ha⟩
  refine (Fintype.sum_bijective g hg
    (fun o'' => lag hM A o (hole hM A o'') * lag hM A o' (hole hM A o'')) _
    (fun _ => rfl)).symm.trans ?_
  simp only [lag_hole]
  rw [Finset.sum_eq_single o]
  · simp [eq_comm]
  · intro b _ hb
    simp [hb.symm]
  · simp

end Holes

/-! ### The design -/

open Classical in
private theorem design_aux {k : Type} [Field k] [Fintype k] [CharP k 2] {M m l j n₀ : ℕ}
    (hM : 0 < M) (hMn : 2 * n₀ ≤ M) (hm : m + 1 = 4 * M)
    (hq : Fintype.card k = 2 ^ (m * m + m + 2)) {Λ : Type} [Fintype Λ] (γ : Λ ↪ k)
    (e : Λ ≃ Fin j × Bool) (hl : 2 ^ (m * m + m + 1) < l) :
    ∃ (V F O : Type) (_ : Fintype V) (_ : Fintype O) (β : V × Λ → F) (x : V → O → k),
    (∀ v ν, Ch β v v ν → NB ν → ν ≠ [] → n₀ < ν.length) ∧
    (∀ o o', ∑ v, x v o * x v o' = if o = o' then 1 else 0) ∧
    (∀ f o o', ∑ e : V × Λ, (if β e = f then x e.1 o * x e.1 o' else 0) = 0) ∧
    Fintype.card V < Fintype.card O * l ^ 2 := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset k))
    (n := 2 ^ (m * m + 1)) (by
      rw [Finset.card_univ, hq]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨H, hH'⟩ : ∃ H : Set (Pt k M), ∀ p, p ∈ H ↔ ∃ o, hole hM A o = p :=
    ⟨Set.range (hole hM A), fun p => Iff.rfl⟩
  have hH : ∀ p ∈ H, ht hM p = 0 := by
    intro p hp
    obtain ⟨o, rfl⟩ := (hH' p).1 hp
    exact ht_hole hM A o
  have hdeg : 2 * ((4 * M - 1) * (A.card - 1)) < Fintype.card k - 1 := by
    rw [hq, hA, ← hm, Nat.add_sub_cancel]
    have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ (m * m + m + 2) = 2 ^ (m * m + 1) * (2 * 2 ^ m) := by ring
    have h3 : 1 ≤ 2 ^ (m * m + 1) := Nat.one_le_two_pow
    rw [h2]
    generalize 2 ^ (m * m + 1) = s at h3 ⊢
    generalize 2 ^ m = P at h1 ⊢
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨P, rfl⟩ : ∃ P', P = P' + m + 1 := ⟨P - m - 1, by omega⟩
    have : (s + 1) * (2 * (P + m + 1)) =
        2 * (m * s) + 2 * (s * P) + 2 * s + 2 * P + 2 * m + 2 := by
      ring
    rw [this, Nat.add_sub_cancel]
    omega
  refine ⟨{p // p ∉ H}, Pt k M × (Λ ⊕ Fin j), Idx hM → A, inferInstance, inferInstance,
    blk hM γ e H, fun v o => lag hM A o v.1, ?_, ?_, ?_, ?_⟩
  · intro v ν h1 h2 h3
    exact blk_girth γ.injective hMn v ν h1 h2 h3
  · intro o o'
    convert lag_sum hM A hH' o o'
  · intro f o o'
    convert blk_sum hH (r := fun p => lag hM A o p * lag hM A o' p)
      (fun c p => lag_line hM A hdeg o o' c p) f
  · have h1 : Fintype.card (Pt k M) = 2 ^ ((m * m + m + 2) * (m + 1)) := by
      have : Fintype.card (Pt k M) = Fintype.card (Fin M → Fin 2 → Fin 2 → k) :=
        Fintype.card_congr (Equiv.refl _)
      rw [this]
      simp only [Fintype.card_fun, Fintype.card_fin, hq]
      rw [← pow_mul, ← pow_mul, ← pow_mul, hm]
      congr 1
      ring
    have h2 : Fintype.card (Idx hM → A) = 2 ^ ((m * m + 1) * m) := by
      rw [Fintype.card_fun, Fintype.card_coe, hA, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [show M * (2 * 2) - 1 = m by omega, ← pow_mul]
    have h3 : Fintype.card {p // p ∉ H} = Fintype.card (Pt k M) - Fintype.card (Idx hM → A) := by
      rw [Fintype.card_subtype_compl]
      congr 1
      let g : (Idx hM → A) → {p // p ∈ H} := fun o => ⟨hole hM A o, (hH' _).2 ⟨o, rfl⟩⟩
      refine (Fintype.card_of_bijective (f := g) ⟨fun a b hab =>
        hole_inj hM A (congrArg Subtype.val hab), fun x => ?_⟩).symm
      obtain ⟨a, ha⟩ := (hH' _).1 x.2
      exact ⟨a, Subtype.ext ha⟩
    have h4 : Fintype.card (Pt k M) ≤ Fintype.card (Idx hM → A) * l ^ 2 := by
      calc Fintype.card (Pt k M) = 2 ^ ((m * m + 1) * m) * (2 ^ (m * m + m + 1)) ^ 2 := by
            rw [h1]; ring
        _ ≤ Fintype.card (Idx hM → A) * l ^ 2 := by
            rw [h2]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl.le 2)
    have h5 : 0 < Fintype.card (Idx hM → A) := by rw [h2]; positivity
    have h6 : 0 < Fintype.card (Pt k M) := by rw [h1]; positivity
    rw [h3]
    omega

open Classical in
/-- Points, blocks and vectors such that closed chains are long, with one relation for every
block, the identity as a sum over all points, and few points compared with the dimension. -/
private theorem design (n₀ : ℕ) : ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k 2)
    (l : ℕ) (_ : Fact l.Prime) (V F O : Type) (_ : Fintype V) (_ : Fintype O)
    (β : V × Option (ZMod l) → F) (x : V → O → k), Odd l ∧
    (∀ v ν, Ch β v v ν → NB ν → ν ≠ [] → n₀ < ν.length) ∧
    (∀ o o', ∑ v, x v o * x v o' = if o = o' then 1 else 0) ∧
    (∀ f o o', ∑ e : V × Option (ZMod l), (if β e = f then x e.1 o * x e.1 o' else 0) = 0) ∧
    Fintype.card V < Fintype.card O * l ^ 2 := by
  obtain ⟨M, hM, hMn⟩ : ∃ M, 0 < M ∧ 2 * n₀ ≤ M := ⟨2 * n₀ + 1, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 * M := ⟨4 * M - 1, by omega⟩
  obtain ⟨k, _, _, _, hq⟩ : ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : CharP k 2),
      Fintype.card k = 2 ^ (m * m + m + 2) := by
    let _ := Fintype.ofFinite (GaloisField 2 (m * m + m + 2))
    refine ⟨GaloisField 2 (m * m + m + 2), inferInstance, inferInstance, inferInstance, ?_⟩
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega)]
  obtain ⟨l, hl, hl1, hl2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (m * m + m + 1)) (by simp)
  have hq2 : 2 * 2 ^ (m * m + m + 1) = 2 ^ (m * m + m + 2) := by rw [pow_succ _ (_ + 1)]; ring
  rw [hq2] at hl2
  have hl3 : 2 < l := by
    refine lt_of_le_of_lt ?_ hl1
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  have hl4 : l < 2 ^ (m * m + m + 2) := by
    refine lt_of_le_of_ne hl2 fun h => ?_
    have : Even l := by rw [h, ← hq2]; exact even_two_mul _
    exact (Nat.not_even_iff_odd.2 hodd) this
  have : Fact l.Prime := ⟨hl⟩
  have hcardΛ : Fintype.card (Option (ZMod l)) = l + 1 := by
    rw [Fintype.card_option, ZMod.card]
  obtain ⟨γ⟩ : Nonempty (Option (ZMod l) ↪ k) :=
    Function.Embedding.nonempty_of_card_le (by rw [hcardΛ, hq]; exact hl4)
  obtain ⟨j, hj⟩ := id hodd
  have e : Option (ZMod l) ≃ Fin (j + 1) × Bool := Fintype.equivOfCardEq (by
    rw [hcardΛ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega)
  obtain ⟨V, F, O, _, _, β, x, h⟩ := design_aux hM hMn hm hq γ e hl1
  exact ⟨k, inferInstance, inferInstance, inferInstance, l, inferInstance, V, F, O, inferInstance,
    inferInstance, β, x, hodd, h⟩

/-! ### Free actions of a finite group on an infinite set -/

section FreeAct

variable {H X : Type} [AddCommGroup H]

/-- An action of `H` by permutations without fixed points. -/
private structure Fr (S : H → Equiv.Perm X) : Prop where
  add : ∀ h h', S (h + h') = S h * S h'
  free : ∀ h x, S h x = x → h = 0

private theorem Fr.zero {S : H → Equiv.Perm X} (hS : Fr S) : S 0 = 1 := by
  have := hS.add 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

private theorem Fr.exists_equiv [Finite H] [Infinite X] {S : H → Equiv.Perm X} (hS : Fr S) :
    ∃ E : X × H ≃ X, ∀ h x h', S h (E (x, h')) = E (x, h + h') := by
  let r : Setoid X :=
    { r := fun x y => ∃ h, S h x = y
      iseqv := by
        refine ⟨fun x => ⟨0, by rw [hS.zero]; rfl⟩, ?_, ?_⟩
        · rintro x _ ⟨h, rfl⟩
          refine ⟨-h, ?_⟩
          rw [← Equiv.Perm.mul_apply, ← hS.add, neg_add_cancel, hS.zero]
          rfl
        · rintro x _ _ ⟨h, rfl⟩ ⟨h', rfl⟩
          exact ⟨h' + h, by rw [hS.add]; rfl⟩ }
  let f : Quotient r × H → X := fun q => S q.2 q.1.out
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, h⟩ ⟨b, h'⟩ hab
      have hab' : S h a.out = S h' b.out := hab
      have e1 : S (-h' + h) a.out = b.out := by
        rw [hS.add, Equiv.Perm.mul_apply, hab', ← Equiv.Perm.mul_apply, ← hS.add,
          neg_add_cancel, hS.zero]
        rfl
      have e2 : a = b := by
        rw [← a.out_eq, ← b.out_eq]
        exact Quotient.sound ⟨_, e1⟩
      subst e2
      have := hS.free _ _ e1
      rw [neg_add_eq_zero] at this
      rw [this]
    · intro x
      obtain ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk r x))
      exact ⟨(Quotient.mk r x, h), hh⟩
  let E := Equiv.ofBijective f hf
  have hc : Cardinal.mk X = Cardinal.mk (Quotient r) * Cardinal.mk H := by
    rw [← Cardinal.mk_congr E]
    simp
  have hH : Cardinal.mk H < Cardinal.aleph0 := Cardinal.mk_lt_aleph0
  have hH0 : Cardinal.mk H ≠ 0 := Cardinal.mk_ne_zero H
  have hX : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
  have hQ : Cardinal.aleph0 ≤ Cardinal.mk (Quotient r) := by
    by_contra h
    rw [hc] at hX
    exact absurd (Cardinal.mul_lt_aleph0 (not_le.1 h) hH) (not_lt.2 hX)
  rw [Cardinal.mul_eq_left hQ (hH.le.trans hQ) hH0] at hc
  obtain ⟨g⟩ := Cardinal.eq.1 hc
  refine ⟨(Equiv.prodCongr g (Equiv.refl H)).trans E, ?_⟩
  intro h x h'
  change S h (S h' (g x).out) = S (h + h') (g x).out
  rw [hS.add]
  rfl

private theorem Fr.conj [Finite H] [Infinite X] {S S' : H → Equiv.Perm X} (hS : Fr S)
    (hS' : Fr S') : ∃ t : Equiv.Perm X, ∀ h, t⁻¹ * S' h * t = S h := by
  obtain ⟨E, hE⟩ := hS.exists_equiv
  obtain ⟨E', hE'⟩ := hS'.exists_equiv
  refine ⟨E.symm.trans E', fun h => ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := E.surjective x
  change S' h (E' (E.symm (E (a, b)))) = E' (E.symm (S h (E (a, b))))
  rw [hE, E.symm_apply_apply, E.symm_apply_apply, hE']

end FreeAct

/-! ### Character idempotents -/

section Chars

variable {K A H : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup H] [Fintype H]

/-- The sum of `f h • T h` over `H`. -/
private def cs (T : H → A) (f : AddChar H K) : A := ∑ h, f h • T h

private theorem mul_cs {T : H → A} (hT : ∀ h h', T (h + h') = T h * T h') (f : AddChar H K)
    (h : H) : T h * cs T f = f (-h) • cs T f := by
  rw [cs, Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft h) _ _ fun h' => ?_
  rw [mul_smul_comm, ← hT, smul_smul, ← AddChar.map_add_eq_mul]
  simp

private theorem cs_mul {T : H → A} (hT : ∀ h h', T (h + h') = T h * T h') (f : AddChar H K)
    (h : H) : cs T f * T h = f (-h) • cs T f := by
  rw [← mul_cs hT, cs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← hT, ← hT, add_comm]

private theorem cs_mul_cs {T : H → A} (hT : ∀ h h', T (h + h') = T h * T h')
    (hH : (Fintype.card H : K) = 1) (f g : AddChar H K) :
    cs T f * cs T g = if f = g then cs T g else 0 := by
  have h1 : cs T f * cs T g = (∑ h, f h * g (-h)) • cs T g := by
    rw [cs, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_mul_assoc, mul_cs hT, smul_smul]
  have h2 : ∑ h, f h * g (-h) = ∑ h, (f - g) h := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [AddChar.sub_apply]
  classical
  rw [h1, h2, AddChar.sum_eq_ite, hH]
  by_cases h : f = g
  · simp [h]
  · simp [h, sub_eq_zero]

end Chars

/-! ### The operators -/

section Oper

variable {K M V O : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype V] [Fintype O]
  [DecidableEq O] (x : V → O → K) (s : V → O) (a b : V → Module.End K M) (e : Module.End K M)

/-- An operator on the functions from `O` to `M`, which is injective when it has the left inverse
below. -/
private def opB (y : O → M) (o : O) : M :=
  ∑ v, (if s v = o then b v (∑ o', x v o' • y o') else 0) + (y o - e (y o))

/-- An operator in the opposite direction, a left inverse of the previous one under the conditions
below. -/
private def opA (y : O → M) (o : O) : M := ∑ v, x v o • a v (y (s v)) + (y o - e (y o))

variable {x s a b e}

private theorem opA_opB (hab : ∀ v v', s v = s v' → v ≠ v' → a v * b v' = 0)
    (hx : ∀ o o', ∑ v, (x v o * x v o') • (a v * b v) = if o = o' then e else 0)
    (hae : ∀ v, a v * e = a v) (heb : ∀ v, e * b v = b v) (hee : e * e = e) (y : O → M) :
    opA x s a e (opB x s b e y) = y := by
  classical
  have h1 : ∀ v, a v (opB x s b e y (s v)) = (a v * b v) (∑ o', x v o' • y o') := by
    intro v
    rw [opB, map_add, map_sub, ← mul_apply_eq_comp (a v) e, hae, sub_self, add_zero, map_sum,
      Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      split_ifs with h
      · rw [← mul_apply_eq_comp, hab v v' h.symm hv'.symm, LinearMap.zero_apply]
      · exact map_zero _
    · simp
  have h2 : ∀ o, opB x s b e y o - e (opB x s b e y o) = y o - e (y o) := by
    intro o
    have h3 : e (∑ v, (if s v = o then b v (∑ o', x v o' • y o') else 0)) =
        ∑ v, (if s v = o then b v (∑ o', x v o' • y o') else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rw [← mul_apply_eq_comp, heb]
      · exact map_zero _
    rw [opB, map_add, h3, map_sub, ← mul_apply_eq_comp, hee, sub_self, add_zero]
    abel
  funext o
  rw [opA, h2]
  simp only [h1]
  have h4 : ∑ v, x v o • (a v * b v) (∑ o', x v o' • y o') = e (y o) := by
    have h5 : ∀ v, x v o • (a v * b v) (∑ o', x v o' • y o') =
        ∑ o', ((x v o * x v o') • (a v * b v)) (y o') := by
      intro v
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun o' _ => ?_
      rw [map_smul, smul_smul, LinearMap.smul_apply]
    simp only [h5]
    rw [Finset.sum_comm]
    have h6 : ∀ o', ∑ v, ((x v o * x v o') • (a v * b v)) (y o') =
        (if o = o' then e else 0) (y o') := by
      intro o'
      rw [← hx, LinearMap.sum_apply]
    simp only [h6]
    rw [Finset.sum_eq_single o]
    · simp
    · intro o' _ h
      simp [h.symm]
    · simp
  rw [h4]
  abel

private theorem opB_not_surjective (hab : ∀ v v', s v = s v' → v ≠ v' → a v * b v' = 0)
    (hx : ∀ o o', ∑ v, (x v o * x v o') • (a v * b v) = if o = o' then e else 0)
    (hae : ∀ v, a v * e = a v) (heb : ∀ v, e * b v = b v) (hee : e * e = e) (o₀ : O) (w : M)
    (hw : w ≠ 0) (hew : e w = w) (haw : ∀ v, s v = o₀ → a v w = 0) :
    ¬ Function.Surjective (opB x s b e) := by
  intro h
  obtain ⟨y, hy⟩ := h (Pi.single o₀ w)
  have h1 := opA_opB hab hx hae heb hee y
  rw [hy] at h1
  have h2 : opA x s a e (Pi.single o₀ w) = 0 := by
    funext o
    rw [opA, Finset.sum_eq_zero, zero_add]
    · by_cases ho : o = o₀
      · subst ho
        simp [hew]
      · simp [ho]
    · intro v _
      by_cases hv : s v = o₀
      · rw [hv, Pi.single_eq_same, haw v hv, smul_zero]
      · simp [hv]
  rw [h2] at h1
  have h3 := congrFun hy o₀
  rw [← h1, Pi.single_eq_same] at h3
  apply hw
  rw [← h3, opB]
  simp

end Oper

/-! ### Translations -/

section Trans

variable {K G : Type} [Field K] [Group G]

variable (K) in
/-- The right translation action on functions. -/
private def rt : G →* Module.End K (G → K) where
  toFun g :=
    { toFun := fun x h => x (h * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext1 x
    funext h
    exact congrArg x (mul_one h)
  map_mul' g g' := by
    ext1 x
    funext h
    exact congrArg x (mul_assoc h g g').symm

private theorem rt_apply (g : G) (x : G → K) (h : G) : rt K g x h = x (h * g) := rfl

variable [TopologicalSpace K]

/-- Continuous operators which commute with the left translations. -/
private structure Good (r : Module.End K (G → K)) : Prop where
  cont : Continuous fun x : G → K => r x
  equi : ∀ (g : G) (x : G → K), r (fun h => x (g⁻¹ * h)) = fun h => r x (g⁻¹ * h)

private theorem good_rt (g : G) : Good (rt K g) := by
  refine ⟨?_, ?_⟩
  · exact continuous_pi fun h => continuous_apply (h * g)
  · intro g' x
    funext h
    simp only [rt_apply, mul_assoc]

private theorem Good.mul {r r' : Module.End K (G → K)} (h : Good r) (h' : Good r') :
    Good (r * r') := by
  refine ⟨h.cont.comp h'.cont, ?_⟩
  intro g x
  rw [mul_apply_eq_comp, h'.equi, h.equi]
  rfl

private theorem Good.smul [ContinuousMul K] {r : Module.End K (G → K)} (h : Good r) (c : K) :
    Good (c • r) := by
  refine ⟨?_, ?_⟩
  · exact continuous_pi fun h' => continuous_const.mul ((continuous_apply h').comp h.cont)
  · intro g x
    rw [LinearMap.smul_apply, h.equi]
    rfl

private theorem Good.sum [ContinuousAdd K] {ι : Type} (t : Finset ι)
    {r : ι → Module.End K (G → K)} (h : ∀ i, Good (r i)) : Good (∑ i ∈ t, r i) := by
  refine ⟨?_, ?_⟩
  · simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun i _ => (h i).cont
  · intro g x
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun i _ => (h i).equi g x]
    funext h'
    simp only [Finset.sum_apply]

/-- The operator on functions with values in `O → K` is continuous and commutes with the left
translations when its coefficients are and do. -/
private theorem opB_good [IsTopologicalRing K]
    {V O : Type} [Fintype V] [Fintype O] [DecidableEq O] (x : V → O → K) (s : V → O)
    (b : V → Module.End K (G → K)) (e : Module.End K (G → K)) (hb : ∀ v, Good (b v))
    (he : Good e) :
    (Continuous fun y : G → O → K => fun g o => opB x s b e (fun o' g' => y g' o') o g) ∧
      ∀ (g : G) (y : G → O → K),
        (fun h o => opB x s b e (fun o' g' => y (g⁻¹ * g') o') o h) =
          fun h o => opB x s b e (fun o' g' => y g' o') o (g⁻¹ * h) := by
  have hc : ∀ o, Continuous fun y : G → O → K => fun g => y g o := fun o =>
    continuous_pi fun g => (continuous_apply o).comp (continuous_apply g)
  constructor
  · refine continuous_pi fun g => continuous_pi fun o => ?_
    refine (continuous_apply g).comp (f := fun y : G → O → K =>
      opB x s b e (fun o' g' => y g' o') o) ?_
    unfold opB
    refine Continuous.add (continuous_finsetSum _ fun v _ => ?_)
      ((hc o).sub (he.cont.comp (hc o)))
    split_ifs
    · refine (hb v).cont.comp (continuous_finsetSum _ fun o' _ => ?_)
      exact continuous_pi fun g' => continuous_const.mul ((continuous_apply g').comp (hc o'))
    · exact continuous_const
  · intro g y
    funext h o
    have h1 : ∀ v, (∑ o', x v o' • fun g' => y (g⁻¹ * g') o') =
        fun g' => (∑ o', x v o' • fun g' => y g' o') (g⁻¹ * g') := by
      intro v
      funext g'
      simp [Finset.sum_apply]
    have h2 : ∀ o, e (fun g' => y (g⁻¹ * g') o) = fun g' => e (fun g' => y g' o) (g⁻¹ * g') :=
      fun o => he.equi g fun g' => y g' o
    simp only [opB, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, h2]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [h1, (hb v).equi]
    · rfl

end Trans

/-! ### The cellular automaton -/

section Automaton

variable {l : ℕ} {K N : Type} [Field K] [Group N]

/-- The set on which the group of all permutations acts. -/
private abbrev Sp (N : Type) (l : ℕ) : Type := N × ℕ × (ZMod l × ZMod l) × ZMod l

/-- The group `N` acts on the first factor. -/
private def actN (l : ℕ) (N : Type) [Group N] : N →* Equiv.Perm (Sp N l) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_assoc]

/-- Translation of the last factor. -/
private def actZ (N : Type) (c : ZMod l) : Equiv.Perm (Sp N l) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight c)))

/-- Translation of the third factor. -/
private def actQ (N : Type) (a : ZMod l × ZMod l) : Equiv.Perm (Sp N l) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _)))

/-- The pairing of two vectors. -/
private def dot (u a : ZMod l × ZMod l) : ZMod l := u.1 * a.1 + u.2 * a.2

/-- The action of a copy of the plane in `N`, together with the translations of the last factor. -/
private def actV (R : Multiplicative (ZMod l × ZMod l) →* N) (h : (ZMod l × ZMod l) × ZMod l) :
    Equiv.Perm (Sp N l) := actN l N (R (Multiplicative.ofAdd h.1)) * actZ N h.2

/-- The action by translations of the last two factors, sheared by `u`. -/
private def actS (N : Type) (u : ZMod l × ZMod l) (h : (ZMod l × ZMod l) × ZMod l) :
    Equiv.Perm (Sp N l) := actQ N h.1 * actZ N (h.2 + dot u h.1)

omit [Group N] in
private theorem actZ_add (c d : ZMod l) : actZ N (c + d) = actZ N c * actZ N d := by
  ext x <;> simp [actZ, add_comm c d, add_assoc]

omit [Group N] in
private theorem actZ_zero : actZ N (0 : ZMod l) = 1 := by
  ext x <;> simp [actZ]

omit [Group N] in
private theorem actQ_add (c d : ZMod l × ZMod l) : actQ N (c + d) = actQ N c * actQ N d := by
  ext x <;> simp [actQ, add_comm c d, add_assoc]

private theorem actN_actZ (g : N) (c : ZMod l) :
    actZ N c * actN l N g = actN l N g * actZ N c := by
  ext x <;> simp [actZ, actN]

omit [Group N] in
private theorem actQ_actZ (a : ZMod l × ZMod l) (c : ZMod l) :
    actZ N c * actQ N a = actQ N a * actZ N c := by
  ext x <;> simp [actZ, actQ]

private theorem fr_actV {R : Multiplicative (ZMod l × ZMod l) →* N}
    (hR : Function.Injective R) : Fr (actV R) := by
  constructor
  · intro h h'
    simp only [actV, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul, actZ_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (actZ N _) (actN l N _), actN_actZ, mul_assoc]
  · rintro ⟨a, c⟩ ⟨n, m, q, z⟩ hx
    simp only [actV, actN, actZ, Equiv.Perm.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.coe_addRight,
      Equiv.coe_mulLeft, Prod.mk.injEq, true_and, mul_eq_right, add_eq_left] at hx
    obtain ⟨h1, h2⟩ := hx
    have h3 : Multiplicative.ofAdd a = 1 := hR (h1.trans (map_one R).symm)
    rw [ofAdd_eq_one] at h3
    rw [h3, h2]
    rfl

omit [Group N] in
private theorem fr_actS (u : ZMod l × ZMod l) : Fr (actS N u) := by
  constructor
  · intro h h'
    have : h.2 + h'.2 + dot u (h.1 + h'.1) = (h.2 + dot u h.1) + (h'.2 + dot u h'.1) := by
      simp only [dot, Prod.fst_add, Prod.snd_add]
      ring
    simp only [actS, Prod.fst_add, Prod.snd_add, this, actZ_add, actQ_add]
    simp only [← actZ_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (actZ N _) (actQ N _), actQ_actZ, mul_assoc,
      actZ_add _ (h'.2 + _)]
  · rintro ⟨a, c⟩ ⟨n, m, q, z⟩ hx
    simp only [actS, actQ, actZ, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_refl, id_eq, Equiv.coe_addRight, Prod.mk.injEq, true_and, add_eq_left] at hx
    obtain ⟨h1, h2⟩ := hx
    subst h1
    have : c = 0 := by simpa [dot] using h2
    rw [this]
    rfl

open Classical in
/-- Copies of the plane in one group, with vectors satisfying the relation below in every ring,
give an injective equivariant continuous map which is not surjective. -/
private theorem automaton [Finite K] [CharP K 2] [Fact l.Prime] (hl : Odd l) {ζ : K}
    (hζ : IsPrimitiveRoot ζ l) {V O : Type} [Fintype V] [Fintype O]
    (R : V → Multiplicative (ZMod l × ZMod l) →* N) (hR : ∀ v, Function.Injective (R v))
    (x : V → O → K)
    (hx : ∀ (A : Type) [Ring A] [Algebra K A] (ρ : N →* A), ∀ o o',
      ∑ v, (x v o * x v o') • ∑ a : ZMod l × ZMod l, ρ (R v (Multiplicative.ofAdd a)) =
        if o = o' then 1 else 0)
    (hcard : Fintype.card V < Fintype.card O * l ^ 2) :
    ∃ (G : Type) (_ : Group G) (A : Type) (_ : Finite A) (_ : TopologicalSpace A)
      (_ : DiscreteTopology A) (φ : (G → A) → (G → A)), Continuous φ ∧
      (∀ (g : G) (y : G → A), φ (fun h => y (g⁻¹ * h)) = fun h => φ y (g⁻¹ * h)) ∧
      Function.Injective φ ∧ ¬ Function.Surjective φ := by
  have hl0 : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hlK : (l : K) = 1 := by
    obtain ⟨j, rfl⟩ := hl
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  let G := Equiv.Perm (Sp N l)
  let ψ : AddChar (ZMod l) K := AddChar.zmodChar l hζ.pow_eq_one
  have hψ : ∀ a b : ZMod l, ψ a = ψ b → a = b := by
    intro a b hab
    have hab' : ζ ^ a.val = ζ ^ b.val := hab
    exact ZMod.val_injective l (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab')
  -- the characters
  let f : ZMod l × ZMod l → AddChar ((ZMod l × ZMod l) × ZMod l) K := fun u =>
    { toFun := fun h => ψ (h.2 - dot u h.1)
      map_zero_eq_one' := by simp [dot]
      map_add_eq_mul' := fun h h' => by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        simp only [dot, Prod.fst_add, Prod.snd_add]
        ring }
  have hf : ∀ u h, f u h = ψ (h.2 - dot u h.1) := fun _ _ => rfl
  have hfinj : ∀ u u', f u = f u' → u = u' := by
    intro u u' h
    have h1 := hψ _ _ (DFunLike.congr_fun h ((1, 0), 0))
    have h2 := hψ _ _ (DFunLike.congr_fun h ((0, 1), 0))
    ext
    · simpa [dot] using h1
    · simpa [dot] using h2
  let T : (ZMod l × ZMod l) × ZMod l → Module.End K (G → K) := fun h => rt K (actS N 0 h)
  have hT : ∀ h h', T (h + h') = T h * T h' := fun h h' => by
    simp only [T, (fr_actS 0).add, map_mul]
  have hTz : ∀ c, T (0, c) = rt K (actZ N c) := by
    intro c
    have : actS N (0 : ZMod l × ZMod l) (0, c) = actZ N c := by
      ext y <;> simp [actS, actQ, actZ, dot]
    simp only [T, this]
  have hH : (Fintype.card ((ZMod l × ZMod l) × ZMod l) : K) = 1 := by
    simp [Fintype.card_prod, ZMod.card, hlK]
  let e : Module.End K (G → K) := ∑ c : ZMod l, ψ c • rt K (actZ N c)
  have hef : ∀ u, e * cs T (f u) = cs T (f u) := by
    intro u
    simp only [e, Finset.sum_mul, smul_mul_assoc, ← hTz, mul_cs hT, smul_smul]
    rw [← Finset.sum_smul, Finset.sum_eq_card_nsmul (b := (1 : K))]
    · simp [ZMod.card, hlK]
    · intro c _
      rw [hf, ← AddChar.map_add_eq_mul]
      simp [dot]
  have hfe : ∀ u, cs T (f u) * e = cs T (f u) := by
    intro u
    simp only [e, Finset.mul_sum, mul_smul_comm, ← hTz, cs_mul hT, smul_smul]
    rw [← Finset.sum_smul, Finset.sum_eq_card_nsmul (b := (1 : K))]
    · simp [ZMod.card, hlK]
    · intro c _
      rw [hf, ← AddChar.map_add_eq_mul]
      simp [dot]
  have hee : e * e = e := by
    have h1 : e = cs (fun c => rt K (actZ N c)) ψ := rfl
    rw [h1, cs_mul_cs (fun c d => by rw [actZ_add, map_mul]) (by rw [ZMod.card, hlK])]
    simp
  -- the choice of the summands
  obtain ⟨j⟩ : Nonempty (V ↪ O × (ZMod l × ZMod l)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod, ZMod.card]
      rw [← pow_two]
      exact hcard.le)
  obtain ⟨⟨o₀, u₀⟩, hj⟩ : ∃ p, ∀ v, j v ≠ p := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective j h
    simp only [Fintype.card_prod, ZMod.card] at this
    rw [← pow_two] at this
    omega
  have : Infinite (Sp N l) := inferInstance
  choose t ht using fun v => (fr_actV (hR v)).conj (fr_actS (N := N) (j v).2)
  let a : V → Module.End K (G → K) := fun v => rt K (t v)⁻¹ * cs T (f (j v).2)
  let b : V → Module.End K (G → K) := fun v => cs T (f (j v).2) * rt K (t v)
  -- the idempotent of a point
  have hE : ∀ v, a v * b v =
      (∑ a : ZMod l × ZMod l, rt K (actN l N (R v (Multiplicative.ofAdd a)))) * e := by
    intro v
    have h1 : a v * b v = rt K (t v)⁻¹ * cs T (f (j v).2) * rt K (t v) := by
      simp only [a, b]
      rw [mul_assoc, ← mul_assoc (cs T _) (cs T _), cs_mul_cs hT hH, ite_eq_left rfl, mul_assoc]
    have h2 : cs T (f (j v).2) = ∑ h : (ZMod l × ZMod l) × ZMod l,
        ψ h.2 • rt K (actS N (j v).2 h) := by
      symm
      refine Fintype.sum_equiv
        { toFun := fun h => (h.1, h.2 + dot (j v).2 h.1)
          invFun := fun h => (h.1, h.2 - dot (j v).2 h.1)
          left_inv := fun h => by simp
          right_inv := fun h => by simp } _ _ fun h => ?_
      simp only [Equiv.coe_fn_mk, hf, T, add_sub_cancel_right]
      congr 2
      simp [actS, dot]
    have h3 : a v * b v = ∑ h : (ZMod l × ZMod l) × ZMod l, ψ h.2 • rt K (actV (R v) h) := by
      rw [h1, h2, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ht]
    rw [h3, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [e, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [actV, map_mul]
  have hab : ∀ v v', (j v).1 = (j v').1 → v ≠ v' → a v * b v' = 0 := by
    intro v v' h1 h2
    have h3 : f (j v).2 ≠ f (j v').2 := fun h => h2 (j.injective (Prod.ext h1 (hfinj _ _ h)))
    simp only [a, b]
    rw [mul_assoc, ← mul_assoc (cs T _) (cs T _), cs_mul_cs hT hH, ite_eq_right h3, zero_mul,
      mul_zero]
  have hxx : ∀ o o', ∑ v, (x v o * x v o') • (a v * b v) = if o = o' then e else 0 := by
    intro o o'
    have h1 := congrArg (· * e) (hx _ ((rt K (G := G)).comp (actN l N)) o o')
    simp only [Finset.sum_mul, smul_mul_assoc] at h1
    simp only [hE, Finset.sum_mul]
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · split_ifs <;> simp
  have hae : ∀ v, a v * e = a v := fun v => by
    simp only [a]
    rw [mul_assoc, hfe]
  have heb : ∀ v, e * b v = b v := fun v => by
    simp only [b]
    rw [← mul_assoc, hef]
  -- a vector which is not reached
  let δ : G → K := Pi.single 1 1
  have hw : cs T (f u₀) δ ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    rw [cs, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single 0] at h1
    · simp only [T, LinearMap.smul_apply, Pi.smul_apply, rt_apply, (fr_actS 0).zero, mul_one,
        δ, Pi.single_eq_same, AddChar.map_zero_eq_one, smul_eq_mul, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · intro h' _ hh'
      have h2 : actS N (0 : ZMod l × ZMod l) h' ≠ 1 := by
        intro h3
        exact hh' ((fr_actS 0).free h' ((1 : N), 0, 0, 0) (by rw [h3]; rfl))
      simp only [T, LinearMap.smul_apply, Pi.smul_apply, rt_apply, one_mul, δ,
        Pi.single_eq_of_ne h2, smul_zero]
    · simp
  have hsurj := opB_not_surjective (s := fun v => (j v).1) hab hxx hae heb hee o₀
    (cs T (f u₀) δ) hw (by rw [← mul_apply_eq_comp, hef]) (by
      intro v hv
      have h3 : f (j v).2 ≠ f u₀ := fun h => hj v (Prod.ext hv (hfinj _ _ h))
      simp only [a]
      rw [← mul_apply_eq_comp, mul_assoc, cs_mul_cs hT hH, ite_eq_right h3, mul_zero]
      rfl)
  have hinj : Function.Injective (opB x (fun v => (j v).1) b e) :=
    Function.LeftInverse.injective (opA_opB hab hxx hae heb hee)
  -- the topology
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have hgT : ∀ u, Good (cs T (f u)) := fun u => Good.sum _ fun h => (good_rt _).smul _
  have hgb : ∀ v, Good (b v) := fun v => (hgT _).mul (good_rt _)
  have hge : Good e := Good.sum _ fun c => (good_rt _).smul _
  obtain ⟨h1, h2⟩ := opB_good x (fun v => (j v).1) b e hgb hge
  refine ⟨G, inferInstance, O → K, inferInstance, inferInstance, inferInstance, _, h1, h2, ?_, ?_⟩
  · intro y y' hy
    have h3 := hinj (a₁ := fun o' g' => y g' o') (a₂ := fun o' g' => y' g' o') (by
      funext o g
      exact congrFun (congrFun hy g) o)
    funext g o
    exact congrFun (congrFun h3 o) g
  · intro h
    apply hsurj
    intro y
    obtain ⟨y', hy'⟩ := h (fun g o => y o g)
    exact ⟨fun o g => y' g o, by
      funext o g
      exact congrFun (congrFun hy' g) o⟩

end Automaton

/-! ### The plane over the integers modulo a prime -/

section Plane

variable {l : ℕ}

/-- Directions of the lines through the origin. -/
private def dir : Option (ZMod l) → ZMod l × ZMod l
  | none => (1, 0)
  | some a => (a, 1)

/-- Translations of the plane. -/
private def tr (l : ℕ) : Multiplicative (ZMod l × ZMod l) →* Equiv.Perm (ZMod l × ZMod l) where
  toFun v := Equiv.addLeft v.toAdd
  map_one' := by ext x <;> simp
  map_mul' v w := by ext x <;> simp

private theorem tr_inj : Function.Injective (tr l) := by
  intro v w h
  have h1 := congrArg (fun p : Equiv.Perm (ZMod l × ZMod l) => p 0) h
  simpa [tr] using h1

/-- Translations along the first coordinate. -/
private def fst (l : ℕ) : Subgroup (Equiv.Perm (ZMod l × ZMod l)) where
  carrier := {p | ∃ s : ZMod l, p = tr l (Multiplicative.ofAdd (s, 0))}
  one_mem' := ⟨0, by ext x <;> simp [tr]⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, by rw [← map_mul, ← ofAdd_add]; simp⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, by rw [← map_inv, ← ofAdd_neg]; simp⟩

/-- A linear map which takes the first basis vector to a given direction. -/
private def lin : Option (ZMod l) → Equiv.Perm (ZMod l × ZMod l)
  | none => 1
  | some a =>
    { toFun := fun p => (a * p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - a * p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

private theorem lin_conj (c : Option (ZMod l)) (s : ZMod l) :
    lin c * tr l (Multiplicative.ofAdd (s, 0)) * (lin c)⁻¹ =
      tr l (Multiplicative.ofAdd (s • dir c)) := by
  rw [mul_inv_eq_iff_eq_mul]
  cases c with
  | none => ext x <;> simp [lin, dir]
  | some a =>
    ext x
    · simp [lin, dir, tr]
      ring
    · simp [lin, dir, tr]

private theorem lin_disjoint [Fact l.Prime] (c c' : Option (ZMod l)) (hc : c ≠ c') :
    ∀ s ∈ fst l, ∀ t ∈ fst l, lin c * s * (lin c)⁻¹ = lin c' * t * (lin c')⁻¹ → s = 1 := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [lin_conj, lin_conj] at h
  have h1 : s • dir c = t • dir c' := Multiplicative.ofAdd.injective (tr_inj h)
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  have hs : s = 0 := by
    cases c with
    | none =>
      cases c' with
      | none => exact absurd rfl hc
      | some b =>
        simp only [dir, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h2 h3
        rw [h2, ← h3, zero_mul]
    | some a =>
      cases c' with
      | none => simpa [dir] using h3
      | some b =>
        simp only [dir, Prod.smul_mk, smul_eq_mul, mul_one] at h2 h3
        rw [← h3, ← sub_eq_zero, ← mul_sub] at h2
        rcases mul_eq_zero.1 h2 with h2 | h2
        · exact h2
        · exact absurd (congrArg some (sub_eq_zero.1 h2)) hc
  rw [hs]
  exact map_one (tr l)

/-- A sum over the plane as a sum over the lines through the origin, in characteristic two. -/
private theorem plane_sum [Fact l.Prime] (hl : Odd l) {A : Type} [AddCommGroup A]
    (h2 : ∀ y : A, y + y = 0) (g : ZMod l × ZMod l → A) :
    ∑ a, g a = ∑ c, ∑ s : ZMod l, g (s • dir c) + g 0 := by
  have h3 : ∀ s : ZMod l, ∑ a : ZMod l, g (s • dir (some a)) +
      (if s = 0 then ∑ y, g (y, 0) + g 0 else 0) = ∑ y, g (y, s) := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have h4 : (l + 1) • g 0 = 0 := by
        obtain ⟨j, rfl⟩ := hl
        rw [show 2 * j + 1 + 1 = (j + 1) * 2 by ring, mul_smul, two_nsmul, h2, smul_zero]
      simp only [zero_smul, Finset.sum_const, Finset.card_univ, ZMod.card, ite_true]
      rw [add_comm (∑ y, g (y, 0)), ← add_assoc, ← succ_nsmul, h4, zero_add]
    · rw [ite_eq_right hs, add_zero]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ s hs) _ _ fun a => ?_
      simp [dir]
  have h4 : ∑ s : ZMod l, g (s • dir none) = ∑ y, g (y, 0) := by simp [dir]
  rw [Fintype.sum_option, h4, Fintype.sum_prod_type, Finset.sum_comm (γ := ZMod l)]
  have h5 : ∑ s : ZMod l, ∑ y, g (y, s) = ∑ s : ZMod l, (∑ a : ZMod l, g (s • dir (some a)) +
      (if s = 0 then ∑ y, g (y, 0) + g 0 else 0)) := Finset.sum_congr rfl fun s _ => (h3 s).symm
  rw [h5, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod l)]
  simp only [Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (γ := ZMod l)]
  abel

open Classical in
/-- A weighted sum vanishes when the terms are constant on the blocks and the weights of every
block have sum zero. -/
private theorem fiber_sum {E F K A : Type} [Fintype E] [Field K] [Ring A] [Algebra K A]
    (β : E → F) (w : E → K) (g : E → A) (hg : ∀ e e', β e = β e' → g e = g e')
    (hw : ∀ f, ∑ e, (if β e = f then w e else 0) = 0) : ∑ e, w e • g e = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image β) (g := β)
    (fun e _ => Finset.mem_image_of_mem β (Finset.mem_univ e))]
  refine Finset.sum_eq_zero fun f hf => ?_
  obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.1 hf
  have h1 : ∀ e ∈ Finset.univ.filter (fun e => β e = β e₀), w e • g e = w e • g e₀ := by
    intro e he
    rw [hg e e₀ (Finset.mem_filter.1 he).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, Finset.sum_filter, hw, zero_smul]

end Plane

open Classical in
/-- An injective equivariant continuous map on configurations which is not surjective. -/
private theorem exists_automaton : ∃ (G : Type) (_ : Group G) (A : Type) (_ : Finite A)
    (_ : TopologicalSpace A) (_ : DiscreteTopology A) (φ : (G → A) → (G → A)), Continuous φ ∧
      (∀ (g : G) (y : G → A), φ (fun h => y (g⁻¹ * h)) = fun h => φ y (g⁻¹ * h)) ∧
      Function.Injective φ ∧ ¬ Function.Surjective φ := by
  obtain ⟨k, _, _, _, l, _, V, F, O, _, _, β, x, hl, h1, h2, h3, h4⟩ := design 505000
  have hl0 : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨N, _, κ, hκ, hκ'⟩ := embedding (B := Equiv.Perm (ZMod l × ZMod l)) (β := β)
    (L := fst l) (θ := lin) lin_disjoint h1
  -- a finite field with a root of unity
  have hlk : (l : k) = 1 := by
    obtain ⟨j, rfl⟩ := hl
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  have : NeZero (l : k) := ⟨by rw [hlk]; exact one_ne_zero⟩
  let K := CyclotomicField l k
  have : Module.Finite k K := IsCyclotomicExtension.finite_of_singleton l k K
  have : Finite K := Module.finite_of_finite k
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have hζ := IsCyclotomicExtension.zeta_spec l k K
  refine automaton hl hζ (fun v => (κ v).comp (tr l)) (fun v => (hκ v).comp tr_inj)
    (fun v o => algebraMap k K (x v o)) ?_ h4
  intro A _ _ ρ o o'
  have hA : ∀ y : A, y + y = 0 := by
    intro y
    rw [← two_smul K y, CharTwo.two_eq_zero, zero_smul]
  simp only [plane_sum hl hA, smul_add, Finset.sum_add_distrib]
  have h5 : ∑ v, (algebraMap k K (x v o) * algebraMap k K (x v o')) •
      ∑ c, ∑ s : ZMod l, ρ ((κ v).comp (tr l) (Multiplicative.ofAdd (s • dir c))) = 0 := by
    simp only [Finset.smul_sum]
    rw [← Fintype.sum_prod_type' (f := fun v c => ∑ s : ZMod l,
      (algebraMap k K (x v o) * algebraMap k K (x v o')) •
        ρ ((κ v).comp (tr l) (Multiplicative.ofAdd (s • dir c)))), Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    refine fiber_sum β (fun e => algebraMap k K (x e.1 o) * algebraMap k K (x e.1 o'))
      (fun e => ρ ((κ e.1).comp (tr l) (Multiplicative.ofAdd (s • dir e.2)))) ?_ ?_
    · intro e e' he
      have := hκ' e e' he (tr l (Multiplicative.ofAdd (s, 0))) ⟨s, rfl⟩
      rw [lin_conj, lin_conj] at this
      exact congrArg ρ this
    · intro f
      have := congrArg (algebraMap k K) (h3 f o o')
      rw [map_sum, map_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) this
      split_ifs
      · rw [map_mul]
      · rw [map_zero]
  rw [h5, zero_add]
  have h6 : ∀ v, ρ ((κ v).comp (tr l) (Multiplicative.ofAdd 0)) = 1 := by
    intro v
    rw [ofAdd_zero, map_one, map_one]
  simp only [h6, ← Finset.sum_smul, ← map_mul, ← map_sum, h2]
  split_ifs <;> simp

set_option linter.style.longLine false in
/--
**Negation of Gottschalk's conjecture.** The negation of `conjecture`, as a statement: there are a
group `G : Type`, a finite type `A` with the discrete topology and a map `φ : (G → A) → (G → A)`
that is continuous for the product topology, satisfies `φ (shiftMap G g x) = shiftMap G g (φ x)` for
all `g` and `x`, and is injective but not surjective.

Ceccherini-Silberstein, Coornaert and Phung (2025, §1) write that "Gromov … and Weiss … proved that
every sofic group is surjunctive. A conjecture going back to Gottschalk … is that every group is
surjunctive. Although Gottschalk's conjecture is believed to be false by several experts, no example
of a non-surjunctive group, not even of a non-sofic group, has been found up to now." The unrefereed
preprint OpenAI, "A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic
Two" (23 September 2026, released in the openai/math repository), claims a cellular automaton that
"is injective but not surjective, disproving Gottschalk's surjunctivity conjecture" (abstract). The
unrefereed preprint N. Mghirbi and S. Douglas, "Kaplansky's conjectures fail for torsion-free
hyperbolic groups in positive characteristic", arXiv:2611.04599 (2026), claims, for every prime `p`,
a torsion-free word-hyperbolic group that is "neither sofic nor surjunctive" (abstract).

Source: W. Gottschalk, Some general dynamical notions, in Recent Advances in Topological Dynamics,
Lecture Notes in Math. 318, Springer, 1973, 120–125, https://doi.org/10.1007/BFb0061728; M. Gromov,
Endomorphisms of symbolic algebraic varieties, J. Eur. Math. Soc. 1(2) (1999), 109–197,
https://doi.org/10.1007/PL00011162; B. Weiss, Sofic groups and dynamical systems, Sankhyā Ser. A
62(3) (2000), 350–359; T. Ceccherini-Silberstein, M. Coornaert and X. K. Phung, First-order model
theory and Kaplansky's stable finiteness conjecture for surjunctive groups, Groups Geom. Dyn. 19(2)
(2025), 495–503, §1, https://doi.org/10.4171/ggd/885; OpenAI, A Counterexample to Kaplansky's
Direct-Finiteness Conjecture in Characteristic Two (preprint, 23 September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Characteristic-Two-September-23-2026/paper.pdf;
N. Mghirbi and S. Douglas, Kaplansky's conjectures fail for torsion-free hyperbolic groups in
positive characteristic, arXiv:2611.04599 (2026), https://arxiv.org/abs/2611.04599.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it. -/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨G, _, A, _, _, _, φ, h1, h2, h3, h4⟩ := exists_automaton
  have := Fintype.ofFinite A
  exact h4 (h G A φ h1 h2 h3)

end MathlibExt.Algebra.GottschalkSurjunctivityWanted
