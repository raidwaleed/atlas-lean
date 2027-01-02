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
import MathlibExt.Algebra.KaplanskyDirectFiniteness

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
  have hH : Cardinal.mk H < Cardinal.aleph0 := Cardinal.mk_lt_aleph0 _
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

/-- An injective equivariant continuous map on configurations which is not surjective. -/
private theorem exists_automaton : ∃ (G : Type) (_ : Group G) (A : Type) (_ : Finite A)
    (_ : TopologicalSpace A) (_ : DiscreteTopology A) (φ : (G → A) → (G → A)), Continuous φ ∧
      (∀ (g : G) (y : G → A), φ (fun h => y (g⁻¹ * h)) = fun h => φ y (g⁻¹ * h)) ∧
      Function.Injective φ ∧ ¬ Function.Surjective φ := by
  obtain ⟨K, _, _, _, l, _, ζ, N, _, V, O, _, _, R, x, hl, hζ, hR, hx, hcard⟩ :=
    KaplanskyDirectFinitenessWanted.exists_plane_copies_orthogonal
  exact automaton hl hζ R hR x hx hcard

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
