/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Homogeneous cochains of a discrete group

Let `X` be a topological representation of a topological group `G`. In degree `n`, Mathlib's
complex of homogeneous cochains `TopRep.homogeneousCochains X` consists of the `G`-invariant
elements of `C(G, C(G, …, C(G, X)))`, with `n + 1` copies of `G`. When `G` is discrete, these are
the functions `c : G^{n+1} → X` with `c (g t₀, …, g tₙ) = g • c (t₀, …, tₙ)`.

* `TopRep.toRep X`: the `k`-linear representation underlying `X`, forgetting the topologies.
* `TopRep.homogeneousCochainsLinearEquiv X n`: for discrete `G`, the homogeneous cochains of
  degree `n` are `k`-linearly equivalent to the functions `G^n → X`, the inhomogeneous cochains
  of `X.toRep`. A cochain `c` goes to `g ↦ c (1, g₀, g₀ g₁, …, g₀ ⋯ g_{n-1})`, and a function `f`
  to `t ↦ t₀ • f (t₀⁻¹ t₁, …, t_{n-1}⁻¹ tₙ)`. Its values in degrees `0`, `1` and `2`, its
  naturality in `X` and its compatibility with the differentials are stated after it.
-/

@[expose] public section

namespace TopRep

universe w u v

/-- The `k`-linear representation of `G` underlying a topological representation `X`, forgetting
the topologies of `k` and `X`. -/
abbrev toRep {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Monoid G]
    (X : TopRep.{w, u, v} k G) : Rep.{w, u, v} k G :=
  Rep.of X.ρ.toRepresentation

end TopRep

end

public section

namespace TopRep

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

-- The value of an element of `C(G, C(G, …, C(G, X)))`, with `m` copies of `G`, at a tuple of `m`
-- elements of `G`, the first coordinate being evaluated first, as a `k`-linear map.
private def evalAt (X : TopRep.{u, u, u} k G) :
    (m : ℕ) → resolutionX X m →ₗ[k] ((Fin m → G) → X)
  | 0 => LinearMap.pi fun _ => LinearMap.id
  | m + 1 =>
    { toFun f t := evalAt X m (f (t 0)) (Fin.tail t)
      map_add' a b := funext fun t => congrFun (map_add (evalAt X m) (a (t 0)) (b (t 0))) _
      map_smul' r a := funext fun t => congrFun (map_smul (evalAt X m) r (a (t 0))) _ }

-- Evaluation at all tuples is injective.
private theorem evalAt_injective (X : TopRep.{u, u, u} k G) :
    ∀ m : ℕ, Function.Injective (evalAt X m)
  | 0, f, g, h => congrFun h Fin.elim0
  | m + 1, f, g, h => by
      apply ContinuousMap.ext
      intro x
      apply evalAt_injective X m
      funext y
      exact congrFun h (Fin.cons x y)

private theorem evalAt_add (X : TopRep.{u, u, u} k G) (m : ℕ) (a b : resolutionX X m) :
    evalAt X m (a + b) = evalAt X m a + evalAt X m b :=
  map_add _ a b

private theorem evalAt_smul (X : TopRep.{u, u, u} k G) (m : ℕ) (r : k) (a : resolutionX X m) :
    evalAt X m (r • a) = r • evalAt X m a :=
  map_smul _ r a

-- Evaluation turns the diagonal action into `(g • c) (t) = g • c (g⁻¹ t)`.
private theorem evalAt_action (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (g : G) (a : resolutionX X m) (t : Fin m → G),
      evalAt X m ((resolutionX X m).ρ g a) t = X.ρ g (evalAt X m a fun i => g⁻¹ * t i)
  | 0, _, _, _ => rfl
  | m + 1, g, a, t => by
      change evalAt X m ((resolutionX X m).ρ g (a (g⁻¹ * t 0))) (Fin.tail t) = _
      rw [evalAt_action]
      rfl

-- An invariant element `c` satisfies `c (g t) = g • c (t)`.
private theorem evalAt_mul_of_mem (X : TopRep.{u, u, u} k G) {m : ℕ} {c : resolutionX X m}
    (hc : c ∈ (resolutionX X m).ρ.invariants) (g : G) (t : Fin m → G) :
    evalAt X m c (fun i => g * t i) = X.ρ g (evalAt X m c t) := by
  have h := evalAt_action X m g c fun i => g * t i
  rw [(ContRepresentation.mem_invariants c).1 hc g] at h
  simpa only [inv_mul_cancel_left] using h

-- Evaluation commutes with the resolution maps: `(f ∘ c) (t) = f (c (t))`.
private theorem evalAt_resolutionMap {X Y : TopRep.{u, u, u} k G} (f : X ⟶ Y) :
    ∀ (m : ℕ) (c : resolutionX X m) (t : Fin m → G),
      evalAt Y m ((ContinuousCohomology.resolutionMap (.id G) f m).hom c) t =
        f.hom (evalAt X m c t)
  | 0, _, _ => rfl
  | m + 1, c, t => by
      change evalAt Y m ((ContinuousCohomology.resolutionMap (.id G) f m).hom (c (t 0)))
        (Fin.tail t) = _
      rw [evalAt_resolutionMap]
      rfl

-- The differential of the resolution under evaluation: for `c` in `C(G, …, C(G, X))` with
-- `n` copies of `G`, `(d c) (t) = ∑ⱼ (-1)ʲ • c (t with coordinate j deleted)`. The proof
-- follows that of `ContinuousCohomology.resolutionFinUncurry_d` in #11834.
private theorem evalAt_d (X : TopRep.{u, u, u} k G) :
    ∀ (n : ℕ) (f : resolutionX X n) (x : Fin (n + 1) → G),
      evalAt X (n + 1) ((d X n).hom f) x =
        ∑ j : Fin (n + 1), (-1 : k) ^ (j : ℕ) • evalAt X n f fun i => x (j.succAbove i)
  | 0, f, x => by
      rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
      rfl
  | n + 1, f, x => by
      change evalAt X (n + 1) (f - (d X n).hom (f (x 0))) (Fin.tail x) = _
      rw [Fin.sum_univ_succ, map_sub, Pi.sub_apply, evalAt_d, sub_eq_add_neg,
        ← Finset.sum_neg_distrib, Fin.val_zero, pow_zero, one_smul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      refine congrArg (fun t => -((-1 : k) ^ (j : ℕ) • evalAt X n (f (x 0)) t)) (funext fun i => ?_)
      exact congrArg x (Fin.succ_succAbove_succ j i).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
-- `t₀⁻¹ tᵢ` is the `i`-th partial product of the quotients `t_j⁻¹ t_{j+1}`.
private theorem partialProd_inv_mul {n : ℕ} (t : Fin (n + 1) → G) (i : Fin (n + 1)) :
    Fin.partialProd (fun j : Fin n => (t j.castSucc)⁻¹ * t j.succ) i = (t 0)⁻¹ * t i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, inv_mul_cancel]
  | succ i ih => rw [Fin.partialProd_succ, ih, mul_assoc, mul_inv_cancel_left]

variable [DiscreteTopology G]

-- For discrete `G`, the element of `C(G, C(G, …, C(G, X)))` with given values at all tuples.
private def ofTuple (X : TopRep.{u, u, u} k G) : (m : ℕ) → ((Fin m → G) → X) → resolutionX X m
  | 0, f => f Fin.elim0
  | m + 1, f => (⟨fun x => ofTuple X m fun t => f (Fin.cons x t), continuous_of_discreteTopology⟩ :
      C(G, resolutionX X m))

private theorem evalAt_ofTuple (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (f : (Fin m → G) → X), evalAt X m (ofTuple X m f) = f
  | 0, f => funext fun t => congrArg f (Subsingleton.elim _ _)
  | m + 1, f => funext fun t => by
      change evalAt X m (ofTuple X m fun s => f (Fin.cons (t 0) s)) (Fin.tail t) = f t
      rw [evalAt_ofTuple, Fin.cons_self_tail]

/-- For a group `G` with the discrete topology and a topological representation `X`, the
homogeneous cochains of degree `n`, the `G`-invariant elements `c` of `C(G, C(G, …, C(G, X)))` with
`n + 1` copies of `G`, are `k`-linearly equivalent to the functions `G^n → X`. A cochain `c` goes to
`g ↦ c (1, g₀, g₀ g₁, …, g₀ ⋯ g_{n-1})`, and a function `f` to
`t ↦ t₀ • f (t₀⁻¹ t₁, …, t_{n-1}⁻¹ tₙ)`. -/
noncomputable def homogeneousCochainsLinearEquiv (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (homogeneousCochains X).X n ≃ₗ[k] ((Fin n → G) → X) where
  toFun c g := evalAt X (n + 1) c.1 (Fin.partialProd g)
  map_add' c c' := funext fun g => by
    change evalAt X (n + 1) (c.1 + c'.1) _ = _
    rw [evalAt_add]
    rfl
  map_smul' r c := funext fun g => by
    change evalAt X (n + 1) (r • c.1) _ = _
    rw [evalAt_smul]
    rfl
  invFun f := ⟨ofTuple X (n + 1) fun t => X.ρ (t 0) (f fun j => (t j.castSucc)⁻¹ * t j.succ), by
    rw [ContRepresentation.mem_invariants]
    intro g
    apply evalAt_injective X (n + 1)
    funext t
    rw [evalAt_action, evalAt_ofTuple]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      ContRepresentation.apply_apply]⟩
  left_inv c := by
    apply Subtype.ext
    apply evalAt_injective X (n + 1)
    funext t
    dsimp only
    rw [evalAt_ofTuple]
    rw [show Fin.partialProd (fun j : Fin n => (t j.castSucc)⁻¹ * t j.succ) =
        fun i => (t 0)⁻¹ * t i from funext (partialProd_inv_mul t), ← evalAt_mul_of_mem X c.2]
    simp only [mul_inv_cancel_left]
  right_inv f := funext fun g => by
    dsimp only
    rw [evalAt_ofTuple]
    simp only [Fin.partialProd_zero, Fin.partialProd_right_inv, map_one, one_apply_eq_self]

-- In degree `0`, a cochain `c` goes to the function on the empty tuple with value `c (1)`.
theorem homogeneousCochainsLinearEquiv_zero_apply (X : TopRep.{u, u, u} k G)
    (c : (homogeneousCochains X).X 0) (g : Fin 0 → G) :
    homogeneousCochainsLinearEquiv X 0 c g = c.1 1 :=
  congrArg c.1 (Fin.partialProd_zero g)

-- In degree `0`, the inverse sends `f` to the cochain `t₀ ↦ t₀ • f ()`.
theorem homogeneousCochainsLinearEquiv_zero_symm_apply (X : TopRep.{u, u, u} k G)
    (f : (Fin 0 → G) → X) (t₀ : G) :
    ((homogeneousCochainsLinearEquiv X 0).symm f).1 t₀ = X.ρ t₀ (f ![]) :=
  congrArg (X.ρ t₀) (congrArg f (Subsingleton.elim _ _))

-- In degree `1`, a cochain `c` goes to the function `g ↦ c (1, g₀)`.
theorem homogeneousCochainsLinearEquiv_one_apply (X : TopRep.{u, u, u} k G)
    (c : (homogeneousCochains X).X 1) (g : Fin 1 → G) :
    homogeneousCochainsLinearEquiv X 1 c g = c.1 1 (g 0) :=
  congrArg₂ (fun a b => c.1 a b) (Fin.partialProd_zero g)
    ((Fin.partialProd_succ g 0).trans (by simp))

-- In degree `1`, the inverse sends `f` to the cochain `(t₀, t₁) ↦ t₀ • f (t₀⁻¹ t₁)`.
theorem homogeneousCochainsLinearEquiv_one_symm_apply (X : TopRep.{u, u, u} k G)
    (f : (Fin 1 → G) → X) (t₀ t₁ : G) :
    ((homogeneousCochainsLinearEquiv X 1).symm f).1 t₀ t₁ = X.ρ t₀ (f ![t₀⁻¹ * t₁]) :=
  congrArg (X.ρ t₀) (congrArg f (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl))

-- In degree `2`, a cochain `c` goes to the function `g ↦ c (1, g₀, g₀ g₁)`.
theorem homogeneousCochainsLinearEquiv_two_apply (X : TopRep.{u, u, u} k G)
    (c : (homogeneousCochains X).X 2) (g : Fin 2 → G) :
    homogeneousCochainsLinearEquiv X 2 c g = c.1 1 (g 0) (g 0 * g 1) := by
  have h1 : Fin.partialProd g 1 = g 0 := (Fin.partialProd_succ g 0).trans (by simp)
  have h2 : Fin.partialProd g 2 = g 0 * g 1 :=
    (Fin.partialProd_succ g 1).trans (congrArg (· * g 1) h1)
  change c.1 (Fin.partialProd g 0) (Fin.partialProd g 1) (Fin.partialProd g 2) = _
  rw [Fin.partialProd_zero, h1, h2]

-- In degree `2`, the inverse sends `f` to the cochain
-- `(t₀, t₁, t₂) ↦ t₀ • f (t₀⁻¹ t₁, t₁⁻¹ t₂)`.
theorem homogeneousCochainsLinearEquiv_two_symm_apply (X : TopRep.{u, u, u} k G)
    (f : (Fin 2 → G) → X) (t₀ t₁ t₂ : G) :
    ((homogeneousCochainsLinearEquiv X 2).symm f).1 t₀ t₁ t₂ =
      X.ρ t₀ (f ![t₀⁻¹ * t₁, t₁⁻¹ * t₂]) :=
  congrArg (X.ρ t₀) (congrArg f (funext fun j => by fin_cases j <;> rfl))

-- `homogeneousCochainsLinearEquiv` is natural in `X`: for `f : X ⟶ Y`, the cochain map induced by
-- `f` becomes composition with `f`.
theorem homogeneousCochainsLinearEquiv_naturality {X Y : TopRep.{u, u, u} k G} (f : X ⟶ Y)
    (n : ℕ) (c : (homogeneousCochains X).X n) (g : Fin n → G) :
    homogeneousCochainsLinearEquiv Y n
        (((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f).f n).hom c) g =
      f.hom (homogeneousCochainsLinearEquiv X n c g) :=
  evalAt_resolutionMap f (n + 1) c.1 (Fin.partialProd g)

end TopRep

namespace TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [DiscreteTopology G]

-- `homogeneousCochainsLinearEquiv` commutes with the differentials: the homogeneous differential
-- becomes Mathlib's inhomogeneous differential `inhomogeneousCochains.d`.
theorem homogeneousCochainsLinearEquiv_d (X : TopRep.{u, u, u} k G) (n : ℕ)
    (c : (homogeneousCochains X).X n) :
    homogeneousCochainsLinearEquiv X (n + 1) (((homogeneousCochains X).d n (n + 1)).hom c) =
      inhomogeneousCochains.d X.toRep n (homogeneousCochainsLinearEquiv X n c) := by
  funext g
  change evalAt X (n + 2) (((homogeneousCochains X).d n (n + 1)).hom c).1 (Fin.partialProd g) = _
  rw [homogeneousCochains.d_apply, evalAt_d, Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul]
    change evalAt X (n + 1) c.1 (fun i => Fin.partialProd g (Fin.succAbove 0 i)) =
      X.ρ (g 0) (evalAt X (n + 1) c.1 (Fin.partialProd fun i => g i.succ))
    simp only [Fin.zero_succAbove, Fin.partialProd_succ']
    exact evalAt_mul_of_mem X c.2 (g 0) _
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ]
    change _ = (-1 : k) ^ ((j : ℕ) + 1) •
      evalAt X (n + 1) c.1 (Fin.partialProd (Fin.contractNth j (· * ·) g))
    rw [Fin.partialProd_contractNth]
    rfl

end TopRep

end
