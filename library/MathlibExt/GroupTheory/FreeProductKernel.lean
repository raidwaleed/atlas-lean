/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Free kernels of maps from free products

A homomorphism from a free product of groups to a group `Q` that is injective on each factor has
free kernel. For finitely many finite groups, the natural map to the direct product gives a free
normal subgroup whose index is the product of the orders of the factors.
-/

namespace Monoid.CoprodI

-- Write each element of Q as f(a) times a representative of a right coset, and return a.
private theorem exists_coordinate {A Q : Type*} [Group A] [Group Q] (f : A →* Q)
    (hf : Function.Injective f) : ∃ r : Q → A, ∀ a q, r (f a * q) = a * r q := by
  obtain ⟨T, hT, -⟩ := f.range.exists_isComplement_right 1
  let e := MonoidHom.ofInjective hf
  refine ⟨fun q => e.symm (hT.equiv q).1, fun a q => ?_⟩
  change e.symm (hT.equiv ((e a).val * q)).1 = a * e.symm (hT.equiv q).1
  rw [hT.equiv_mul_left]
  exact (map_mul e.symm (e a) _).trans (by rw [e.symm_apply_apply])

/-- **A homomorphism from a free product that is injective on each factor has free kernel.**
Let $(G_i)_{i \in I}$ be a family of groups and let $f_i : G_i \to Q$ be injective homomorphisms
into a group $Q$. The kernel of the homomorphism $\ast_{i \in I} G_i \to Q$ induced by the $f_i$
is a free group. Neither the index set nor the groups need be finite.

See also R. C. Lyndon and P. E. Schupp, Combinatorial Group Theory, Springer (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem isFreeGroup_ker_lift {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {Q : Type*} [Group Q] (f : ∀ i, G i →* Q) (hf : ∀ i, Function.Injective (f i)) :
    IsFreeGroup (lift f).ker := by
  choose r hr using fun i => exists_coordinate (f i) (hf i)
  let D := FreeGroup (Σ i, G i)
  let label (i : ι) (q : Q) : D := FreeGroup.of ⟨i, r i q⟩
  -- The intermediate label cancels when two elements of the same factor multiply.
  let step (i : ι) : G i →* D ≀ᵣ Q := MonoidHom.mk'
    (fun a => ⟨fun q => label i q * (label i ((f i a)⁻¹ * q))⁻¹, f i a⟩) (by
      intro a b
      apply RegularWreathProduct.ext
      · funext q
        simp [mul_inv_rev, mul_assoc]
      · exact map_mul (f i) a b)
  let F := lift step
  have right (x : CoprodI G) : (F x).right = lift f x := by
    induction x using induction_on with
    | one => simp
    | of i a => simp [F, step]
    | mul x y hx hy => simp only [map_mul, RegularWreathProduct.mul_right, hx, hy]
  -- Reading the labels back in the free product recovers x at every coordinate.
  let read : D →* CoprodI G := FreeGroup.lift fun p => of p.2
  have read_label (i : ι) (q : Q) : read (label i q) = of (r i q) := FreeGroup.lift_apply_of
  have recover (x : CoprodI G) (q : Q) : read ((F x).left q) = x := by
    induction x using induction_on generalizing q with
    | one => simp
    | of i a =>
      have h := hr i a ((f i a)⁻¹ * q)
      rw [mul_inv_cancel_left] at h
      rw [show F (of a) = step i a from lift_of ..]
      change read (label i q * (label i ((f i a)⁻¹ * q))⁻¹) = of a
      rw [map_mul, map_inv, read_label, read_label, h, map_mul, mul_inv_cancel_right]
    | mul x y hx hy => rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, map_mul, hx, hy]
  -- On the kernel the shift is trivial, so evaluation at one is a homomorphism.
  let j : (lift f).ker →* D := MonoidHom.mk' (fun x => (F x.val).left 1) (by
    intro x y
    have hx : (F x.val).right = 1 := (right _).trans x.property
    simp only [Subgroup.coe_mul, map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, hx,
      inv_one, one_mul])
  have hj : Function.Injective j := fun x y h => Subtype.ext
    ((recover x.val 1).symm.trans ((congrArg read h).trans (recover y.val 1)))
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm

/-- **A free normal subgroup of finite index in a free product of finitely many finite groups.**
Let $(G_i)_{i \in I}$ be a finite family of finite groups. Map the free product $\ast_{i \in I} G_i$
to the direct product $\prod_{i \in I} G_i$ by sending each element of $G_i$ to the tuple with that
element in coordinate $i$ and the identity elsewhere. The kernel is a free normal subgroup of
finite index. Its index is the product of the orders of the factors. The family may be empty and
the factors may be trivial.

See also R. C. Lyndon and P. E. Schupp, Combinatorial Group Theory, Springer (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem isFreeGroup_ker_lift_mulSingle {ι : Type*} [Finite ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)] :
    let π := lift (MonoidHom.mulSingle G)
    IsFreeGroup π.ker ∧ π.ker.Normal ∧ π.ker.FiniteIndex ∧ π.ker.index = Nat.card (∀ i, G i) := by
  intro π
  have h : π.range = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun x => Subgroup.pi_mem_of_mulSingle_mem x fun i => ?_
    exact ⟨of (x i), lift_of _ _⟩
  refine ⟨isFreeGroup_ker_lift _ ?_, inferInstance, inferInstance, ?_⟩
  · intro i a b he
    simpa using congrFun he i
  · rw [Subgroup.index_ker, h, Nat.card_congr Subgroup.topEquiv.toEquiv]

end Monoid.CoprodI
