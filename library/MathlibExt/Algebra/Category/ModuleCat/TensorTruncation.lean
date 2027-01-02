/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection

/-!
# Tensor exactness at a truncation

The bottom term of a good truncation is a cokernel. To test its flatness it suffices
that the preceding degree be exact after tensoring with arbitrary coefficients.
In the other direction a flat quotient keeps the next inclusion injective.
-/

open scoped TensorProduct

universe u

variable {A X Y Z W : Type u} [CommRing A]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z] [AddCommGroup W] [Module A W]

private lemma tensor_square {U V : Type u} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] (f : X →ₗ[A] Y) (g : U →ₗ[A] V) (x : X ⊗[A] U) :
    g.lTensor Y (f.rTensor U x) = f.rTensor V (g.lTensor X x) := by
  simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- For `X → Y → Z → W → 0` exact at `Z` with `Z` flat, exactness at `Y` after tensoring
with every module in the ring's universe implies flatness of `W`. -/
public theorem Module.Flat.of_exact_rTensor [Module.Flat A Z]
    (d : X →ₗ[A] Y) (e : Y →ₗ[A] Z) (π : Z →ₗ[A] W)
    (hπ : Function.Surjective π) (h : Function.Exact e π)
    (hall : ∀ (V : Type u) [AddCommGroup V] [Module A V],
      Function.Exact (d.rTensor V) (e.rTensor V)) : Module.Flat A W := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro U V _ _ _ _ g hg
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective U hπ w
  rw [tensor_square] at hw
  obtain ⟨y, hy⟩ := (_root_.rTensor_exact V h hπ (g.lTensor Z z)).mp hw
  -- Correct y by a boundary so that it comes from U.
  let Q := V ⧸ LinearMap.range g
  let q := (LinearMap.range g).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have ex : Function.Exact g q := LinearMap.exact_map_mkQ_range g
  have hy' : e.rTensor Q (q.lTensor Y y) = 0 := by
    rw [← tensor_square, hy]
    exact (_root_.lTensor_exact Z ex hq _).mpr ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := (hall Q _).mp hy'
  obtain ⟨x', rfl⟩ := LinearMap.lTensor_surjective X hq x
  rw [← tensor_square] at hx
  obtain ⟨y', hy'⟩ := (_root_.lTensor_exact Y ex hq (y - d.rTensor V x')).mp
    (by rw [map_sub, hx, sub_self])
  have hzy : e.rTensor U y' = z := by
    apply Module.Flat.lTensor_preserves_injective_linearMap g hg
    rw [tensor_square, hy', map_sub, hy, (hall V _).mpr ⟨x', rfl⟩, sub_zero]
  exact (_root_.rTensor_exact U h hπ z).mpr ⟨y', hzy⟩

/-- If `X → Y → Z → 0` and `0 → Z → W → T → 0` are exact and `T` is flat, then
`X → Y → W` stays exact at `Y` after tensoring with any module. -/
public theorem LinearMap.rTensor_exact_of_flat_factor {T : Type u} [AddCommGroup T] [Module A T]
    [Module.Flat A T] (d : X →ₗ[A] Y) (c : Y →ₗ[A] Z) (s : Z →ₗ[A] W) (p : W →ₗ[A] T)
    (hc : Function.Surjective c) (hd : Function.Exact d c) (hs : Function.Injective s)
    (hp : Function.Surjective p) (he : Function.Exact s p) (M : Type*) [AddCommGroup M]
    [Module A M] : Function.Exact (d.rTensor M) ((s ∘ₗ c).rTensor M) := by
  have hi : Function.Injective (s.rTensor M) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact LinearMap.lTensor_injective_of_exact_of_flat p hp s hs he M
  rw [LinearMap.rTensor_comp]
  exact hi.comp_exact_iff_exact.mpr (_root_.rTensor_exact M hd hc)

/-- The binary product of two flat modules is flat. -/
public theorem Module.Flat.of_prod_factors [Module.Flat A X] [Module.Flat A Y] :
    Module.Flat A (X × Y) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro U V _ _ _ _ g hg
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have proj (L : Type u) [AddCommGroup L] [Module A L] [Module.Flat A L]
      (f : X × Y →ₗ[A] L) : f.rTensor U z = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap g hg
    rw [tensor_square, hz, map_zero, map_zero]
  have hid : LinearMap.id (R := A) (M := X × Y) =
      LinearMap.inl A X Y ∘ₗ LinearMap.fst A X Y +
        LinearMap.inr A X Y ∘ₗ LinearMap.snd A X Y := by ext <;> simp
  have he := congrArg (fun f : X × Y →ₗ[A] X × Y => f.rTensor U z) hid
  simpa only [LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.rTensor_add,
    LinearMap.rTensor_comp, LinearMap.add_apply, LinearMap.comp_apply, proj, map_zero,
    add_zero] using he
