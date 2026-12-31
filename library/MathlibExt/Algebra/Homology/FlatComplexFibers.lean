/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import MathlibExt.RingTheory.Spectrum.Prime.FiberDimension
import Mathlib.RingTheory.Flat.Equalizer
import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection
import Mathlib.Tactic

/-!
# Fibres of bounded complexes of flat modules

Let `A` be a Noetherian ring and `C⁰ ⟶ C¹ ⟶ ⋯` a bounded complex of flat `A`-modules whose homology
modules are finitely generated. For a prime `y` of `A`, let `κ(y) ⊗ C` be the complex over the
residue field `κ(y)` which is obtained from `C` by extension of scalars.

* `upperSemicontinuous_finrank_homology`: in every degree, the dimension of the homology of
  `κ(y) ⊗ C` is an upper semicontinuous function of `y`.
* `isLocallyConstant_sum_finrank_homology`: the alternating sum of these dimensions is a locally
  constant function of `y`.

The modules `Cⁿ` need not be finitely generated. An example is the complex of the sections of a
coherent sheaf, flat over `A`, over the intersections of the members of a finite affine cover of a
proper scheme over `A`.

## Proof

Going down from the highest degree, we replace the differential `Cⁿ ⟶ Cⁿ⁺¹` by a map `a` from `Cⁿ`
to a flat module `P`, which has the same kernel after every tensor product, and whose cokernel `W₁`
is finitely generated. Choose a map from a finite free module `Aᵏ` to `P` which is surjective onto
`W₁`. Let `P₀` be the fibre product of `Cⁿ` and `Aᵏ` over `P`. It is flat, as the kernel of a
surjective map between flat modules. The differential `Cⁿ⁻¹ ⟶ Cⁿ` gives a map from `Cⁿ⁻¹` to `P₀`,
with the same kernel after every tensor product. Its cokernel `W₀` is finitely generated, because
the kernel of `W₀ ⟶ Aᵏ` is the homology of `C` in degree `n`. This is the next step
(`Internal.exists_step`).

For every `A`-algebra `B`, the kernel of `B ⊗ W₀ ⟶ B ⊗ Aᵏ` is the homology of `B ⊗ C` in degree `n`,
and the cokernel is `B ⊗ W₁`. So the dimension of the homology of `κ(y) ⊗ C` in degree `n` is
`dim (κ(y) ⊗ W₀) + dim (κ(y) ⊗ W₁) - k`. Both fibre dimensions are upper semicontinuous
(`Module.upperSemicontinuous_finrank_fiber`). In the alternating sum over all degrees, only the
fibre dimension of the last `W₀` remains, up to a constant. This last module is flat, so its fibre
dimension is locally constant.

## References

* D. Mumford, *Abelian Varieties*, §5 (not read; unverified)
-/

@[expose] public section

open TensorProduct LinearMap Topology

universe u v w

namespace MathlibExt.Algebra.Homology.FlatComplex

/-! ### The cohomology of three modules -/

section Coh

variable {R : Type*} [CommRing R] {E C P : Type*} [AddCommGroup E] [Module R E] [AddCommGroup C]
  [Module R C] [AddCommGroup P] [Module R P]

/- The cohomology of `E ⟶ C ⟶ P` at `C`. -/
abbrev Internal.Coh (e : E →ₗ[R] C) (a : C →ₗ[R] P) : Type _ :=
  ker a ⧸ (range e).submoduleOf (ker a)

end Coh

open Internal

section Coh

variable {R : Type*} [CommRing R] {E C P : Type*} [AddCommGroup E] [Module R E] [AddCommGroup C]
  [Module R C] [AddCommGroup P] [Module R P]

-- The cohomology depends only on the kernel of the second map.
private theorem finrank_coh_congr {P' : Type*} [AddCommGroup P'] [Module R P'] (e : E →ₗ[R] C)
    {a : C →ₗ[R] P} {a' : C →ₗ[R] P'} (h : ker a = ker a') :
    Module.finrank R (Coh e a) = Module.finrank R (Coh e a') :=
  congrArg (fun S : Submodule R C ↦ Module.finrank R (S ⧸ (range e).submoduleOf S)) h

-- Let `F'` be the fibre product of `C'` and `K'` over the target of `a'`. The cohomology is the
-- kernel of a map to `K'`.
private theorem nonempty_coh_equiv {E' C' P' F' K' W' : Type*} [AddCommGroup E'] [Module R E']
    [AddCommGroup C'] [Module R C'] [AddCommGroup P'] [Module R P'] [AddCommGroup F'] [Module R F']
    [AddCommGroup K'] [Module R K'] [AddCommGroup W'] [Module R W'] {e : E' →ₗ[R] C'}
    {a : C' →ₗ[R] P'} (p : F' →ₗ[R] C') (q : F' →ₗ[R] K') (t : E' →ₗ[R] F') (m : F' →ₗ[R] W')
    (θ : W' →ₗ[R] K') (hp : ∀ x, p (t x) = e x) (hq : ∀ x, q (t x) = 0)
    (hinj : ∀ x, p x = 0 → q x = 0 → x = 0) (hsurj : ∀ c, a c = 0 → ∃ x, p x = c ∧ q x = 0)
    (hap : ∀ x, q x = 0 → a (p x) = 0) (hm : Function.Surjective m)
    (hmt : ∀ x, m x = 0 ↔ ∃ y, t y = x) (hθ : ∀ x, θ (m x) = q x) :
    Nonempty (Coh e a ≃ₗ[R] ker θ) := by
  let Φ : ker q →ₗ[R] ker θ := (m.domRestrict (ker q)).codRestrict _ fun x ↦ by
    rw [mem_ker, domRestrict_apply, hθ]; exact x.2
  let π : ker q →ₗ[R] ker a := (p.domRestrict (ker q)).codRestrict _ fun x ↦ hap x x.2
  let Ψ : ker q →ₗ[R] Coh e a := ((range e).submoduleOf (ker a)).mkQ ∘ₗ π
  have hΦ : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := hm w
    exact ⟨⟨x, (hθ x).symm.trans hw⟩, rfl⟩
  have hΨ : Function.Surjective Ψ := by
    refine (Submodule.mkQ_surjective _).comp ?_
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, hx'⟩ := hsurj c hc
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  have h : ker Φ = ker Ψ := by
    ext x
    rw [mem_ker, mem_ker]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hmt x).1 (congrArg Subtype.val hx)
      exact ⟨y, by rw [← hp, hy]; rfl⟩
    · rintro ⟨y, hy⟩
      refine Subtype.ext ((hmt x).2 ⟨y, ?_⟩)
      refine sub_eq_zero.1 (hinj _ ?_ ?_)
      · rw [map_sub, hp, sub_eq_zero]; exact hy
      · rw [map_sub, hq, zero_sub, neg_eq_zero]; exact x.2
  exact ⟨(Ψ.quotKerEquivOfSurjective hΨ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h.symm ≪≫ₗ
    Φ.quotKerEquivOfSurjective hΦ⟩

end Coh

/-! ### One step of the descent -/

section Step

variable {A : Type u} [CommRing A] {E C P K : Type u} [AddCommGroup E] [Module A E]
  [AddCommGroup C] [Module A C] [AddCommGroup P] [Module A P] [AddCommGroup K] [Module A K]
  (e : E →ₗ[A] C) (a : C →ₗ[A] P) (g : K →ₗ[A] P)

-- The fibre product of `C` and `K` over `P`, and its maps.
private abbrev Fib : Submodule A (C × K) := ker (a.coprod g)

private abbrev fibP : Fib a g →ₗ[A] C := fst A C K ∘ₗ (Fib a g).subtype

private abbrev fibQ : Fib a g →ₗ[A] K := snd A C K ∘ₗ (Fib a g).subtype

variable {e a} in
private def toFib (h : a ∘ₗ e = 0) : E →ₗ[A] Fib a g := (inl A C K ∘ₗ e).codRestrict _ fun x ↦ by
  rw [mem_ker, comp_apply, inl_apply, coprod_apply, map_zero, add_zero]
  exact LinearMap.congr_fun h x

variable (M : Type u) [AddCommGroup M] [Module A M]

private theorem lTensor_fib_injective [Module.Flat A P] (hg : Function.Surjective (a.coprod g)) :
    Function.Injective ((Fib a g).subtype.lTensor M) :=
  lTensor_injective_of_exact_of_flat (a.coprod g) hg _ (Fib a g).injective_subtype
    (exact_subtype_ker_map _) M

omit [Module A P] [AddCommGroup P] in
private theorem flat_prod [Module.Flat A C] [Module.Flat A K] : Module.Flat A (C × K) := by
  refine Module.Flat.iff_rTensor_injective'.2 fun I ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h₁ : (fst A C K).lTensor I x = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := C) I.subtype
      I.injective_subtype ?_
    rw [map_zero, ← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply, hx,
      map_zero]
  have h₂ : (snd A C K).lTensor I x = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := K) I.subtype
      I.injective_subtype ?_
    rw [map_zero, ← comp_apply, rTensor_comp_lTensor, ← lTensor_comp_rTensor, comp_apply, hx,
      map_zero]
  have h : (LinearMap.id : C × K →ₗ[A] C × K) =
      inl A C K ∘ₗ fst A C K + inr A C K ∘ₗ snd A C K := by
    ext x <;> simp
  rw [← LinearMap.id_apply (R := A) x, ← lTensor_id, h, lTensor_add, lTensor_comp, lTensor_comp,
    LinearMap.add_apply, comp_apply, comp_apply, h₁, h₂, map_zero, map_zero, add_zero]

private theorem flat_fib [Module.Flat A C] [Module.Flat A P] [Module.Flat A K]
    (hg : Function.Surjective (a.coprod g)) : Module.Flat A (Fib a g) := by
  have := flat_prod (A := A) (C := C) (K := K)
  exact Module.Flat.kernel_of_surjective (a.coprod g) hg

-- The two projections are jointly injective, also after a tensor product.
private theorem fib_eq_zero [Module.Flat A P] (hg : Function.Surjective (a.coprod g))
    {x : M ⊗[A] Fib a g} (h₁ : (fibP a g).lTensor M x = 0) (h₂ : (fibQ a g).lTensor M x = 0) :
    x = 0 := by
  refine lTensor_fib_injective a g M hg ?_
  rw [map_zero]
  have h : (Fib a g).subtype = inl A C K ∘ₗ fibP a g + inr A C K ∘ₗ fibQ a g := by
    ext x <;> simp
  have h₃ : (Fib a g).subtype.lTensor M x = (inl A C K).lTensor M ((fibP a g).lTensor M x) +
      (inr A C K).lTensor M ((fibQ a g).lTensor M x) := by
    rw [← comp_apply, ← comp_apply, ← lTensor_comp, ← lTensor_comp, ← LinearMap.add_apply,
      ← lTensor_add, ← h]
  rw [h₃, h₁, h₂, map_zero, map_zero, add_zero]

-- The elements of the fibre product, also after a tensor product.
private theorem exists_fib (hg : Function.Surjective (a.coprod g)) {c : M ⊗[A] C} {k : M ⊗[A] K}
    (h : a.lTensor M c + g.lTensor M k = 0) :
    ∃ x : M ⊗[A] Fib a g, (fibP a g).lTensor M x = c ∧ (fibQ a g).lTensor M x = k := by
  have h' : (a.coprod g).lTensor M ((inl A C K).lTensor M c + (inr A C K).lTensor M k) = 0 := by
    rw [map_add, ← comp_apply, ← comp_apply, ← lTensor_comp, ← lTensor_comp, coprod_inl,
      coprod_inr, h]
  obtain ⟨x, hx⟩ := (lTensor_exact M (exact_subtype_ker_map (a.coprod g)) hg _).1 h'
  refine ⟨x, ?_, ?_⟩
  · rw [lTensor_comp, comp_apply, hx, map_add, ← comp_apply, ← comp_apply, ← lTensor_comp,
      ← lTensor_comp, fst_comp_inl, fst_comp_inr, lTensor_id, lTensor_zero, id_apply,
      LinearMap.zero_apply, add_zero]
  · rw [lTensor_comp, comp_apply, hx, map_add, ← comp_apply, ← comp_apply, ← lTensor_comp,
      ← lTensor_comp, snd_comp_inl, snd_comp_inr, lTensor_id, lTensor_zero, id_apply,
      LinearMap.zero_apply, zero_add]

private theorem fib_add (x : Fib a g) : a (fibP a g x) + g (fibQ a g x) = 0 := x.2

end Step

section Step

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {E C P : Type u} [AddCommGroup E]
  [Module A E] [AddCommGroup C] [Module A C] [AddCommGroup P] [Module A P]

/- Let `E ⟶ C ⟶ P` be linear maps with composite zero, where `C` and `P` are flat, and the cokernel
of `C ⟶ P` and the cohomology at `C` are finitely generated. There are a flat module `P₀`, a map
`a₀ : E ⟶ P₀` with the kernel of `E ⟶ C`, a finitely generated cokernel `W₀` of `a₀`, and maps
`W₀ ⟶ Aᵏ ⟶ W₁` to the cokernel `W₁` of `C ⟶ P`, such that, for every `A`-algebra `B`, the
cohomology of `B ⊗ E ⟶ B ⊗ C ⟶ B ⊗ P` is the kernel of `B ⊗ W₀ ⟶ B ⊗ Aᵏ`. The sequence
`W₀ ⟶ Aᵏ ⟶ W₁ ⟶ 0` is exact, and so it remains exact after the base change to `B`. -/
theorem Internal.exists_step (e : E →ₗ[A] C) (a : C →ₗ[A] P) (h : a ∘ₗ e = 0) [Module.Flat A C]
    [Module.Flat A P] [Module.Finite A (P ⧸ range a)] [Module.Finite A (Coh e a)] :
    ∃ (k : ℕ) (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀) (a₀ : E →ₗ[A] P₀)
      (θ : (P₀ ⧸ range a₀) →ₗ[A] (Fin k → A)) (r : (Fin k → A) →ₗ[A] P ⧸ range a),
      Module.Flat A P₀ ∧ Module.Finite A (P₀ ⧸ range a₀) ∧ ker a₀ = ker e ∧
      (∀ (M : Type u) [AddCommGroup M] [Module A M], ker (a₀.lTensor M) = ker (e.lTensor M)) ∧
      Function.Surjective r ∧ Function.Exact θ r ∧ ∀ (B : Type u) [CommRing B] [Algebra A B],
        Nonempty (Coh (e.baseChange B) (a.baseChange B) ≃ₗ[B] ker (θ.baseChange B)) := by
  obtain ⟨k, r, hr⟩ := Module.Finite.exists_fin' A (P ⧸ range a)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (range a).mkQ r (Submodule.mkQ_surjective _)
  have hg' (v) : (range a).mkQ (g v) = r v := LinearMap.congr_fun hg v
  have hs : Function.Surjective (a.coprod g) := fun x ↦ by
    obtain ⟨v, hv⟩ := hr ((range a).mkQ x)
    rw [← hg', ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨c, hc⟩ := hv
    exact ⟨(-c, v), by rw [coprod_apply, map_neg, hc]; abel⟩
  let t := toFib g h
  have hp : fibP a g ∘ₗ t = e := rfl
  have hq : fibQ a g ∘ₗ t = 0 := rfl
  let θ := (range t).liftQ (fibQ a g) (by rintro _ ⟨x, rfl⟩; rfl)
  have hθ : θ ∘ₗ (range t).mkQ = fibQ a g := Submodule.liftQ_mkQ _ _ _
  have hex : Function.Exact θ r := fun v ↦ by
    constructor
    · intro hv
      rw [← hg', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
      obtain ⟨c, hc⟩ := hv
      exact ⟨(range t).mkQ ⟨(-c, v), by rw [mem_ker, coprod_apply, map_neg, hc]; abel⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := (range t).mkQ_surjective w
      rw [← hg', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨-fibP a g x, by rw [map_neg, neg_eq_iff_add_eq_zero]; exact fib_add a g x⟩
  have hker (M : Type u) [AddCommGroup M] [Module A M] :
      ker (t.lTensor M) = ker (e.lTensor M) := by
    ext x
    rw [mem_ker, mem_ker, ← hp, lTensor_comp, comp_apply]
    refine ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ fib_eq_zero a g M hs hx ?_⟩
    rw [← comp_apply, ← lTensor_comp, hq, lTensor_zero, LinearMap.zero_apply]
  have hker' : ker t = ker e := by
    ext x
    rw [mem_ker, mem_ker]
    exact ⟨fun hx ↦ congrArg (fun z ↦ fibP a g z) hx, fun hx ↦ Subtype.ext (Prod.ext hx rfl)⟩
  have hfin : Module.Finite A (Fib a g ⧸ range t) := by
    obtain ⟨E₀⟩ := nonempty_coh_equiv (e := e) (a := a) (fibP a g) (fibQ a g) t (range t).mkQ θ
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x h₁ h₂ ↦ Subtype.ext (Prod.ext h₁ h₂))
      (fun c hc ↦ ⟨⟨(c, 0), by rw [mem_ker, coprod_apply, map_zero, add_zero, hc]⟩, rfl, rfl⟩)
      (fun x hx ↦ by have := fib_add a g x; rwa [hx, map_zero, add_zero] at this)
      (Submodule.mkQ_surjective _) (fun x ↦ (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl)
      (fun _ ↦ rfl)
    have : Module.Finite A (ker θ) := Module.Finite.equiv E₀
    have : Module.Finite A ((Fib a g ⧸ range t) ⧸ ker θ) :=
      Module.Finite.equiv θ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (ker θ)
  refine ⟨k, Fib a g, inferInstance, inferInstance, t, θ, r, flat_fib a g hs, hfin, hker', hker, hr,
    hex, fun B _ _ ↦ ?_⟩
  refine nonempty_coh_equiv ((fibP a g).baseChange B) ((fibQ a g).baseChange B) (t.baseChange B)
    ((range t).mkQ.baseChange B) (θ.baseChange B) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ fib_eq_zero a g B hs) (fun c hc ↦ ?_) (fun x hx ↦ ?_)
    (lTensor_surjective B (Submodule.mkQ_surjective _))
    (lTensor_exact B (exact_map_mkQ_range t) (Submodule.mkQ_surjective _)) (fun x ↦ ?_)
  · rw [← comp_apply, ← baseChange_comp, hp]
  · rw [← comp_apply, ← baseChange_comp, hq, baseChange_zero, LinearMap.zero_apply]
  · exact exists_fib a g B hs (c := c) (k := 0) (by rw [map_zero, add_zero]; exact hc)
  · have h₁ : a ∘ₗ fibP a g + g ∘ₗ fibQ a g = 0 := LinearMap.ext (fib_add a g)
    have h₂ : a.baseChange B ((fibP a g).baseChange B x) +
        g.baseChange B ((fibQ a g).baseChange B x) = 0 := by
      rw [← comp_apply, ← comp_apply, ← baseChange_comp, ← baseChange_comp, ← LinearMap.add_apply,
        ← baseChange_add, h₁, baseChange_zero, LinearMap.zero_apply]
    rwa [hx, map_zero, add_zero] at h₂
  · rw [← comp_apply, ← baseChange_comp, hθ]

omit [IsNoetherianRing A] in
-- The dimensions of the terms of the exact sequence over a field.
private theorem finrank_coh_add {W₀ W₁ : Type u} [AddCommGroup W₀] [Module A W₀] [AddCommGroup W₁]
    [Module A W₁] [Module.Finite A W₀] [Module.Finite A W₁] {k : ℕ} (θ : W₀ →ₗ[A] (Fin k → A))
    (r : (Fin k → A) →ₗ[A] W₁) (hr : Function.Surjective r) (h : Function.Exact θ r) (L : Type u)
    [Field L] [Algebra A L] {H : Type u} [AddCommGroup H] [Module L H]
    (E₀ : H ≃ₗ[L] ker (θ.baseChange L)) : Module.finrank L H + k =
      Module.finrank L (L ⊗[A] W₀) + Module.finrank L (L ⊗[A] W₁) := by
  have h₁ := (θ.baseChange L).finrank_range_add_finrank_ker
  have h₂ := (r.baseChange L).finrank_range_add_finrank_ker
  have h₃ : range (r.baseChange L) = ⊤ := range_eq_top.2 (lTensor_surjective L hr)
  have h₄ : ker (r.baseChange L) = range (θ.baseChange L) := by
    ext x
    exact (lTensor_exact L h hr) x
  rw [h₃, h₄, finrank_top, Module.Internal.finrank_tensorProduct_fin] at h₂
  rw [E₀.finrank_eq]
  omega

end Step

/-! ### The descent -/

section Descent

open CategoryTheory

variable {A : Type u} [CommRing A] (C : CochainComplex (ModuleCat.{u} A) ℕ)

-- The cohomology of `B ⊗ C` in degree `n`.
private abbrev FibCoh (B : Type u) [CommRing B] [Algebra A B] (n : ℕ) : Type u :=
  Coh ((C.d ((ComplexShape.up ℕ).prev n) n).hom.baseChange B) ((C.d n (n + 1)).hom.baseChange B)

-- Its dimension over the residue field at `y`.
private noncomputable def hf (y : PrimeSpectrum A) (n : ℕ) : ℕ :=
  Module.finrank y.asIdeal.ResidueField (FibCoh C y.asIdeal.ResidueField n)

-- The dimension of the fibre of a module.
private noncomputable abbrev fiberDim (A : Type u) [CommRing A] (W : Type u) [AddCommGroup W]
    [Module A W] (y : PrimeSpectrum A) : ℕ :=
  Module.finrank y.asIdeal.ResidueField (y.asIdeal.ResidueField ⊗[A] W)

-- The assertion of the descent in degree `n`: the differential `Cⁿ ⟶ Cⁿ⁺¹` can be replaced by a map
-- to a flat module with the same kernel after every tensor product and with a finitely generated
-- cokernel. The fibre dimension of the cokernel is, up to a constant, the alternating sum of the
-- dimensions of the cohomology of the fibres in the degrees greater than `n`.
private def Claim (N n : ℕ) : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (a : C.X n →ₗ[A] P),
    Module.Flat A P ∧ Module.Finite A (P ⧸ range a) ∧ ker a = ker (C.d n (n + 1)).hom ∧
    (∀ (M : Type u) [AddCommGroup M] [Module A M],
      ker (a.lTensor M) = ker ((C.d n (n + 1)).hom.lTensor M)) ∧
    ∃ c : ℤ, ∀ y, ∑ i ∈ Finset.range (N - n), (-1 : ℤ) ^ i * hf C y (n + 1 + i) =
      fiberDim A (P ⧸ range a) y + c

variable {C} {N : ℕ}

private theorem claim_top (hN : ∀ n, N < n → Subsingleton (C.X n)) : Claim C N N := by
  have := hN (N + 1) (Nat.lt_succ_self N)
  have h : (C.d N (N + 1)).hom = 0 := LinearMap.ext fun x ↦ Subsingleton.elim _ _
  refine ⟨PUnit, inferInstance, inferInstance, 0, inferInstance, inferInstance, ?_,
    fun M _ _ ↦ ?_, 0, fun y ↦ ?_⟩
  · rw [h, ker_zero, ker_zero]
  · rw [h, lTensor_zero, lTensor_zero, ker_zero, ker_zero]
  · have h₀ : fiberDim A (PUnit.{u + 1} ⧸ range (0 : C.X N →ₗ[A] PUnit.{u + 1})) y = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [Nat.sub_self, Finset.sum_range_zero, h₀]
    rfl

variable [IsNoetherianRing A] [∀ n, Module.Flat A (C.X n)]
  (hfin : ∀ n, Module.Finite A (Coh (C.d ((ComplexShape.up ℕ).prev n) n).hom (C.d n (n + 1)).hom))
include hfin

private theorem Claim.step {n : ℕ} (h : Claim C N n) (j : ℕ) (hj : (ComplexShape.up ℕ).prev n = j) :
    ∃ (k : ℕ) (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀) (a₀ : C.X j →ₗ[A] P₀)
      (W₁ : Type u) (_ : AddCommGroup W₁) (_ : Module A W₁),
      Module.Flat A P₀ ∧ Module.Finite A (P₀ ⧸ range a₀) ∧ Module.Finite A W₁ ∧
      ker a₀ = ker (C.d j n).hom ∧ (∀ (M : Type u) [AddCommGroup M] [Module A M],
        ker (a₀.lTensor M) = ker ((C.d j n).hom.lTensor M)) ∧
      (∀ y, hf C y n + k = fiberDim A (P₀ ⧸ range a₀) y + fiberDim A W₁ y) ∧
      ∃ c : ℤ, ∀ y, ∑ i ∈ Finset.range (N - n), (-1 : ℤ) ^ i * hf C y (n + 1 + i) =
        fiberDim A W₁ y + c := by
  subst hj
  obtain ⟨P, _, _, a, hP, hW, hker, hker', hc⟩ := h
  let e := (C.d ((ComplexShape.up ℕ).prev n) n).hom
  have hae : a ∘ₗ e = 0 := by
    ext x
    have h₁ : e x ∈ ker (C.d n (n + 1)).hom := by
      rw [mem_ker, ← ModuleCat.comp_apply, C.d_comp_d]
      rfl
    rwa [← hker] at h₁
  have hH : Module.Finite A (Coh e a) := by
    have h₁ := hfin n
    change Module.Finite A (ker _ ⧸ (range e).submoduleOf (ker _)) at h₁
    rwa [← hker] at h₁
  obtain ⟨k, P₀, _, _, a₀, θ, r, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_step e a hae
  refine ⟨k, P₀, inferInstance, inferInstance, a₀, P ⧸ range a, inferInstance, inferInstance, h₁,
    h₂, hW, h₃, h₄, fun y ↦ ?_, hc⟩
  obtain ⟨E₀⟩ := h₇ y.asIdeal.ResidueField
  refine Eq.trans ?_ (finrank_coh_add θ r h₅ h₆ y.asIdeal.ResidueField E₀)
  refine congrArg (· + k) (finrank_coh_congr _ ?_)
  ext x
  exact (Submodule.ext_iff.1 (hker' y.asIdeal.ResidueField) x).symm

private theorem Claim.descend {m : ℕ} (h : Claim C N (m + 1)) (hm : m < N) : Claim C N m := by
  obtain ⟨k, P₀, _, _, a₀, W₁, _, _, h₁, h₂, h₃, h₄, h₅, h₆, c, hc⟩ :=
    h.step hfin m (CochainComplex.prev_nat_succ m)
  refine ⟨P₀, inferInstance, inferInstance, a₀, h₁, h₂, h₄, h₅, -k - c, fun y ↦ ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, N - m = t + 1 := ⟨N - m - 1, by omega⟩
  have hc' := hc y
  have h₆' := h₆ y
  rw [show N - (m + 1) = t by omega] at hc'
  rw [ht, Finset.sum_range_succ', pow_zero, one_mul, add_zero]
  have h₇ : ∑ i ∈ Finset.range t, (-1 : ℤ) ^ (i + 1) * hf C y (m + 1 + (i + 1)) =
      -∑ i ∈ Finset.range t, (-1 : ℤ) ^ i * hf C y (m + 1 + 1 + i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, show m + 1 + (i + 1) = m + 1 + 1 + i by omega]
    ring
  rw [h₇, hc']
  zify at h₆'
  linarith

private theorem claim (hN : ∀ n, N < n → Subsingleton (C.X n)) {n : ℕ} (hn : n ≤ N) : Claim C N n :=
  Nat.decreasingInduction' (fun _ hk _ h ↦ h.descend hfin hk) hn (claim_top hN)

private theorem upperSemicontinuous_hf (hN : ∀ n, N < n → Subsingleton (C.X n)) (n : ℕ) :
    UpperSemicontinuous fun y ↦ hf C y n := by
  obtain hn | hn := le_or_gt n N
  · obtain ⟨k, P₀, _, _, a₀, W₁, _, _, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ :=
      (claim hfin hN hn).step hfin _ rfl
    intro y r hr
    have h₇ := ((Module.upperSemicontinuous_finrank_fiber A (P₀ ⧸ range a₀)).add
      (Module.upperSemicontinuous_finrank_fiber A W₁)) y (r + k) ((h₆ y).symm.trans_lt (by
        exact Nat.add_lt_add_right hr k))
    filter_upwards [h₇] with z hz
    exact Nat.lt_of_add_lt_add_right ((h₆ z).trans_lt hz)
  · have := hN n hn
    have h₀ (y : PrimeSpectrum A) : hf C y n = 0 := by
      have : Subsingleton (y.asIdeal.ResidueField ⊗[A] C.X n) := inferInstance
      exact Module.finrank_zero_of_subsingleton
    simp only [h₀]
    exact upperSemicontinuous_const

private theorem isLocallyConstant_sum_hf (hN : ∀ n, N < n → Subsingleton (C.X n)) :
    IsLocallyConstant fun y ↦ ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * hf C y i := by
  obtain ⟨k, P₀, _, _, a₀, W₁, _, _, h₁, h₂, h₃, h₄, h₅, h₆, c, hc⟩ :=
    (claim hfin hN N.zero_le).step hfin 0 CochainComplex.prev_nat_zero
  have ha : a₀ = 0 := by
    rw [← ker_eq_top, h₄, C.shape 0 0 (by simp)]
    exact ker_zero
  subst ha
  have : Module.Flat A (P₀ ⧸ range (0 : C.X 0 →ₗ[A] P₀)) := by
    rw [range_zero]
    exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ rfl)
  have : Module.FinitePresentation A (P₀ ⧸ range (0 : C.X 0 →ₗ[A] P₀)) :=
    Module.finitePresentation_of_finite _ _
  have h₇ : (fun y ↦ ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * hf C y i) =
      (fun r : ℕ ↦ (r : ℤ) - k - c) ∘
        Module.rankAtStalk (R := A) (P₀ ⧸ range (0 : C.X 0 →ₗ[A] P₀)) := funext fun y ↦ by
    have h₈ := h₆ y
    have h₉ := hc y
    have h₁₀ : ∑ i ∈ Finset.range N, (-1 : ℤ) ^ (i + 1) * hf C y (i + 1) =
        -∑ i ∈ Finset.range (N - 0), (-1 : ℤ) ^ i * hf C y (0 + 1 + i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, show 0 + 1 + i = i + 1 by omega]
      ring
    have h₁₁ : Module.rankAtStalk (R := A) (P₀ ⧸ range (0 : C.X 0 →ₗ[A] P₀)) y =
        fiberDim A (P₀ ⧸ range (0 : C.X 0 →ₗ[A] P₀)) y := Module.rankAtStalk_eq y
    rw [Function.comp_apply, h₁₁, Finset.sum_range_succ', pow_zero, one_mul, h₁₀, h₉]
    zify at h₈
    linarith
  rw [h₇]
  exact IsLocallyConstant.comp Module.isLocallyConstant_rankAtStalk _

omit hfin [IsNoetherianRing A] [∀ n, Module.Flat A (C.X n)] in
-- The homology of a complex of modules in terms of the kernel and the range of the differentials.
private theorem nonempty_homology_equiv {R : Type v} [CommRing R]
    (K : CochainComplex (ModuleCat.{w} R) ℕ) (n : ℕ) : Nonempty (K.homology n ≃ₗ[R]
      Internal.Coh (K.d ((ComplexShape.up ℕ).prev n) n).hom (K.d n (n + 1)).hom) := by
  let S := K.sc' ((ComplexShape.up ℕ).prev n) n (n + 1)
  let e₁ : K.homology n ≅ S.homology :=
    ShortComplex.homologyMapIso (K.isoSc' _ n _ rfl (CochainComplex.next ℕ n))
  have h : range S.moduleCatToCycles = (range S.f.hom).submoduleOf (ker S.g.hom) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  exact ⟨(e₁ ≪≫ S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ h⟩

omit hfin [IsNoetherianRing A] [∀ n, Module.Flat A (C.X n)] in
private theorem finrank_homology_extendScalars_aux {κ : Type u} [Field κ] (f : A →+* κ) (n : ℕ) :
    letI := f.toAlgebra
    Module.finrank κ ((((ModuleCat.extendScalars f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C).homology n) = Module.finrank κ (FibCoh C κ n) := by
  obtain ⟨e⟩ := nonempty_homology_equiv
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℕ)).obj C) n
  exact e.finrank_eq

omit hfin [IsNoetherianRing A] [∀ n, Module.Flat A (C.X n)] in
private theorem finrank_homology_extendScalars (y : PrimeSpectrum A) (n : ℕ) :
    Module.finrank y.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology n) = hf C y n :=
  (finrank_homology_extendScalars_aux (algebraMap A y.asIdeal.ResidueField) n).trans
    (congrArg (fun i : Algebra A y.asIdeal.ResidueField ↦
      Module.finrank y.asIdeal.ResidueField (@FibCoh A _ C y.asIdeal.ResidueField _ i n))
      (Algebra.algebra_ext _ _ fun _ ↦ rfl))

end Descent

/-! ### The theorems -/

section Main

open CategoryTheory CategoryTheory.Limits

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (C : CochainComplex (ModuleCat.{u} A) ℕ)
  [∀ n, Module.Flat A (C.X n)] {N : ℕ} (hN : ∀ n, N < n → IsZero (C.X n))
  (hfin : ∀ n, Module.Finite A (C.homology n))
include hN hfin

/-- **Semicontinuity of the homology of the fibres.** Let `C` be a bounded complex `C⁰ ⟶ C¹ ⟶ ⋯` of
flat modules over a Noetherian ring `A` whose homology modules are finitely generated. The modules
`Cⁿ` need not be finitely generated. For a prime `y` of `A`, let `κ(y) ⊗ C` be the complex over the
residue field `κ(y)` which is obtained from `C` by extension of scalars. For every `n`, the function
which sends `y` to the dimension of the homology of `κ(y) ⊗ C` in degree `n` is upper semicontinuous
on the spectrum of `A`.

Related work: D. Mumford, *Abelian Varieties*, §5 (not read; unverified). -/
theorem upperSemicontinuous_finrank_homology (n : ℕ) : UpperSemicontinuous fun y : PrimeSpectrum A ↦
    Module.finrank y.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology n) := by
  simp only [finrank_homology_extendScalars]
  refine upperSemicontinuous_hf (fun n ↦ ?_)
    (fun n hn ↦ ModuleCat.subsingleton_of_isZero (hN n hn)) n
  obtain ⟨e⟩ := nonempty_homology_equiv C n
  have := hfin n
  exact Module.Finite.equiv e

/-- **The Euler characteristic of the fibres is locally constant.** Let `C` be a bounded complex
`C⁰ ⟶ C¹ ⟶ ⋯` of flat modules over a Noetherian ring `A`, with `Cⁿ = 0` for `n > N`, whose homology
modules are finitely generated. For a prime `y` of `A`, let `κ(y) ⊗ C` be the complex over the
residue field `κ(y)` which is obtained from `C` by extension of scalars. The alternating sum of the
dimensions of the homology of `κ(y) ⊗ C` is a locally constant function of `y` on the spectrum
of `A`.

Related work: D. Mumford, *Abelian Varieties*, §5 (not read; unverified). -/
theorem isLocallyConstant_sum_finrank_homology : IsLocallyConstant fun y : PrimeSpectrum A ↦
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * Module.finrank y.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology i) := by
  simp only [finrank_homology_extendScalars]
  refine isLocallyConstant_sum_hf (fun n ↦ ?_) fun n hn ↦
    ModuleCat.subsingleton_of_isZero (hN n hn)
  obtain ⟨e⟩ := nonempty_homology_equiv C n
  have := hfin n
  exact Module.Finite.equiv e

end Main

end MathlibExt.Algebra.Homology.FlatComplex
