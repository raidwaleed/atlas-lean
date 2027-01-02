/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.SerreTheorems

/-!
# The Mumford–Kleiman criterion for uniform vanishing and generation

Let `X` be proper over a field and `B` a line bundle with a finite family of global sections
`s j` whose nonvanishing loci `V j` are affine and cover `X`. Let `𝒩` be any class of line
bundles on `X`. For a coherent sheaf `F`, consider the twists of `N ⊗ F` by powers of `B` as
`N` ranges over `𝒩`.

* `UniformVanishing.of_bounded_forall` gives uniform vanishing and global generation for
  every coherent `F` from bounds on the first cohomology. For each `F` and each sufficiently
  large exponent, the bound may depend on the exponent but not on `N`.
* `exists_forall_subsingleton_two_le` proves the induction step in degrees at least two.
* `UniformVanishing.of_bounded` handles degree one: equality of successive dimensions forces
  sections on the cokernel of multiplication by `s j` to lift, and lifting persists.
* `UniformVanishing.exists_forall_generatedAt` deduces generation from uniform vanishing for
  all coherent sheaves.

The criterion uses the argument of Kleiman's proof of Lemma 6.6, which follows Mumford's
lectures. The lemma itself concerns uniform regularity of numerically trivial invertible
sheaves on a projective scheme over an algebraically closed field.

## References

* [S. L. Kleiman, *The Picard scheme* (arXiv:math/0504020v1, Lemma 6.6,
  pp. 55–56)][kleiman2005picard]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Abelian TopologicalSpace
open MathlibExt.AlgebraicGeometry.LineSectionScalars (fromTop)
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModulesCohomology.Internal
open MathlibExt.AlgebraicGeometry.SectionExt

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {l : Type u} [Field l] {q : X ⟶ Spec (.of l)}

/-- Let `X` be a scheme over a field. The twists of `N ⊗ F` by powers of `B` have no higher
cohomology from some exponent on, with one threshold for all `N` in the class `𝒩`. -/
def UniformVanishing (q : X ⟶ Spec (.of l)) (B : X.Modules) (𝒩 : X.Modules → Prop)
    (F : X.Modules) : Prop :=
  ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ N, 𝒩 N → ∀ k : ℕ, 0 < k → Subsingleton (H q (twists B (N ⊗ F) t) k)

/-! ### Twists of tensor products by the line bundles of the class -/

section Common

variable {B : X.Modules}

variable (B) in
/-- Tensor product with `N`, followed by the `t`-th twist by `B`. -/
private noncomputable abbrev tw (N : X.Modules) (t : ℕ) : X.Modules ⥤ X.Modules :=
  tensorLeft N ⋙ twistsFunctor B t

private theorem shortExact_tw (hB : IsLineBundle B) {N : X.Modules} (hN : IsLineBundle N) (t : ℕ)
    {S : ShortComplex X.Modules}
    (hS : S.ShortExact) : (S.map (tw B N t)).ShortExact :=
  shortExact_twists hB (shortExact_twist hN hS) t

-- The braiding which moves `N` past `M`.
private noncomputable def tensorComm (M N E : X.Modules) : M ⊗ (N ⊗ E) ≅ N ⊗ (M ⊗ E) :=
  (α_ M N E).symm ≪≫ whiskerRightIso (β_ M N) E ≪≫ α_ N M E

private theorem mulSec_tensorComm (M : X.Modules) {N : X.Modules} (σ : Γ(N, ⊤)) (E : X.Modules) :
    M ◁ mulSec σ E ≫ (tensorComm M N E).hom = mulSec σ (M ⊗ E) :=
  braided_aux (fromTop N σ) M E

-- Moving a tensor factor `N` out of the twists by `M`.
private noncomputable def twistsTensorIso (M N E : X.Modules) :
    (t : ℕ) → (twists M (N ⊗ E) t ≅ N ⊗ twists M E t)
  | 0 => Iso.refl _
  | t + 1 => whiskerLeftIso M (twistsTensorIso M N E t) ≪≫ tensorComm M N (twists M E t)

private theorem mulSec_twistsTensorIso (M : X.Modules) {N : X.Modules} (σ : Γ(N, ⊤)) (E : X.Modules)
    (t : ℕ) : (twistsFunctor M t).map (mulSec σ E) ≫ (twistsTensorIso M N E t).hom =
      mulSec σ (twists M E t) := by
  induction t with
  | zero => exact Category.comp_id _
  | succ t ih =>
    change M ◁ (twistsFunctor M t).map (mulSec σ E) ≫ M ◁ (twistsTensorIso M N E t).hom ≫
      (tensorComm M N (twists M E t)).hom = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    exact mulSec_tensorComm M σ (twists M E t)

variable (B) in
-- Moving a tensor factor `B` out of `tw B N t`.
private noncomputable def twIso (N E : X.Modules) (t : ℕ) : (tw B N t).obj (B ⊗ E) ≅ B ⊗
    (tw B N t).obj E :=
  (twistsFunctor B t).mapIso (tensorComm N B E) ≪≫ twistsTensorIso B B (N ⊗ E) t

private theorem mulSec_twIso (N : X.Modules) (σ : Γ(B, ⊤)) (E : X.Modules) (t : ℕ) :
    (tw B N t).map (mulSec σ E) ≫ (twIso B N E t).hom = mulSec σ (twists B (N ⊗ E) t) := by
  change (twistsFunctor B t).map (N ◁ mulSec σ E) ≫ (twistsFunctor B t).map (tensorComm N B E).hom ≫
    (twistsTensorIso B B (N ⊗ E) t).hom = _
  rw [← Functor.map_comp_assoc, mulSec_tensorComm, mulSec_twistsTensorIso]

-- Multiplication by a section is injective on the cohomology of all twists, if it is so from the
-- first one on.
private theorem injective_powerMap {σ : Γ(B, ⊤)} {G : X.Modules} {k : ℕ}
    (h : ∀ n, Function.Injective (post (mulSec σ (twists B G n)) ⊤ k)) (n : ℕ) :
    Function.Injective (post (powerMap σ G (Nat.zero_le n)) ⊤ k) := by
  induction n with
  | zero =>
    intro x y hxy
    rwa [powerMap_self, post_id, post_id] at hxy
  | succ n ih =>
    have h' : Function.Injective (post (powerMap σ G (Nat.le_succ n)) ⊤ k) := by
      rw [powerMap_le_succ]
      exact h n
    intro x y hxy
    rw [← powerMap_trans σ G (Nat.zero_le n) (Nat.le_succ n), post_comp, post_comp] at hxy
    exact ih (h' hxy)

end Common

/-! ### One section -/

section Step

variable {B : X.Modules} {r : ℕ} {s : Fin r → Γ(B, ⊤)} {V : Fin r → X.Opens}
  {𝒩 : X.Modules → Prop} {F : X.Modules} {j : Fin r} {N : X.Modules} {t : ℕ}

-- Multiplication by `s j` is surjective on the positive-degree cohomology of the twists of `N ⊗ F`,
-- if the kernel and cokernel of multiplication on `F` have no higher cohomology there.
private theorem surjective_step (hB : IsLineBundle B) (h𝒩 : ∀ N, 𝒩 N → IsLineBundle N) (hN : 𝒩 N)
    (hK : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (kernel (mulSec (s j) F))) k))
    (hC : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (cokernel (mulSec (s j) F))) k))
    {k : ℕ} (hk : 0 < k) :
    Function.Surjective (post (mulSec (s j) (twists B (N ⊗ F) t)) ⊤ k) := by
  have hN' := h𝒩 N hN
  intro x
  obtain ⟨y, rfl⟩ := post_iso_surjective (twIso B N F t) ⊤ k x
  obtain ⟨z, rfl⟩ := post_map_surjective q (tw B N t) (mulSec (s j) F)
    (shortExact_tw hB hN' t (Abelian.kernelImageSES_shortExact _))
    (shortExact_tw hB hN' t (ShortComplex.kernelSequence_shortExact (cokernel.π _))) hK hC hk y
  exact ⟨z, by rw [← mulSec_twIso, post_comp]⟩

-- Multiplication by `s j` is injective on the cohomology of degree at least two of the twists of
-- `N ⊗ F`, under the hypotheses of `surjective_step`.
private theorem injective_step (hB : IsLineBundle B) (h𝒩 : ∀ N, 𝒩 N → IsLineBundle N) (hN : 𝒩 N)
    (hK : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (kernel (mulSec (s j) F))) k))
    (hC : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (cokernel (mulSec (s j) F))) k))
    {k : ℕ} (hk : 1 < k) :
    Function.Injective (post (mulSec (s j) (twists B (N ⊗ F) t)) ⊤ k) := by
  have hN' := h𝒩 N hN
  rw [← mulSec_twIso]
  intro x y hxy
  rw [post_comp, post_comp] at hxy
  exact post_map_injective q (tw B N t) (mulSec (s j) F)
    (shortExact_tw hB hN' t (Abelian.kernelImageSES_shortExact _))
    (shortExact_tw hB hN' t (ShortComplex.kernelSequence_shortExact (cokernel.π _))) hK hC hk
    (post_iso_injective (twIso B N F t) ⊤ k hxy)

-- A class killed by all large powers of multiplication by `s j` is zero.
private theorem eq_zero_of_injective [IsProper q] (hB : IsLineBundle B)
    (hs : ∀ j, IsNonvanishingLocus (s j) (V j)) (hV : ∀ j, IsAffineOpen (V j)) {G : X.Modules}
    (hG : IsQC G) {k : ℕ} (hk : 0 < k)
    (h : ∀ n, Function.Injective (post (mulSec (s j) (twists B G n)) ⊤ k)) (x : H q G k) :
    x = 0 := by
  have := isSeparated_of_isProper q
  have := compactSpace_of_quasiCompact q
  have hX : AffInf X := affInf_of_isSeparated
  obtain ⟨n, hn⟩ := exists_power_eq_zero hX hB (hs j) (hV j) hG
    (fun A hA y ↦ (vanish_loc q hX (hV j) hA hk).elim y 0) x
  exact (injective_iff_map_eq_zero _).1 (injective_powerMap h n) x hn

-- The kernel and cokernel of multiplication by `s j` on a sheaf supported in `T`.
private theorem suppIn_kernel_cokernel (hB : IsLineBundle B)
    (hs : ∀ j, IsNonvanishingLocus (s j) (V j)) {T : Set X} (hT : IsClosed T) (hFT : SuppIn F T) :
    SuppIn (kernel (mulSec (s j) F)) (T \ V j) ∧ SuppIn (cokernel (mulSec (s j) F)) (T \ V j) :=
  ⟨suppIn_diff hT (hFT.of_mono (kernel.ι _)) (suppIn_kernel_mulSec (hs j) F),
    suppIn_diff hT ((hFT.twist (L := B) hB).of_epi (cokernel.π _))
      (suppIn_cokernel_mulSec (hs j) F)⟩

end Step

/-! ### Sums of multiples of the sections -/

section Sums

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

-- Mathlib's generic instance uses `MonoidalPreadditive X.Modules`, which here would require
-- importing `FourierMukai.Internal.TensorModels` and its dependencies. Instead use preservation
-- of coproducts, and keep both additivity instances local to this section.
private theorem additive_tensorLeft (L : X.Modules) : (tensorLeft L).Additive := by
  have : PreservesBinaryBiproducts (tensorLeft L) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additive_tensorLeft

private theorem additive_twistsFunctor (L : X.Modules) (t : ℕ) : (twistsFunctor L t).Additive := by
  induction t with
  | zero => exact inferInstanceAs (𝟭 X.Modules).Additive
  | succ t ih =>
    have := ih
    exact inferInstanceAs (twistsFunctor L t ⋙ tensorLeft L).Additive

attribute [local instance] additive_twistsFunctor

-- The value of a finite sum of morphisms on a section.
private theorem app_sum {E G : X.Modules} {ι : Type*} (S : Finset ι) (φ : ι → (E ⟶ G)) (U : X.Opens)
    (a : Γ(E, U)) : (∑ i ∈ S, φ i).app U a = ∑ i ∈ S, (φ i).app U a := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- In a short exact sequence of sheaves of modules on `X`, if the outer terms are supported in
`T`, so is the middle one. -/
theorem SuppIn.of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) {T : Set X}
    (h₁ : SuppIn S.X₁ T) (h₃ : SuppIn S.X₃ T) : SuppIn S.X₂ T := by
  intro U hU
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  have := h₁ U hU
  have := h₃ U hU
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_app_eq_of_shortExact hS U a (Subsingleton.elim _ _)
  rw [← hb, Subsingleton.elim b 0, map_zero]

-- Finite biproducts of coherent sheaves supported in `T` are coherent and supported in `T`.
private theorem isCoh_biproduct [IsLocallyNoetherian X] {T : Set X} : ∀ (n : ℕ) {ι : Type}
    [Fintype ι] (f : ι → X.Modules), Fintype.card ι = n → (∀ i, IsCoh (f i) ∧ SuppIn (f i) T) →
      IsCoh (⨁ f) ∧ SuppIn (⨁ f) T
  | 0, ι, _, f, hn, _ => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    have hz : IsZero (⨁ f) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ isEmptyElim i)
    refine ⟨⟨IsQC.of_zero hz, fun U _ ↦ ?_⟩, fun U _ ↦ subsingleton_of_isZero hz U⟩
    have := subsingleton_of_isZero hz U
    infer_instance
  | n + 1, ι, _, f, hn, hf => by
    classical
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have hS : (ShortComplex.mk (biproduct.ι f i) (cokernel.π (biproduct.ι f i))
        (cokernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hc : Fintype.card {j // j ≠ i} = n := by
      simp [hn]
    obtain ⟨h₁, h₂⟩ := isCoh_biproduct n (Subtype.restrict (fun j ↦ j ≠ i) f) hc fun j ↦ hf j
    refine ⟨IsCoh.of_X₁_X₃ hS (hf i).1 (h₁.of_iso (cokernelBiproductιIso f i).symm),
      SuppIn.of_shortExact hS (hf i).2 ?_⟩
    intro U hU
    have := h₂ U hU
    exact (injective_app_of_mono (cokernelBiproductιIso f i).hom U).subsingleton

variable {B : X.Modules} {r : ℕ} (s : Fin r → Γ(B, ⊤)) {V : Fin r → X.Opens}

-- The sum of the multiplications by the sections `s i`.
private noncomputable def sumMul (E : X.Modules) : (⨁ fun _ : Fin r ↦ E) ⟶ B ⊗ E :=
  biproduct.desc fun i ↦ mulSec (s i) E

variable {s}

private theorem epi_sumMul (hs : ∀ j, IsNonvanishingLocus (s j) (V j))
    (hcov : ∀ x : X, ∃ j, x ∈ V j) (E : X.Modules) : Epi (sumMul s E) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U c x hx ↦ ?_
  obtain ⟨j, hj⟩ := hcov x
  obtain ⟨e, he⟩ := (mulSec_app_bijective (hs j) (inf_le_right : U ⊓ V j ≤ V j) E).2
    (rs _ (inf_le_left : U ⊓ V j ≤ U) c)
  refine ⟨U ⊓ V j, inf_le_left, ⟨hx, hj⟩, (biproduct.ι (fun _ : Fin r ↦ E) j).app _ e, ?_⟩
  exact (congrArg (fun θ : E ⟶ B ⊗ E ↦ θ.app (U ⊓ V j) e)
    (biproduct.ι_desc (fun i ↦ mulSec (s i) E) j)).trans he

-- If the kernel of `sumMul s E` has no first cohomology after tensoring with `N` and twisting, then
-- the global sections of the next twist of `N ⊗ E` are sums of multiples of the sections `s i`.
private theorem exists_sum_eq (hB : IsLineBundle B) {N : X.Modules} (hN : IsLineBundle N)
    {E : X.Modules}
    [Epi (sumMul s E)] (t : ℕ) (h : Subsingleton (H q ((tw B N t).obj (kernel (sumMul s E))) 1))
    (c : Γ(B ⊗ twists B (N ⊗ E) t, ⊤)) : ∃ e : Fin r → Γ(twists B (N ⊗ E) t, ⊤),
      c = ∑ i, (mulSec (s i) (twists B (N ⊗ E) t)).app ⊤ (e i) := by
  have hS := shortExact_tw hB hN t (ShortComplex.kernelSequence_shortExact (sumMul s E))
  obtain ⟨y, hy⟩ := surjective_of_van hS (U := ⊤) (fun z ↦ h.elim z 0)
    ((twIso B N E t).inv.app ⊤ c)
  let y' : Γ((tw B N t).obj (⨁ fun _ : Fin r ↦ E), ⊤) := y
  refine ⟨fun i ↦ ((tw B N t).map (biproduct.π _ i)).app ⊤ y', ?_⟩
  have key : (tw B N t).map (sumMul s E) ≫ (twIso B N E t).hom =
      ∑ i, (tw B N t).map (biproduct.π _ i) ≫ mulSec (s i) (twists B (N ⊗ E) t) := by
    rw [sumMul, biproduct.desc_eq, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Functor.map_comp, Category.assoc, mulSec_twIso]
  have h₁ : ((tw B N t).map (sumMul s E) ≫ (twIso B N E t).hom).app ⊤ y' = ∑ i,
      ((tw B N t).map (biproduct.π _ i) ≫ mulSec (s i) (twists B (N ⊗ E) t)).app ⊤ y' := by
    rw [key, app_sum]
  refine Eq.trans ?_ h₁
  change c = (twIso B N E t).hom.app ⊤ (((tw B N t).map (sumMul s E)).app ⊤ y')
  rw [show ((tw B N t).map (sumMul s E)).app ⊤ y' = (twIso B N E t).inv.app ⊤ c from hy]
  exact (congrArg (fun θ ↦ Scheme.Modules.Hom.app θ ⊤ c) (twIso B N E t).inv_hom_id).symm

-- If the global sections of `B ⊗ G` are sums of multiples of the sections `s i` and generate it at
-- a point where `s j` does not vanish, then the global sections of `G` generate it there.
private theorem generatedAt_of_mulSec (hs : ∀ j, IsNonvanishingLocus (s j) (V j)) {G : X.Modules}
    {x : X} {j : Fin r} (hx : x ∈ V j)
    (hsum : ∀ c : Γ(B ⊗ G, ⊤), ∃ e : Fin r → Γ(G, ⊤), c = ∑ i, (mulSec (s i) G).app ⊤ (e i))
    (hgen : GeneratedAt (B ⊗ G) x) : GeneratedAt G x := by
  intro U hxU a
  obtain ⟨W, hW, hxW, hb⟩ := hgen (U ⊓ V j) ⟨hxU, hx⟩
    ((mulSec (s j) G).app (U ⊓ V j) (rs G inf_le_left a))
  have hWV : W ≤ V j := hW.trans inf_le_right
  let m := CoherentClosure.appLin (mulSec (s j) G) W
  have hm : Function.Injective m := (mulSec_app_bijective (hs j) hWV G).1
  have coeff (i : Fin r) : ∃ f : Γ(X, W),
      rs B (le_top : W ≤ ⊤) (s i) = f • rs B (le_top : W ≤ ⊤) (s j) := by
    obtain ⟨f, hf⟩ := ((hs j).frame (le_top : W ≤ ⊤) hWV).2 (rs B le_top (s i))
    exact ⟨f, hf.symm⟩
  choose f hf using coeff
  have himg : Submodule.span Γ(X, W) (Set.range fun σ : Γ(B ⊗ G, ⊤) ↦ rs _ (le_top : W ≤ ⊤) σ) ≤
      (Submodule.span Γ(X, W) (Set.range fun g : Γ(G, ⊤) ↦ rs G (le_top : W ≤ ⊤) g)).map m := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    obtain ⟨e, rfl⟩ := hsum σ
    refine ⟨∑ i, f i • rs G le_top (e i), Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e i, rfl⟩), ?_⟩
    simp only [rs, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    change f i • (mulSec (s j) G).app W (rs G le_top (e i)) =
      rs _ le_top ((mulSec (s i) G).app ⊤ (e i))
    rw [← app_rs, mulSec_app, mulSec_app, hf i, Scheme.Modules.tensorSections_smul_left]
  have hb' : m (rs G (hW.trans inf_le_left) a) ∈
      (Submodule.span Γ(X, W) (Set.range fun g : Γ(G, ⊤) ↦ rs G (le_top : W ≤ ⊤) g)).map m := by
    refine himg ?_
    convert hb using 1
    change (mulSec (s j) G).app W (rs G _ a) = rs _ hW ((mulSec (s j) G).app _ (rs G _ a))
    rw [← app_rs, rs_rs]
  obtain ⟨y, hy, hmy⟩ := hb'
  exact ⟨W, hW.trans inf_le_left, hxW, hm hmy ▸ hy⟩

end Sums

/-! ### Mumford's argument -/

section Mumford

variable {B : X.Modules} {r : ℕ} {s : Fin r → Γ(B, ⊤)} {V : Fin r → X.Opens} {F : X.Modules}
  {j : Fin r} {N : X.Modules} {t : ℕ}

-- A morphism which is surjective on global sections is surjective on `H⁰`, and conversely.
private theorem surjective_post_zero_iff {A A' : X.Modules} (φ : A ⟶ A') :
    Function.Surjective (post φ ⊤ 0) ↔ Function.Surjective (φ.app ⊤) := by
  constructor
  · intro h c
    obtain ⟨z, hz⟩ := h (Ext.mk₀ ((secEquiv ⊤ A').symm c))
    obtain ⟨α, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    have h₁ : α ≫ φ = (secEquiv ⊤ A').symm c := (Ext.mk₀_bijective _ _).1
      ((Ext.mk₀_comp_mk₀ α φ).symm.trans hz)
    refine ⟨secEquiv ⊤ A α, ?_⟩
    rw [← secEquiv_comp, h₁, Equiv.apply_symm_apply]
  · intro h y
    obtain ⟨β, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨a, ha⟩ := h (secEquiv ⊤ A' β)
    refine ⟨Ext.mk₀ ((secEquiv ⊤ A).symm a), (Ext.mk₀_comp_mk₀ _ _).trans
      (congrArg Ext.mk₀ ((secEquiv ⊤ A').injective ?_))⟩
    rw [secEquiv_comp, Equiv.apply_symm_apply, ha]

/-- The sections of the twists of `N ⊗ (B ⊗ F)` map onto those of `N ⊗ C`, with `C` the cokernel of
multiplication by `s j`. -/
private def Lifts (s : Fin r → Γ(B, ⊤)) (j : Fin r) (N F : X.Modules) (t : ℕ) : Prop :=
  Function.Surjective (((tw B N t).map (cokernel.π (mulSec (s j) F))).app ⊤)

variable (q)

private theorem map_fac_tw (N : X.Modules) (t : ℕ) {E G : X.Modules} (φ : E ⟶ G) :
    (tw B N t).map (Abelian.factorThruImage φ) ≫ (tw B N t).map (Abelian.image.ι φ) =
      (tw B N t).map φ := by
  rw [← Functor.map_comp, Abelian.image.fac]

-- If the kernel of multiplication by `s j` has no first and second cohomology after tensoring with
-- `N` and twisting, the lifting property makes multiplication by `s j` injective on the first
-- cohomology of the twists of `N ⊗ F`.
private theorem injective_of_lifts (hB : IsLineBundle B) (hN : IsLineBundle N)
    (hK : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (kernel (mulSec (s j) F))) k))
    (hl : Lifts s j N F t) :
    Function.Injective (post (mulSec (s j) (twists B (N ⊗ F) t)) ⊤ 1) := by
  let φ := mulSec (s j) F
  have h₁ := shortExact_tw hB hN t (Abelian.kernelImageSES_shortExact φ)
  have h₂ := shortExact_tw hB hN t (ShortComplex.kernelSequence_shortExact (cokernel.π φ))
  rw [← mulSec_twIso, ← map_fac_tw]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  rw [post_comp, post_comp] at hx
  have hx' := (injective_iff_map_eq_zero _).1 (post_iso_injective (twIso B N F t) ⊤ 1) _ hx
  -- the image of `x` in the first cohomology of the image of `φ` is zero
  have hy : post ((tw B N t).map (Abelian.factorThruImage φ)) ⊤ 1 x = 0 := by
    obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ (Zf (⊤ : X.Opens)) h₂ _ hx' (n₀ := 0) rfl
    obtain ⟨z, rfl⟩ := (surjective_post_zero_iff _).2 hl c
    rw [← hc]
    refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans ?_
    refine (congrArg (fun w ↦ Ext.comp z w (zero_add 1)) h₂.comp_extClass).trans ?_
    exact Ext.comp_zero _ _ _ _ _
  obtain ⟨y, hy'⟩ := Ext.covariant_sequence_exact₂ (Zf (⊤ : X.Opens)) h₁ x hy
  rw [← hy', show y = 0 from (hK 1 one_pos).elim _ _]
  exact Ext.zero_comp _ _ _ _ _

-- Under the hypotheses of `surjective_step`, if multiplication by `s j` is injective on the first
-- cohomology of the twists of `N ⊗ F`, then the lifting property holds.
private theorem lifts_of_injective (hB : IsLineBundle B) (hN : IsLineBundle N)
    (hK : ∀ k : ℕ, 0 < k → Subsingleton (H q ((tw B N t).obj (kernel (mulSec (s j) F))) k))
    (h : Function.Injective (post (mulSec (s j) (twists B (N ⊗ F) t)) ⊤ 1)) :
    Lifts s j N F t := by
  let φ := mulSec (s j) F
  have h₁ := shortExact_tw hB hN t (Abelian.kernelImageSES_shortExact φ)
  have h₂ := shortExact_tw hB hN t (ShortComplex.kernelSequence_shortExact (cokernel.π φ))
  rw [← mulSec_twIso, ← map_fac_tw] at h
  refine (surjective_post_zero_iff _).1 fun c ↦ ?_
  refine Ext.covariant_sequence_exact₃ (Zf (⊤ : X.Opens)) h₂ c (n₁ := 1) rfl ?_
  -- the class `c` maps to zero in the first cohomology of the image of `φ`
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (Zf (⊤ : X.Opens)) h₁
    (c.comp h₂.extClass (zero_add 1)) (n₁ := 2) rfl ((hK 2 two_pos).elim _ _)
  let x' : HOn ⊤ (twists B (N ⊗ F) t) 1 := x
  have hx' : post ((tw B N t).map (Abelian.factorThruImage φ)) ⊤ 1 x' =
      c.comp h₂.extClass (zero_add 1) := hx
  have e₁ : h₂.extClass.comp (Ext.mk₀ ((tw B N t).map (Abelian.image.ι φ))) (add_zero 1) = 0 :=
    h₂.extClass_comp
  have h₃ : post (((tw B N t).map (Abelian.factorThruImage φ) ≫
      (tw B N t).map (Abelian.image.ι φ)) ≫ (twIso B N F t).hom) ⊤ 1 x' = 0 := by
    rw [post_comp, post_comp, hx']
    have e₂ : post ((tw B N t).map (Abelian.image.ι φ)) ⊤ 1
        (c.comp h₂.extClass (zero_add 1)) = 0 := by
      change (c.comp h₂.extClass (zero_add 1)).comp (Ext.mk₀ _) (add_zero 1) = 0
      refine (Ext.comp_assoc c h₂.extClass (Ext.mk₀ ((tw B N t).map (Abelian.image.ι φ)))
        (zero_add 1) (add_zero 1) (by omega)).trans ?_
      refine (congrArg (fun w ↦ Ext.comp c w (by omega)) e₁).trans ?_
      exact Ext.comp_zero _ _ _ _ _
    rw [e₂, map_zero]
  have h₄ : x' = 0 := (injective_iff_map_eq_zero _).1 h x' h₃
  refine hx'.symm.trans ?_
  rw [h₄, map_zero]
  rfl

-- The lifting property passes to the next twist, if the sections of the next twist of `N ⊗ C` are
-- sums of multiples of the sections `s i`.
private theorem lifts_succ
    (hsum : ∀ c : Γ(B ⊗ (tw B N t).obj (cokernel (mulSec (s j) F)), ⊤),
      ∃ e : Fin r → Γ((tw B N t).obj (cokernel (mulSec (s j) F)), ⊤),
        c = ∑ i, (mulSec (s i) ((tw B N t).obj (cokernel (mulSec (s j) F)))).app ⊤ (e i))
    (hl : Lifts s j N F t) : Lifts s j N F (t + 1) := by
  intro c
  obtain ⟨e, rfl⟩ := hsum c
  choose g hg using fun i ↦ hl (e i)
  refine ⟨∑ i, (mulSec (s i) ((tw B N t).obj (B ⊗ F))).app ⊤ (g i), ?_⟩
  change (B ◁ (tw B N t).map (cokernel.π (mulSec (s j) F))).app ⊤ (∑ i, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hg i]
  exact congrArg (fun θ ↦ Scheme.Modules.Hom.app θ ⊤ (g i))
    (mulSec_naturality (s i) ((tw B N t).map (cokernel.π (mulSec (s j) F)))).symm

end Mumford

variable [IsProper q] {B : X.Modules} (hB : IsLineBundle B) {r : ℕ} {s : Fin r → Γ(B, ⊤)}
  {V : Fin r → X.Opens} (hs : ∀ j, IsNonvanishingLocus (s j) (V j))
  (hV : ∀ j, IsAffineOpen (V j)) {𝒩 : X.Modules → Prop} (h𝒩 : ∀ N, 𝒩 N → IsLineBundle N)
include hB hs hV h𝒩

/-- **Uniform vanishing in degrees at least two.** Let `X` be proper over a field, `B` a line
bundle with a finite family of sections whose nonvanishing loci `V j` are affine, and `𝒩` a
class of line bundles. Let `F` be a coherent sheaf supported in a closed subset `T`. Suppose
that for some `j`, uniform vanishing holds for every coherent sheaf supported in `T \ V j`.
Then the twists of `N ⊗ F` by powers of `B` have no cohomology in degrees at least two from
some exponent on, with one threshold for all `N` in `𝒩`. -/
theorem exists_forall_subsingleton_two_le {F : X.Modules} (hF : IsCoh F) {T : Set X}
    (hT : IsClosed T) (hFT : SuppIn F T) (j : Fin r)
    (small : ∀ G, IsCoh G → SuppIn G (T \ V j) → UniformVanishing q B 𝒩 G) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ N, 𝒩 N → ∀ k : ℕ, 2 ≤ k →
      Subsingleton (H q (twists B (N ⊗ F) t) k) := by
  have := isLocallyNoetherian_of_locallyOfFiniteType q
  let φ := mulSec (s j) F
  have hBF : IsCoh (B ⊗ F) := hF.twist hB
  obtain ⟨hKs, hCs⟩ := suppIn_kernel_cokernel hB hs (j := j) hT hFT
  obtain ⟨t₁, h₁⟩ := small _ (hF.kernel φ hBF.isQC) hKs
  obtain ⟨t₂, h₂⟩ := small _ (.cokernel φ hF.isQC hBF) hCs
  refine ⟨max t₁ t₂, fun t ht N hN k hk ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  refine eq_zero_of_injective hB hs hV (j := j)
    (isQC_twists hB (hF.twist (h𝒩 N hN)).isQC t) (by omega) (fun n ↦ ?_) x
  rw [twists_twists]
  exact injective_step hB h𝒩 hN (h₁ (t + n) (by omega) N hN) (h₂ (t + n) (by omega) N hN)
    (by omega)

/-- **Uniform vanishing from uniform bounds.** Let `X` be proper over a field, `B` a line bundle
with a finite family of sections whose nonvanishing loci `V j` are affine and cover `X`, and `𝒩`
a class of line bundles. Let `F` be a coherent sheaf supported in a closed subset `T`. Suppose
that for some `j`, uniform vanishing holds for every coherent sheaf supported in `T \ V j`.
If for each sufficiently large `t` the dimension of the first cohomology of `Bᵗ ⊗ N ⊗ F` is
bounded independently of `N` in `𝒩`, then uniform vanishing holds for `F`.

Source: [S. L. Kleiman, *The Picard scheme* (arXiv:math/0504020v1, Lemma 6.6,
pp. 55–56)][kleiman2005picard], whose proof follows Mumford's lectures (Lecture 14): the
dimensions of the first cohomology groups do not increase, and an equality propagates to all later
twists; formalized here for a class of line bundles. -/
theorem UniformVanishing.of_bounded (hcov : ∀ x : X, ∃ j, x ∈ V j) {F : X.Modules} (hF : IsCoh F)
    {T : Set X} (hT : IsClosed T) (hFT : SuppIn F T) (j : Fin r)
    (small : ∀ G, IsCoh G → SuppIn G (T \ V j) → UniformVanishing q B 𝒩 G)
    (bounded : ∃ t₁ : ℕ, ∀ t, t₁ ≤ t → ∃ b : ℕ, ∀ N, 𝒩 N →
      Module.finrank l (H q (twists B (N ⊗ F) t) 1) ≤ b) : UniformVanishing q B 𝒩 F := by
  have := isSeparated_of_isProper q
  have := isLocallyNoetherian_of_locallyOfFiniteType q
  have := compactSpace_of_quasiCompact q
  let φ := mulSec (s j) F
  have hBF : IsCoh (B ⊗ F) := hF.twist hB
  obtain ⟨hKs, hCs⟩ := suppIn_kernel_cokernel hB hs (j := j) hT hFT
  have hK : IsCoh (kernel φ) := hF.kernel φ hBF.isQC
  have hC : IsCoh (cokernel φ) := .cokernel φ hF.isQC hBF
  have := epi_sumMul hs hcov (cokernel φ)
  obtain ⟨hR₁, hR₂⟩ := isCoh_biproduct (T := T \ V j) r (fun _ : Fin r ↦ cokernel φ)
    (Fintype.card_fin r) fun _ ↦ ⟨hC, hCs⟩
  obtain ⟨t₁, h₁⟩ := small _ hK hKs
  obtain ⟨t₂, h₂⟩ := small _ hC hCs
  obtain ⟨t₃, h₃⟩ := small _ (hR₁.kernel _ (hC.twist hB).isQC)
    (hR₂.of_mono (kernel.ι (sumMul s (cokernel φ))))
  obtain ⟨t₄, h₄⟩ := exists_forall_subsingleton_two_le hB hs hV h𝒩 hF hT hFT j small
  obtain ⟨t₅, h₅⟩ := bounded
  obtain ⟨b, hb⟩ := h₅ (max (max t₁ t₂) (max t₃ t₅)) (by omega)
  refine ⟨max (max (max t₁ t₂) (max t₃ t₅) + b + 1) t₄, fun t ht N hN k hk ↦ ?_⟩
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  · exact h₄ t (by omega) N hN k hk2
  obtain rfl : k = 1 := by omega
  have hN' := h𝒩 N hN
  set t₀ := max (max t₁ t₂) (max t₃ t₅) with ht₀
  let d (t : ℕ) := Module.finrank l (H q (twists B (N ⊗ F) t) 1)
  have fin (t : ℕ) : Module.Finite l (H q (twists B (N ⊗ F) t) 1) :=
    (finCoh_of_isProper q (isCoh_twists hB (hF.twist hN') t)).1 1
  have surj (t : ℕ) (ht : t₀ ≤ t) :
      Function.Surjective (post (mulSec (s j) (twists B (N ⊗ F) t)) ⊤ 1) :=
    surjective_step hB h𝒩 hN (h₁ t (by omega) N hN) (h₂ t (by omega) N hN) one_pos
  have hle (t : ℕ) (ht : t₀ ≤ t) : d (t + 1) ≤ d t := by
    have := fin t
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := H.map (f := q) (mulSec (s j) (twists B (N ⊗ F) t)) 1) (surj t ht)
  -- some step between `t₀` and `t₀ + b` does not lower the dimension
  have step : ∃ t', t₀ ≤ t' ∧ t' ≤ t₀ + b ∧ d (t' + 1) = d t' := by
    by_contra! hne
    have key (n : ℕ) (hn : n ≤ b + 1) : d (t₀ + n) + n ≤ d t₀ := by
      induction n with
      | zero => simp
      | succ n ih =>
        have e₁ := hle (t₀ + n) (by omega)
        have e₂ := hne (t₀ + n) (by omega) (by omega)
        have e₃ := ih (by omega)
        rw [show t₀ + (n + 1) = t₀ + n + 1 by omega]
        omega
    have e₁ := key (b + 1) le_rfl
    have e₂ := hb N hN
    change d t₀ ≤ b at e₂
    omega
  obtain ⟨t', ht'₀, ht'b, heq⟩ := step
  -- from there on, the lifting property holds
  have lifts (n : ℕ) : Lifts s j N F (t' + n) := by
    induction n with
    | zero =>
      refine lifts_of_injective q hB hN' (h₁ t' (by omega) N hN) ?_
      have := fin t'
      have := fin (t' + 1)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := H.map (f := q) (mulSec (s j) (twists B (N ⊗ F) t')) 1) heq.symm).2 (surj t' ht'₀)
    | succ n ih =>
      exact lifts_succ
        (exists_sum_eq hB hN' (t' + n) (h₃ (t' + n) (by omega) N hN 1 one_pos)) ih
  refine subsingleton_of_forall_eq 0 fun x ↦ eq_zero_of_injective hB hs hV (j := j)
    (isQC_twists hB (hF.twist hN').isQC t) one_pos (fun n ↦ ?_) x
  rw [twists_twists]
  obtain ⟨m, hm⟩ : ∃ m, t + n = t' + m := ⟨t + n - t', by omega⟩
  rw [hm]
  exact injective_of_lifts q hB hN' (h₁ (t' + m) (by omega) N hN) (lifts m)

/-- **Uniform generation from uniform vanishing.** Let `X` be proper over a field, `B` a line
bundle with a finite family of sections whose nonvanishing loci `V j` are affine and cover `X`,
and `𝒩` a class of line bundles. If all coherent sheaves satisfy uniform vanishing, then for
each coherent sheaf `F` the twists of `N ⊗ F` by powers of `B` are generated by global sections
from some exponent on, with one threshold for all `N` in `𝒩`. -/
theorem UniformVanishing.exists_forall_generatedAt (hcov : ∀ x : X, ∃ j, x ∈ V j)
    (h : ∀ G, IsCoh G → UniformVanishing q B 𝒩 G) {F : X.Modules} (hF : IsCoh F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ N, 𝒩 N → ∀ x, GeneratedAt (twists B (N ⊗ F) t) x := by
  have := isSeparated_of_isProper q
  have := isLocallyNoetherian_of_locallyOfFiniteType q
  have := compactSpace_of_quasiCompact q
  have hX : AffInf X := affInf_of_isSeparated
  have := epi_sumMul hs hcov F
  have hR : IsCoh (kernel (sumMul s F)) := (isCoh_biproduct (T := Set.univ) r
    (fun _ : Fin r ↦ F) (Fintype.card_fin r) fun _ ↦ ⟨hF, suppIn_univ F⟩).1.kernel _
    (hF.twist hB).isQC
  obtain ⟨t₀, h₀⟩ := h _ hR
  refine ⟨t₀, fun t ht N hN x ↦ ?_⟩
  have hN' := h𝒩 N hN
  have ev : ∀ᶠ n in Filter.atTop, ∀ y : X, GeneratedAt (twists B (N ⊗ F) n) y := by
    filter_upwards [Filter.eventually_all.2 fun j : Fin r ↦
      eventually_generatedAt hX hB (hs j) (hV j) (hF.twist hN')] with n hn y
    obtain ⟨j, hj⟩ := hcov y
    exact hn j y hj
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 ev
  obtain ⟨j, hj⟩ := hcov x
  suffices ∀ d, GeneratedAt (twists B (N ⊗ F) (t + d)) x → GeneratedAt (twists B (N ⊗ F) t) x from
    this n₀ (hn₀ _ (by omega) x)
  intro d
  induction d with
  | zero => exact id
  | succ d ih =>
    intro hd
    exact ih (generatedAt_of_mulSec hs hj
      (exists_sum_eq hB hN' (t + d) (h₀ (t + d) (by omega) N hN 1 one_pos)) hd)

/-- **Mumford–Kleiman criterion for a class of line bundles.** Let `X` be proper over a field
and let `B` be a line bundle with a finite family of sections whose nonvanishing loci are affine
and cover `X`. Let `𝒩` be a class of line bundles.
Suppose that for each coherent `G` and each sufficiently large `t`, the first cohomology of
`Bᵗ ⊗ N ⊗ G` has dimension bounded independently of `N` in the class `𝒩`. The bound may depend
on `G` and `t`. Then for each coherent `F`, a single threshold works for all `N` in the class:
from that twist on, `Bᵗ ⊗ N ⊗ F` is generated by global sections and has no higher cohomology.

Source: the argument of [S. L. Kleiman, *The Picard scheme* (arXiv:math/0504020v1, Lemma 6.6,
pp. 55–56)][kleiman2005picard], following Mumford. Kleiman proves uniform regularity for
numerically trivial invertible sheaves on a projective scheme over an algebraically closed
field. Here the first-cohomology bound is a hypothesis on an arbitrary class. -/
theorem UniformVanishing.of_bounded_forall (hcov : ∀ x : X, ∃ j, x ∈ V j)
    (bounded : ∀ G : X.Modules, IsCoh G → ∃ t₁ : ℕ, ∀ t, t₁ ≤ t → ∃ b : ℕ, ∀ N, 𝒩 N →
      Module.finrank l (H q (twists B (N ⊗ G) t) 1) ≤ b) {F : X.Modules} (hF : IsCoh F) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ∀ N, 𝒩 N → (∀ x, GeneratedAt (twists B (N ⊗ F) t) x) ∧
      ∀ k : ℕ, 0 < k → Subsingleton (H q (twists B (N ⊗ F) t) k) := by
  have := isLocallyNoetherian_of_locallyOfFiniteType q
  have := compactSpace_of_quasiCompact q
  have : IsNoetherian X := {}
  have van (T : Closeds X) : ∀ G : X.Modules, IsCoh G → SuppIn G T → UniformVanishing q B 𝒩 G := by
    induction T using WellFoundedLT.induction with
    | _ T ih =>
      intro G hG hGT
      rcases (T : Set X).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · have hz : IsZero G := isZero_of_affine fun U _ ↦ hGT U (he ▸ Set.disjoint_empty _)
        exact ⟨0, fun t _ N _ k _ ↦ H.subsingleton_of_isZero
          ((twistsFunctor B t).map_isZero ((tensorLeft N).map_isZero hz)) k⟩
      obtain ⟨j, hj⟩ := hcov x
      let W : Closeds X := ⟨(T : Set X) \ V j, T.isClosed.sdiff (V j).isOpen⟩
      have hw : W < T := lt_of_le_not_ge (show (W : Set X) ⊆ T from Set.sdiff_subset)
        (fun h ↦ (show x ∈ (T : Set X) \ V j from h hx).2 hj)
      exact UniformVanishing.of_bounded hB hs hV h𝒩 hcov hG T.isClosed hGT j (ih W hw)
        (bounded G hG)
  have all (G : X.Modules) (hG : IsCoh G) := van ⊤ G hG (suppIn_univ G)
  obtain ⟨a, ha⟩ := all F hF
  obtain ⟨b, hb⟩ := UniformVanishing.exists_forall_generatedAt hB hs hV h𝒩 hcov all hF
  exact ⟨max a b, fun t ht N hN ↦ ⟨hb t (le_of_max_le_right ht) N hN,
    ha t (le_of_max_le_left ht) N hN⟩⟩

end MathlibExt.AlgebraicGeometry.ModulesCohomology
