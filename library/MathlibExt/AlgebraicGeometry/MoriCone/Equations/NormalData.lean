/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.DFSectionPullback
public import MathlibExt.AlgebraicGeometry.Modules.Determinant
public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferential
import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.Equations.Embedding
public import MathlibExt.AlgebraicGeometry.MoriCone.Equations.Jacobian
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.NormalVectors
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates
public import MathlibExt.AlgebraicGeometry.MoriCone.RationalForms
import MathlibExt.AlgebraicGeometry.RationalDifferentials.LocallyConstant
import MathlibExt.LinearAlgebra.Dual.EvaluationMaps
import MathlibExt.LinearAlgebra.Matrix.IntegerRowSpan
import MathlibExt.RingTheory.LocalRing.IsReducedOfDerivation

/-!
# 8. Equations with enough normal vectors

The key statement is `normal_presentations_omega`. Let `X` be an integral projective scheme, smooth
of relative dimension `n` over an algebraically closed field, and let `ω` be a line bundle
isomorphic to the `n`-th exterior power of the differentials. Then `NormalPresentations ω n` holds.
In chapter 5 it is explained what that means: for suitable line bundles `A` the scheme `X` is cut
out, in the coordinates of a system of `A`, by homogeneous equations of one degree whose normal
vectors at each point have the dimension that a manifold should have, and come from the Jacobian
matrix; and the determinants of normal vectors are the coordinates of a line bundle of degree at
least `(r·w - m)·deg A - deg ω` on every curve, with `r`, `w` and `m` as in chapter 5.

**The embedding** (`Equations/Embedding.lean`). Let `X` be a closed subscheme of a projective space,
and let `L` be the line bundle of its coordinates. For every line bundle `G` with a system of
sections without common zero, the products of the coordinates with the sections of `G` form a system
of `A = L ⊗ G` that has `EmbeddingCharts` (`exists_charts_tensor`): the places where one member is
not zero are affine, and every function there is a polynomial in the ratios to this member. So any
globally generated `G` is allowed, which chapters 5 and 7 need. Conversely, ratios with these
properties define a closed immersion into projective space (`isClosedImmersion_ratiosMap`).

**The equations** (`Equations/Jacobian.lean`).

1. Finitely many homogeneous polynomials of one degree `w` generate all relations between the
   ratios, in every chart after one coordinate is set to `1` (`exists_equations`,
   `exists_chartEquations`). Coordinates of points of `X` satisfy them (`solves_of_charts`).
2. Conversely, for a tuple of polynomials in one variable without common zero that satisfies the
   equations and has largest degree `d` there is a curve of genus zero on `X` of degree `d` for `A`
   (`realizes_of_charts`). The tuple defines a morphism of the affine line to projective space,
   whose image lies in `X` by `range_ratiosMap`. So it factors through `X`, and it extends to the
   projective line (chapter 9). This gives the degree `d` for the line bundle that is pulled back
   from projective space. `A` has the same degree on the curve, because both have the same
   coordinates at every point, and on a curve of genus zero the degree is the largest degree of the
   coordinate polynomials (`curveDegrees_eq_of_evaluates`, by chapter 3).
3. At every point with coordinates in `k` the normal vectors, that is, the vectors with one entry
   for each equation that satisfy, at this point, all relations among the equations, form the span
   of the columns of the Jacobian matrix, and their dimension is the number of coordinates minus
   `n + 1` (`fibre_eq_span`, `finrank_fibre`, `fibre_facts`). This is where smoothness enters, in
   the form that the ring of functions of a chart is formally smooth over the field and has
   differentials of rank `n` (`formallySmooth_sections`, `finrank_cotangent`). The proof is about
   one ring with chosen generators and is independent of the rest.

**The determinants** (this file). Let `r` be the dimension of the normal spaces, and `m = r + n + 1`
the number of coordinates. That the ratios of the `r`-rowed minors of the Jacobian matrix do not
depend on the choice of columns is linear algebra. That they glue to the coordinates of a line
bundle, and which one, is the statement of `exists_plucker`: there is a system of a line bundle `P`
whose coordinates at each point are the minors of any `r` independent normal vectors, up to a
factor, and `P` has at least the degree `(r·w - m)·deg A - deg ω` on every curve.

For the degree one compares two charts. A `Volume` turns `n` functions into a section of `ω`, whose
value in the function field is the determinant of their derivatives (`exists_volume`, by the results
of chapter D). The gradients of `r` equations at the coordinate vector `x` of a chart are `r` rows
of length `m`; they are orthogonal to `x` and to its derivatives. Complete them by `n + 1` unit
vectors, one for the coordinate of the chart and `n` others, to a square matrix; near each point the
`n` others can be chosen such that the section of `ω` that belongs to these `n` coordinates has no
zero (`exists_frameCover`). If `x = g·x'` with the coordinate vector `x'` of another chart, then the
determinant for `x`, divided by the value of the volume form on the `n` other coordinates, is
`g^(r·w - m)` times the same quotient for `x'` (`frameDet_change`). So the minors behave like
sections of `A^(r·w) ⊗ (A^m ⊗ ω)⁻¹`, and the local pieces are put together by
`exists_quotient_sections`. The sections obtained, one for each choice of `r` equations, have no
common zero, because the gradients of all equations span a space of dimension `r` at every closed
point (`exists_notMem_zeroSet`).

`normalData_of_charts` collects all this for one system with `EmbeddingCharts`.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (app_res)
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open LineBundleSections ProjectiveCoordinates NormalVectors RationalForms

/-! ### Determinants of gradients completed by coordinate vectors -/

section

open Matrix

variable {r n M : ℕ} (σ : Fin r ⊕ Fin (n + 1) ≃ Fin M)

section Ring

variable {R : Type*} [CommRing R]

/-- The determinant of the square matrix with rows `G` and `H` and columns ordered by `σ`. -/
private def frameDet (G : Fin r → Fin M → R) (H : Fin (n + 1) → Fin M → R) : R :=
  (Matrix.of fun a b ↦ Sum.elim G H a (σ b)).det

/-- The coordinate vectors with indices `κ`. -/
private def coordRows (R : Type*) [CommRing R] (κ : Fin (n + 1) → Fin M) (a : Fin (n + 1)) :
    Fin M → R :=
  Pi.single (κ a) 1

private theorem coordRows_dotProduct (κ : Fin (n + 1) → Fin M) (a : Fin (n + 1)) (u : Fin M → R) :
    coordRows R κ a ⬝ᵥ u = u (κ a) := by
  rw [coordRows, single_one_dotProduct]

/-- A ring homomorphism sends the determinant with rows `G` and coordinate vectors to the
determinant with rows the images of `G` and the same coordinate vectors. -/
private theorem map_frameDet {R' : Type*} [CommRing R'] (f : R →+* R') (G : Fin r → Fin M → R)
    (κ : Fin (n + 1) → Fin M) : f (frameDet σ G (coordRows R κ)) =
      frameDet σ (fun a l ↦ f (G a l)) (coordRows R' κ) := by
  rw [frameDet, frameDet, f.map_det]
  congr 1
  ext a b
  rcases a with a | a
  · rfl
  · change f ((Pi.single (κ a) 1 : Fin M → R) (σ b)) = (Pi.single (κ a) 1 : Fin M → R') (σ b)
    by_cases h : σ b = κ a
    · rw [h, Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- When the rows of `G` are orthogonal to the rows of `u`, the product of the determinants with
rows `G`, `H` and with rows `Λ`, `u` is the product of the determinants of the pairings of `G` with
`Λ` and of `H` with `u`. -/
private theorem frameDet_mul (G Λ : Fin r → Fin M → R) (H u : Fin (n + 1) → Fin M → R)
    (h : ∀ a b, G a ⬝ᵥ u b = 0) :
    frameDet σ G H * frameDet σ Λ u =
      (Matrix.of fun a b ↦ G a ⬝ᵥ Λ b).det * (Matrix.of fun a b ↦ H a ⬝ᵥ u b).det := by
  rw [frameDet, frameDet, ← det_transpose (Matrix.of fun a b ↦ Sum.elim Λ u a (σ b)), ← det_mul,
    ← det_fromBlocks_zero₁₂ _ (Matrix.of fun a b ↦ H a ⬝ᵥ Λ b)]
  congr 1
  have key (p q : Fin M → R) : ∑ c, p (σ c) * q (σ c) = p ⬝ᵥ q :=
    Equiv.sum_comp σ fun l ↦ p l * q l
  ext a b
  refine (Matrix.mul_apply).trans ?_
  rcases a with a | a <;> rcases b with b | b
  · exact key _ _
  · exact (key _ _).trans (h a b)
  · exact key _ _
  · exact key _ _

end Ring

section Change

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (δ : Fin n → Derivation k L L)
  {x x' : Fin M → L} {g : L}

/-- The tuple `x` followed by its images under the derivations `δ j`. -/
private def tangent (x : Fin M → L) : Fin (n + 1) → Fin M → L := Fin.cons x fun j l ↦ δ j (x l)

/-- Let `x = g • x'` with `x' c = 1`. The determinant of the coordinates of `x` and of its
derivatives with index `c` and indices `K` is a power of `g` times the Jacobian determinant of the
coordinates of `x'` with indices `K`. -/
private theorem det_tangent (hx : ∀ l, x l = g * x' l) {c : Fin M} (hc : x' c = 1)
    (K : Fin n → Fin M) :
    (Matrix.of fun a b ↦ tangent δ x b ((Fin.cons c K : Fin (n + 1) → Fin M) a)).det =
      g ^ (n + 1) * jacobianDet δ fun j ↦ x' (K j) := by
  have hd (j : Fin n) (l : Fin M) : δ j (x l) = g * δ j (x' l) + x' l * δ j g := by
    rw [hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of
    (Fin.cons (Fin.cons g fun j ↦ δ j g) fun a ↦ Fin.cons 0 fun j ↦ g * δ j (x' (K a)))
  have hB : (Matrix.of fun a b ↦ tangent δ x b ((Fin.cons c K : Fin (n + 1) → Fin M) a)).det =
      B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a ↦ x' (K a)) 0 rfl fun a b ↦ ?_
    refine Fin.cases ?_ (fun a ↦ ?_) a <;> refine Fin.cases ?_ (fun b ↦ ?_) b
    · simp [B, tangent, hx, hc]
    · simp [B, tangent, hd, hc]
    · simp [B, tangent, hx, mul_comm]
    · simp [B, tangent, hd]
  rw [hB, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ ↦ by simp [B]]
  have hs : B.submatrix (Fin.succAbove 0) Fin.succ =
      g • (Matrix.of fun i j ↦ δ i (x' (K j)))ᵀ := by
    ext a b
    simp [B]
  rw [hs, det_smul, det_transpose, Fintype.card_fin]
  simp only [B, jacobianDet, Fin.val_zero, pow_zero, one_mul, of_apply, Fin.cons_zero, add_zero]
  ring

end Change

section Field

variable {k : Type*} [Field k]

private theorem frameDet_ne_zero_iff {G : Fin r → Fin M → k} {H : Fin (n + 1) → Fin M → k} :
    frameDet σ G H ≠ 0 ↔ LinearIndependent k (Sum.elim G H) := by
  rw [frameDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_row_iff_isUnit]
  have h : (Matrix.of fun a b ↦ Sum.elim G H a (σ b)).row =
      (LinearEquiv.funCongrLeft k k σ).toLinearMap ∘ Sum.elim G H := rfl
  rw [h, LinearMap.linearIndependent_iff_of_injOn]
  exact (LinearEquiv.funCongrLeft k k σ).injective.injOn

/-- Independent vectors are completed to a basis by coordinate vectors. -/
private theorem exists_coords {ι : Type*} [Fintype ι] {P : ι → Fin M → k}
    (hP : LinearIndependent k P)
    {p : ℕ} (h : Fintype.card ι + p = M) : ∃ K : Fin p → Fin M,
      LinearIndependent k (Sum.elim P fun j ↦ (Pi.single (K j) 1 : Fin M → k)) := by
  let V := Submodule.span k (Set.range P)
  let s : Set ((Fin M → k) ⧸ V) := Set.range fun l ↦ V.mkQ (Pi.single l 1)
  have hs : Submodule.span k s = ⊤ := by
    have h1 : Submodule.span k (Set.range fun l ↦ (Pi.single l 1 : Fin M → k)) = ⊤ := by
      have := (Pi.basisFun k (Fin M)).span_eq
      rwa [show ⇑(Pi.basisFun k (Fin M)) = fun l ↦ (Pi.single l 1 : Fin M → k) from
        funext fun l ↦ Pi.basisFun_apply k (Fin M) l] at this
    have h2 := congrArg (Submodule.map V.mkQ) h1
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_mkQ] at h2
    exact h2
  obtain ⟨f, hf, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq k s
  have hp : Module.finrank k (Submodule.span k s) = p := by
    have h1 := Submodule.finrank_quotient_add_finrank V
    rw [finrank_span_eq_card hP, Module.finrank_fin_fun] at h1
    rw [hs, finrank_top]
    omega
  choose K hK using hf
  refine ⟨K ∘ finCongr hp.symm, ?_⟩
  have hP' : LinearIndependent k fun i ↦ (⟨P i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) :=
    LinearIndependent.of_comp V.subtype hP
  refine LinearIndependent.sumElim_of_quotient hP' _ ?_
  have h3 : (Submodule.Quotient.mk (p := V)) ∘ (fun j ↦ (Pi.single ((K ∘ finCongr hp.symm) j) 1 :
      Fin M → k)) = f ∘ finCongr hp.symm := funext fun j ↦ hK _
  rw [h3]
  exact hfi.comp _ (finCongr hp.symm).injective

/-- Independent vectors are completed to a frame. -/
private theorem exists_complement {u : Fin (n + 1) → Fin M → k} (hu : LinearIndependent k u) :
    ∃ Λ : Fin r → Fin M → k, frameDet σ Λ u ≠ 0 := by
  have h := Fintype.card_congr σ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  obtain ⟨K, hK⟩ := exists_coords hu (p := r) (by rw [Fintype.card_fin]; omega)
  refine ⟨fun a ↦ Pi.single (K a) 1, (frameDet_ne_zero_iff σ).mpr ?_⟩
  exact (linearIndependent_equiv' (Equiv.sumComm _ _) Sum.elim_swap).mp hK

variable {E : Type*} (G : E → Fin M → k)

/-- For vectors spanning a space of dimension `r` and orthogonal to a vector whose coordinate `c` is
one, some determinant of `r` of them completed by coordinate vectors, the first with index `c`, does
not vanish. -/
private theorem exists_frameDet_ne_zero (hr : Module.finrank k (Submodule.span k (Set.range G)) = r)
    {x : Fin M → k} {c : Fin M} (hx : x c = 1) (h0 : ∀ e, G e ⬝ᵥ x = 0) :
    ∃ (I : Fin r → E) (K : Fin n → Fin M),
      frameDet σ (fun a ↦ G (I a)) (coordRows k (Fin.cons c K)) ≠ 0 := by
  have hM := Fintype.card_congr σ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hM
  subst hr
  obtain ⟨f, hf, -, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range G)
  choose I hI using hf
  have hc : (Pi.single c 1 : Fin M → k) ∉ Submodule.span k (Set.range f) := by
    intro h
    have h1 : Submodule.span k (Set.range f) ≤ LinearMap.ker ((dotProductBilin k k).flip x) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      rw [← hI]
      exact h0 _
    have h2 : (Pi.single c 1 : Fin M → k) ⬝ᵥ x = 0 := h1 h
    rw [single_one_dotProduct, hx] at h2
    exact one_ne_zero h2
  obtain ⟨K, hK⟩ := exists_coords (hfi.option hc) (p := n) (by
    rw [Fintype.card_option, Fintype.card_fin]; omega)
  refine ⟨I, K, (frameDet_ne_zero_iff σ).mpr ?_⟩
  let e : Fin (Module.finrank k (Submodule.span k (Set.range G))) ⊕ Fin (n + 1) →
      Option (Fin (Module.finrank k (Submodule.span k (Set.range G)))) ⊕ Fin n :=
    Sum.elim (fun a ↦ Sum.inl (some a)) (Fin.cons (Sum.inl none) fun j ↦ Sum.inr j)
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h
    · simpa [e] using h
    · refine Fin.cases (fun h ↦ ?_) (fun b h ↦ ?_) b h <;> simp [e] at h
    · refine Fin.cases (fun h ↦ ?_) (fun a h ↦ ?_) a h <;> simp [e] at h
    · revert h
      refine Fin.cases ?_ (fun a ↦ ?_) a <;> refine Fin.cases ?_ (fun b ↦ ?_) b <;> simp [e]
  convert hK.comp e he using 1
  funext a
  rcases a with a | a
  · exact hI a
  · refine Fin.cases ?_ (fun a ↦ ?_) a <;> simp [e, coordRows]

/-- For a matrix of rank `r`, the maximal minors of `r` vectors in its column space are
proportional to the determinants of its rows completed by given coordinate vectors, as soon as one
of these determinants does not vanish, with a nonzero factor for independent vectors. -/
private theorem exists_minor_eq [Finite E]
    (hr : Module.finrank k (Submodule.span k (Set.range G)) = r)
    (κ : Fin (n + 1) → Fin M) {I₀ : Fin r → E}
    (h : frameDet σ (fun a ↦ G (I₀ a)) (coordRows k κ) ≠ 0) (v : Fin r → E → k)
    (hv : ∀ j, v j ∈ Submodule.span k (Set.range fun l e ↦ G e l)) :
    ∃ c : k, (LinearIndependent k v → c ≠ 0) ∧
      ∀ I, minor v I = c * frameDet σ (fun a ↦ G (I a)) (coordRows k κ) := by
  have := Fintype.ofFinite E
  have hM := Fintype.card_congr σ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hM
  let A : Matrix E (Fin M) k := Matrix.of G
  have h1 : Module.finrank k (LinearMap.ker A.mulVecLin) = n + 1 := by
    have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h3 : Module.finrank k (LinearMap.range A.mulVecLin) = r := by
      rw [← hr, Matrix.finrank_range_mulVecLin]
      exact A.rank_eq_finrank_span_row
    rw [h3, Module.finrank_fin_fun] at h2
    omega
  let b := Module.finBasisOfFinrankEq k (LinearMap.ker A.mulVecLin) h1
  let u : Fin (n + 1) → Fin M → k := fun a ↦ (b a : Fin M → k)
  have hu : LinearIndependent k u := b.linearIndependent.map' (Submodule.subtype _)
    (Submodule.ker_subtype _)
  have horth (e : E) (a : Fin (n + 1)) : G e ⬝ᵥ u a = 0 :=
    congrFun (LinearMap.mem_ker.mp (b a).2) e
  obtain ⟨Λ₀, hΛ₀⟩ := exists_complement σ hu
  let t := (Matrix.of fun a b ↦ coordRows k κ a ⬝ᵥ u b).det
  have ht : t ≠ 0 := by
    have h2 := mul_ne_zero h hΛ₀
    rw [frameDet_mul σ _ _ _ _ fun a b ↦ horth (I₀ a) b] at h2
    exact right_ne_zero_of_mul h2
  choose Λ hΛ using fun j ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (hv j)
  have hm (I : Fin r → E) : minor v I * t =
      frameDet σ (fun a ↦ G (I a)) (coordRows k κ) * frameDet σ Λ u := by
    rw [frameDet_mul σ _ _ _ _ fun a b ↦ horth (I a) b]
    congr 1
    rw [minor]
    congr 1
    ext i j
    rw [of_apply, of_apply, ← hΛ j, Finset.sum_apply, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hm' (I : Fin r → E) : minor v I =
      frameDet σ Λ u / t * frameDet σ (fun a ↦ G (I a)) (coordRows k κ) := by
    rw [div_mul_eq_mul_div, eq_div_iff ht, hm, mul_comm]
  refine ⟨_, fun hvi h0 ↦ ?_, hm'⟩
  obtain ⟨I, hI⟩ := Matrix.exists_det_ne_zero hvi
  exact hI ((det_transpose _).symm.trans ((hm' I).trans (by rw [h0, zero_mul])))

end Field

section Change

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (δ : Fin n → Derivation k L L)
  {x x' : Fin M → L} {g : L}

/-- Let `x = g • x'` with `x c = 1` and `x' c' = 1`, and let `G = g ^ (w - 1) • G'` with `w > 0`,
where the rows of `G'` are orthogonal to `x` and to its derivatives. If some Jacobian determinant of
the coordinates of `x` does not vanish, the determinants of `G` and `G'` completed by coordinate
vectors are proportional, up to powers of `g`, to the Jacobian determinants of the corresponding
coordinates of `x` and `x'`. -/
private theorem frameDet_change (hx : ∀ l, x l = g * x' l) {c c' : Fin M} (hc : x c = 1)
    (hc' : x' c' = 1) (K K' : Fin n → Fin M) {K₁ : Fin n → Fin M}
    (hK₁ : jacobianDet δ (fun j ↦ x (K₁ j)) ≠ 0) {w : ℕ} (hw : 0 < w) {G G' : Fin r → Fin M → L}
    (hG : ∀ a l, G a l = g ^ (w - 1) * G' a l) (h : ∀ a b, G' a ⬝ᵥ tangent δ x b = 0) :
    g ^ (r * w) * frameDet σ G' (coordRows L (Fin.cons c' K')) * jacobianDet δ (fun j ↦ x (K j)) =
      g ^ M * frameDet σ G (coordRows L (Fin.cons c K)) * jacobianDet δ (fun j ↦ x' (K' j)) := by
  have hM := Fintype.card_congr σ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hM
  have hdet (K : Fin n → Fin M) : (Matrix.of fun a b ↦
      coordRows L (Fin.cons c K) a ⬝ᵥ tangent δ x b).det = jacobianDet δ fun j ↦ x (K j) := by
    simp only [coordRows_dotProduct]
    rw [det_tangent δ (g := 1) (fun l ↦ (one_mul _).symm) hc, one_pow, one_mul]
  have hdet' : (Matrix.of fun a b ↦ coordRows L (Fin.cons c' K') a ⬝ᵥ tangent δ x b).det =
      g ^ (n + 1) * jacobianDet δ fun j ↦ x' (K' j) := by
    simp only [coordRows_dotProduct]
    exact det_tangent δ hx hc' K'
  have hu : LinearIndependent L (tangent δ x) := by
    have h1 : (Matrix.of fun b a ↦ tangent δ x b ((Fin.cons c K₁ : Fin (n + 1) → Fin M) a)).det ≠
        0 := by
      rw [← det_transpose]
      have := hdet K₁
      simp only [coordRows_dotProduct] at this
      exact this.trans_ne hK₁
    exact LinearIndependent.of_comp
      (LinearMap.funLeft L L (Fin.cons c K₁ : Fin (n + 1) → Fin M))
      (linearIndependent_rows_of_det_ne_zero h1)
  obtain ⟨Λ, hΛ⟩ := exists_complement σ hu
  have hGo (a : Fin r) (b : Fin (n + 1)) : G a ⬝ᵥ tangent δ x b = 0 := by
    have : G a = g ^ (w - 1) • G' a := funext fun l ↦ hG a l
    rw [this, smul_dotProduct, h, smul_zero]
  have h1 := frameDet_mul σ G Λ (coordRows L (Fin.cons c K)) (tangent δ x) hGo
  have h2 := frameDet_mul σ G' Λ (coordRows L (Fin.cons c' K')) (tangent δ x) h
  rw [hdet] at h1
  rw [hdet'] at h2
  have h3 : (Matrix.of fun a b ↦ G a ⬝ᵥ Λ b).det =
      (g ^ (w - 1)) ^ r * (Matrix.of fun a b ↦ G' a ⬝ᵥ Λ b).det := by
    have : (Matrix.of fun a b ↦ G a ⬝ᵥ Λ b) =
        g ^ (w - 1) • Matrix.of fun a b ↦ G' a ⬝ᵥ Λ b := by
      ext a b
      rw [Matrix.smul_apply, of_apply, of_apply, show G a = g ^ (w - 1) • G' a from
        funext fun l ↦ hG a l, smul_dotProduct]
    rw [this, det_smul, Fintype.card_fin]
  rw [h3] at h1
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hpow : g ^ M * (g ^ w) ^ r = g ^ (r * (w + 1)) * g ^ (n + 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← hM]
    congr 1
    ring
  apply mul_right_cancel₀ hΛ
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 ⊢
  calc _ = g ^ (r * (w + 1)) * (frameDet σ G' (coordRows L (Fin.cons c' K')) *
        frameDet σ Λ (tangent δ x)) * jacobianDet δ (fun j ↦ x (K j)) := by ring
    _ = (g ^ (r * (w + 1)) * g ^ (n + 1)) * (Matrix.of fun a b ↦ G' a ⬝ᵥ Λ b).det *
        jacobianDet δ (fun j ↦ x' (K' j)) * jacobianDet δ (fun j ↦ x (K j)) := by rw [h2]; ring
    _ = g ^ M * (frameDet σ G (coordRows L (Fin.cons c K)) *
        frameDet σ Λ (tangent δ x)) * jacobianDet δ (fun j ↦ x' (K' j)) := by rw [← hpow, h1]; ring
    _ = _ := by ring

end Change

end

/-! ### Sections of a quotient of two line bundles given in local frames -/

section

open CategoryTheory.MonoidalCategory SchemeModulesTensor
open ModulesCohomology (app_bijective_of_isIso tensor_frame_bijective)

variable {Y : Scheme.{u}}

/-- Let `p i` and `q i` be frames of line bundles `P` and `Q` on an open cover `V`. There are a line
bundle `L` with `L ⊗ Q ≅ P` and frames `φ i` of `L` on `V i` such that functions `a i` on `V i`
with `v * a i = u * a j` on the overlaps, where `p j = u • p i` and `q j = v • q i`, are the
coefficients in the frames `φ i` of a global section of `L`. -/
private theorem exists_quotient_sections (P Q : LineBundle Y) {ι : Type*} (V : ι → Y.Opens)
    (hV : ∀ y, ∃ i, y ∈ V i) (p : ∀ i, Γ(P.val, V i)) (hp : ∀ i, IsFrameOn (p i) (V i))
    (q : ∀ i, Γ(Q.val, V i)) (hq : ∀ i, IsFrameOn (q i) (V i)) :
    ∃ (L : LineBundle Y) (φ : ∀ i, Γ(L.val, V i)), Nonempty (moduleTensor Y L.val Q.val ≅ P.val) ∧
      (∀ i, IsFrameOn (φ i) (V i)) ∧ ∀ a : ∀ i, Γ(Y, V i),
        (∀ i j (u v : Γ(Y, V i ⊓ V j)),
          resM (inf_le_right : V i ⊓ V j ≤ V j) (p j) = u • resM inf_le_left (p i) →
          resM (inf_le_right : V i ⊓ V j ≤ V j) (q j) = v • resM inf_le_left (q i) →
            v * resR inf_le_left (a i) = u * resR inf_le_right (a j)) →
        ∃ t : Γ(L.val, ⊤), ∀ i, resM (le_top : V i ≤ ⊤) t = a i • φ i := by
  obtain ⟨J, hJ, ⟨ι⟩⟩ := Q.2.exists_inverse
  let L := J ⊗ P.val
  let e : Q.val ⊗ L ≅ P.val := (α_ Q.val J P.val).symm ≪≫
    whiskerRightIso ((moduleTensorIso Q.val J).symm ≪≫ ι) P.val ≪≫ λ_ P.val
  -- the sections of `L` near `V i` are those of `P`, by the product with `q i`
  let E (i) {W : Y.Opens} (h : W ≤ V i) (t : Γ(L, W)) : Γ(P.val, W) :=
    e.hom.app W (tensorSections (resM h (q i)) t)
  have hE (i) {W : Y.Opens} (h : W ≤ V i) : Function.Bijective (E i h) :=
    (app_bijective_of_isIso e.hom W).comp (tensor_frame_bijective (hq i) h)
  have hsmul (i) {W : Y.Opens} (h : W ≤ V i) (a : Γ(Y, W)) (t : Γ(L, W)) :
      E i h (a • t) = a • E i h t := by
    simp only [E, tensorSections_smul_right, Hom.app_smul]
  have hres (i) {W : Y.Opens} (h : W ≤ V i) (t : Γ(L, V i)) :
      resM h (E i le_rfl t) = E i h (resM h t) := by
    refine (app_res e.hom h _).symm.trans (congrArg (e.hom.app W) ?_)
    exact (resM_tensorSections h _ t).trans (by rw [resM_resM])
  choose φ hφ using fun i ↦ (hE i le_rfl).surjective (p i)
  have hφ' (i) {W : Y.Opens} (h : W ≤ V i) : E i h (resM h (φ i)) = resM h (p i) := by
    rw [← hres, hφ]
  have hf (i) : IsFrameOn (φ i) (V i) := fun W h _ ↦ by
    refine (Function.Bijective.of_comp_iff' (hE i h) _).mp ?_
    have h1 : E i h ∘ (fun g : Γ(Y, W) ↦ g • resM h (φ i)) = fun g ↦ g • resM h (p i) :=
      funext fun g ↦ by rw [Function.comp_apply, hsmul, hφ']
    exact h1 ▸ hp i h h
  refine ⟨⟨L, hJ.tensor P.2⟩, φ, ⟨moduleTensorIso L Q.val ≪≫ β_ L Q.val ≪≫ e⟩, hf, fun a ha ↦ ?_⟩
  have hcomp : TopCat.Presheaf.IsCompatible (abSheaf L).obj V fun i ↦ a i • φ i := by
    intro i j
    let h : V i ⊓ V j ≤ V i := inf_le_left
    let h' : V i ⊓ V j ≤ V j := inf_le_right
    obtain ⟨u, hu⟩ := ((hp i) h h).surjective (resM h' (p j))
    obtain ⟨v, hv⟩ := ((hq i) h h).surjective (resM h' (q j))
    have hu' : resM h' (p j) = u • resM h (p i) := hu.symm
    have hv' : resM h' (q j) = v • resM h (q i) := hv.symm
    have hij (t) : E j h' t = v • E i h t := by
      change e.hom.app _ (tensorSections (resM h' (q j)) t) = _
      rw [hv', tensorSections_smul_left, Hom.app_smul]
    change resM h (a i • φ i) = resM h' (a j • φ j)
    refine (hE j h').injective ?_
    rw [resM_smul, resM_smul, hsmul j, hsmul j, hφ' j, hij, hφ' i, hu', smul_smul, smul_smul,
      mul_comm, ha i j u v hu' hv', mul_comm]
  have hcov : (⊤ : Y.Opens) ≤ iSup V := fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (hV y)
  obtain ⟨t, ht, -⟩ := (abSheaf L).existsUnique_gluing' V ⊤ (fun _ ↦ homOfLE le_top) hcov _ hcomp
  exact ⟨t, ht⟩

end

/-! ### Wedges of differentials in a line bundle of top forms -/

section

section Generators

open KaehlerDifferential

/-- The differentials of generators of an algebra generate the differentials of a localization. -/
private theorem span_differential_localization {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (S : Submonoid A)
    [IsLocalization S B] {M : ℕ} {r : Fin M → A}
    (hr : Function.Surjective (MvPolynomial.aeval (R := k) r)) :
    Submodule.span B (Set.range fun i ↦ D k B (algebraMap A B (r i))) = ⊤ := by
  rw [eq_top_iff, ← span_range_map_derivation_of_isLocalization k A B S, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨u, hu⟩ := diffMap_surjective hr (D k A a)
  rw [Function.comp_apply, ← hu, diffMap_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [_root_.map_smul, map_D, ← algebraMap_smul B]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Generators

section Wedge

open GenericEval

variable {Y : Scheme.{u}} {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) {n : ℕ}
  {U V : Y.Opens}

private theorem resM_unitMap (P : Y.PresheafOfModules) (h : V ≤ U) (m : P.obj (op U)) :
    resM h ((toAssociated P).app (op U) m) = (toAssociated P).app (op V) (P.map (homOfLE h).op m) :=
  (PresheafOfModules.naturality_apply (toAssociated P) (homOfLE h).op m).symm

private theorem resM_formD (h : V ≤ U) (a : Γ(Y, U)) : resM h (formD f a) = formD f (resR h a) :=
  (resM_unitMap f.kaehlerPresheaf h (presheafD f a)).trans
    (congrArg ((toAssociated f.kaehlerPresheaf).app (op V)) (presheafD_res f h a))

/-- The wedge of the differentials of `n` functions, as a top form. -/
private def wedgeForm (a : Fin n → Γ(Y, U)) : Γ(f.topDifferentials n, U) :=
  (toAssociated (wedgePre n f.kaehler.val)).app (op U)
    (exteriorPower.ιMulti Γ(Y, U) n fun j ↦ formD f (a j))

private theorem resM_wedgeForm (h : V ≤ U) (a : Fin n → Γ(Y, U)) :
    resM h (wedgeForm f a) = wedgeForm f fun j ↦ resR h (a j) := by
  refine (resM_unitMap (wedgePre n f.kaehler.val) h _).trans ?_
  refine congrArg ((toAssociated (wedgePre n f.kaehler.val)).app (op V)) ?_
  refine (PresheafOfModules.extPow_map_ιMulti n f.kaehler.val (homOfLE h).op
    fun j ↦ formD f (a j)).trans ?_
  exact congrArg (exteriorPower.ιMulti Γ(Y, V) n) (funext fun j ↦ resM_formD f h (a j))

/-- Let `f` be smooth of relative dimension `n`. On an affine open subset, functions whose
differentials generate the differential forms on small neighbourhoods have a wedge of `n`
differentials that is a frame near a given point. -/
private theorem exists_wedge_frame [SmoothOfRelativeDimension n f] (hU : IsAffineOpen U) {x : Y}
    (hx : x ∈ U) : ∃ g : Γ(Y, U), x ∈ Y.basicOpen g ∧ ∀ T : Set Γ(Y, Y.basicOpen g),
      Submodule.span Γ(Y, Y.basicOpen g) (formD f '' T) = ⊤ →
        ∃ (a : Fin n → Γ(Y, Y.basicOpen g)) (W : Y.Opens) (hW : W ≤ Y.basicOpen g),
          (∀ j, a j ∈ T) ∧ x ∈ W ∧ IsFrameOn (resM hW (wedgeForm f a)) W := by
  obtain ⟨V₀, hxV₀, s₀, hs₀⟩ :=
    TestSection.exists_frame (Scheme.Hom.isLineBundle_topDifferentials f n) x
  obtain ⟨V₁, hV₁, hxV₁, w, hw⟩ := exists_lift_associated (wedgePre n f.kaehler.val) s₀ x hxV₀
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV₁⟩ hx
  refine ⟨g, hxg, fun T hT ↦ ?_⟩
  let D := Y.basicOpen g
  have hDV : D ≤ V₀ := hg.trans hV₁
  have hs : IsFrameOn (resM hDV s₀) D := (hs₀.mono hDV).map (homOfLE hDV)
  let η : (⋀[Γ(Y, D)]^n Γ(f.kaehler, D)) →ₗ[Γ(Y, D)] Γ(f.topDifferentials n, D) :=
    ((toAssociated (wedgePre n f.kaehler.val)).app (op D)).hom
  let w' : ⋀[Γ(Y, D)]^n Γ(f.kaehler, D) := (wedgePre n f.kaehler.val).map (homOfLE hg).op w
  have hw' : η w' = resM hDV s₀ := by
    refine (resM_unitMap (wedgePre n f.kaehler.val) hg w).symm.trans ?_
    exact (congrArg (resM hg) hw).trans (resM_resM _ _ _)
  let ev : Γ(Y, D) →+* Y.residueField x := (Y.evaluation D x hxg).hom
  let c : Γ(f.topDifferentials n, D) →ₗ[Γ(Y, D)] Γ(Y, D) := (coord hs le_rfl).toLinearMap
  have hc (m : Γ(f.topDifferentials n, D)) : m = c m • resM hDV s₀ := by
    have h := (coord hs le_rfl).symm_apply_apply m
    refine h.symm.trans ?_
    change c m • resM (le_refl D) (resM hDV s₀) = _
    rw [resM_refl]
  obtain ⟨a, haT, ha⟩ : ∃ a : Fin n → Γ(Y, D), (∀ j, a j ∈ T) ∧ ev (c (wedgeForm f a)) ≠ 0 := by
    by_contra! h
    let I : Submodule Γ(Y, D) (⋀[Γ(Y, D)]^n Γ(f.kaehler, D)) :=
      Submodule.comap (c ∘ₗ η) (RingHom.ker ev)
    have hI : I = ⊤ := by
      rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span Γ(Y, D) n _ hT, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      choose a ha hav using fun j ↦ hv (Set.mem_range_self j)
      obtain rfl : (fun j ↦ formD f (a j)) = v := funext hav
      exact h a ha
    have h1 : w' ∈ I := hI ▸ Submodule.mem_top
    have h2 : c (resM hDV s₀) = 1 := by
      apply smul_frame_injective hs le_rfl
      rw [resM_refl, ← hc, one_smul]
    have h3 : ev (c (η w')) = 0 := h1
    rw [hw', h2, map_one] at h3
    exact one_ne_zero h3
  let b := c (wedgeForm f a)
  refine ⟨a, Y.basicOpen b, Y.basicOpen_le b, haT,
    (Y.evaluation_ne_zero_iff_mem_basicOpen x hxg b).mp ha, ?_⟩
  rw [hc (wedgeForm f a)]
  exact (isFrameOn_smul hs b).map (homOfLE (Y.basicOpen_le b))

variable [IsIntegral Y]

/-- If the wedge of the differentials of `n` functions is a frame on a nonempty affine open subset,
then the function field has `n` derivations for which these functions have Jacobian determinant one.
-/
private theorem exists_jacobianDet_eq_one (hU : IsAffineOpen U) [Nonempty U] {a : Fin n → Γ(Y, U)}
    (ha : IsFrameOn (wedgeForm f a) U) : ∃ δ : Fin n → RationalDerivation f,
      let := fieldAlgebra f; jacobianDet δ (fun j ↦ Y.germToFunctionField U (a j)) = 1 := by
  let := f.sectionsAlgebra U
  let := fieldAlgebra f
  have : IsScalarTower k Γ(Y, U) Y.functionField := isScalarTower_functionField f U
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  let v : Fin n → Ω[Γ(Y, U)⁄k] := fun j ↦ KaehlerDifferential.D k Γ(Y, U) (a j)
  have hv : LinearIndependent Γ(Y, U) v := by
    by_contra h
    let c : Γ(f.topDifferentials n, U) →ₗ[Γ(Y, U)] Γ(Y, U) := (coord ha le_rfl).toLinearMap
    let φ : Ω[Γ(Y, U)⁄k] [⋀^Fin n]→ₗ[Γ(Y, U)] Γ(Y, U) :=
      (c ∘ₗ f.topToSectionsₗ n U).compAlternatingMap (exteriorPower.ιMulti Γ(Y, U) n)
    have h1 : φ v = 0 := φ.map_linearDependent v h
    have h2 : φ v = c (wedgeForm f a) := by
      change c (f.topToSectionsₗ n U (exteriorPower.ιMulti Γ(Y, U) n v)) = _
      exact congrArg (fun m ↦ c ((toAssociated (wedgePre n f.kaehler.val)).app (op U) m))
        (exteriorPower.map_apply_ιMulti (f.kaehlerToSectionsₗ U) v)
    have h3 : c (wedgeForm f a) = 1 := by
      have h : coord ha le_rfl ((1 : Γ(Y, U)) • resM le_rfl (wedgeForm f a)) = 1 :=
        (coord ha le_rfl).apply_symm_apply 1
      rw [one_smul] at h
      refine Eq.trans ?_ h
      exact congrArg c (resM_refl _).symm
    rw [h2, h3] at h1
    exact one_ne_zero h1
  have hv' := hv.of_isLocalizedModule Y.functionField (nonZeroDivisors Γ(Y, U))
    (KaehlerDifferential.map k k Γ(Y, U) Y.functionField)
  choose φ hφ using fun i ↦
    (Module.linearIndependent_iff_surjective_pi_eval _).mp hv' (Pi.single i 1)
  refine ⟨fun i ↦ (φ i).compDer (KaehlerDifferential.D k Y.functionField), ?_⟩
  have h : Matrix.of (fun i j ↦ (φ i).compDer (KaehlerDifferential.D k Y.functionField)
      (Y.germToFunctionField U (a j))) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_eq_pi_single, ← hφ i]
    exact congrArg (φ i) (KaehlerDifferential.map_D k k Γ(Y, U) Y.functionField (a j)).symm
  exact (congrArg Matrix.det h).trans Matrix.det_one

end Wedge

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} [IsIntegral X.left]

/-- Wedges of the differentials of `n` functions as sections of a line bundle `ω`, with injective
linear coefficient maps into the function field, compatible with restriction, sending a wedge to its
Jacobian determinant with respect to `n` derivations. Near each point of an affine open set, some
wedge of the differentials of given algebra generators of its functions is a frame. -/
private structure Volume (ω : LineBundle X.left) (n : ℕ) where
  /-- The wedge of the differentials of `n` functions. -/
  form : ∀ U : X.left.Opens, (Fin n → Γ(X.left, U)) → Γ(ω.val, U)
  /-- The derivations of the function field. -/
  δ : Fin n → RationalDerivation X.hom
  /-- The coefficient of a section in the function field. -/
  coeff : ∀ (U : X.left.Opens) [Nonempty U], Γ(ω.val, U) →ₗ[Γ(X.left, U)] X.left.functionField
  /-- A section and its restriction to a nonempty open set have the same coefficient. -/
  coeff_res : ∀ {U V : X.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (s : Γ(ω.val, U)),
    coeff V (resM h s) = coeff U s
  /-- A section over a nonempty open set is determined by its coefficient. -/
  coeff_injective : ∀ (U : X.left.Opens) [Nonempty U], Function.Injective (coeff U)
  /-- The coefficient of a wedge of differentials of functions is the determinant of the values of
  the derivations on these functions. -/
  coeff_form : ∀ (U : X.left.Opens) [Nonempty U] (a : Fin n → Γ(X.left, U)),
    coeff U (form U a) =
      (letI := fieldAlgebra X.hom; jacobianDet δ fun j ↦ X.left.germToFunctionField U (a j))
  /-- Near every point of an affine open set `U`, some wedge of the differentials of `n` of the
  functions `r` is a frame, when these functions generate the `k`-algebra of functions on `U`. -/
  exists_frame : ∀ (U : X.left.Opens), IsAffineOpen U → ∀ {M : ℕ} (r : Fin M → Γ(X.left, U)),
    (letI := X.hom.sectionsAlgebra U; Function.Surjective (MvPolynomial.aeval (R := k) r)) →
    ∀ x ∈ U, ∃ (K : Fin n → Fin M) (W : X.left.Opens) (hW : W ≤ U), x ∈ W ∧
      IsFrameOn (resM hW (form U fun j ↦ r (K j))) W

/-- A line bundle isomorphic to the sheaf of top differential forms of an integral scheme smooth
of relative dimension `n` over a field has a volume. -/
private theorem exists_volume (n : ℕ) [SmoothOfRelativeDimension n X.hom] {ω : LineBundle X.left}
    (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n) : Nonempty (Volume ω n) := by
  let f := X.hom
  let x₀ : X.left := genericPoint X.left
  -- a wedge of differentials that is a frame on a nonempty affine open subset
  obtain ⟨U₀, hU₀, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := x₀) (U := ⊤) trivial
  obtain ⟨g, hxg, hg⟩ := exists_wedge_frame f (n := n) hU₀ hx₀
  obtain ⟨a₀, W₀, hW₀, -, hxW₀, ha₀⟩ := hg Set.univ (by
    rw [Set.image_univ]; exact span_formD f (hU₀.basicOpen g))
  obtain ⟨W, hW, hxW, hWW₀⟩ := exists_isAffineOpen_mem_and_subset (x := x₀) (U := W₀) hxW₀
  have hW' : W ≤ X.left.basicOpen g := le_trans hWW₀ hW₀
  let a : Fin n → Γ(X.left, W) := fun j ↦ resR hW' (a₀ j)
  have ha : IsFrameOn (wedgeForm f a) W := by
    rw [← resM_wedgeForm f hW' a₀, ← resM_resM hWW₀ hW₀]
    exact (ha₀.mono hWW₀).map (homOfLE hWW₀)
  have : Nonempty W := ⟨⟨x₀, hxW⟩⟩
  obtain ⟨δ, hδ⟩ := exists_jacobianDet_eq_one f hW ha
  let E := (topEval f δ).extend
  let coeff (U : X.left.Opens) [Nonempty U] :
      Γ(ω.val, U) →ₗ[Γ(X.left, U)] X.left.functionField :=
    { toFun := fun s ↦ E.ev U (e.hom.app U s)
      map_add' := fun s t ↦ (congrArg (E.ev U) (map_add _ s t)).trans ((E.ev U).map_add _ _)
      map_smul' := fun r s ↦
        (congrArg (E.ev U) (Hom.app_smul e.hom r s)).trans ((E.ev U).map_smul _ _) }
  have hinv {U : X.left.Opens} (s : Γ(Scheme.Hom.topDifferentials X.hom n, U)) :
      e.hom.app U (e.inv.app U s) = s := congrArg (fun φ ↦ Hom.app φ U s) e.inv_hom_id
  have hres {U V : X.left.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) (s : Γ(ω.val, U)) :
      coeff V (resM h s) = coeff U s :=
    (congrArg (E.ev V) (app_res e.hom h s)).trans (E.res h (e.hom.app U s))
  have hform (U : X.left.Opens) [Nonempty U] (b : Fin n → Γ(X.left, U)) :
      coeff U (e.inv.app U (wedgeForm f b)) =
        (letI := fieldAlgebra X.hom; jacobianDet δ fun j ↦ X.left.germToFunctionField U (b j)) :=
    (congrArg (E.ev U) (hinv _)).trans (((topEval f δ).extend_unit U _).trans (topEval_apply f δ b))
  refine ⟨{
    form := fun U b ↦ e.inv.app U (wedgeForm f b)
    δ := δ
    coeff := coeff
    coeff_res := hres
    coeff_form := hform
    coeff_injective := fun U hU ↦ ?_
    exists_frame := fun U hU M r hr x hx ↦ ?_ }⟩
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have hUW : Nonempty (U ⊓ W : X.left.Opens) := nonempty_inf
      (Set.nonempty_coe_sort.mp hU) (Set.nonempty_coe_sort.mp ‹Nonempty W›)
    apply eq_zero_of_resM ω.2 (inf_le_left : U ⊓ W ≤ U) (Set.nonempty_coe_sort.mp hUW)
    let t := e.inv.app W (wedgeForm f a)
    have ht : IsFrameOn t W := isFrameOn_iso e.symm ha
    obtain ⟨b, hb⟩ := exists_coeff_res ht (inf_le_right : U ⊓ W ≤ W) (resM inf_le_left s)
    have h1 : X.left.germToFunctionField (U ⊓ W) b = 0 := by
      have h2 := (hres (inf_le_left : U ⊓ W ≤ U) s).trans hs
      rw [hb, _root_.map_smul, hres, hform, hδ, Algebra.smul_def, mul_one] at h2
      exact h2
    have h2 := Scheme.germToFunctionField_injective X.left (U ⊓ W)
    rw [hb, (map_eq_zero_iff _ h2).mp h1, zero_smul]
  · obtain ⟨g, hxg, hg⟩ := exists_wedge_frame f (n := n) hU hx
    let D := X.left.basicOpen g
    have hD : D ≤ U := X.left.basicOpen_le g
    let := X.hom.sectionsAlgebra U
    let := X.hom.sectionsAlgebra D
    have : IsScalarTower k Γ(X.left, U) Γ(X.left, D) := IsScalarTower.of_algebraMap_eq fun c ↦
      ConcreteCategory.congr_hom (f.constToPresheaf.naturality (homOfLE hD).op) c
    have : IsLocalization.Away g Γ(X.left, D) := hU.isLocalization_basicOpen g
    have hspan : Submodule.span Γ(X.left, D)
        (formD f '' Set.range fun i ↦ resR hD (r i)) = ⊤ := by
      let ψ : Ω[Γ(X.left, D)⁄k] →ₗ[Γ(X.left, D)] Γ(f.kaehler, D) := f.kaehlerToSectionsₗ D
      have h1 := congrArg (Submodule.map ψ)
        (span_differential_localization (B := Γ(X.left, D)) (.powers g) hr)
      rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp] at h1
      rw [← Set.range_comp]
      refine Eq.trans h1 (eq_top_iff.mpr ?_)
      rw [← span_formD f (hU.basicOpen g), Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact ⟨presheafD f b, rfl⟩
    obtain ⟨b, W', hW', hb, hxW', hframe⟩ := hg _ hspan
    choose K hK using hb
    obtain rfl : (fun j ↦ resR hD (r (K j))) = b := funext hK
    refine ⟨K, W', hW'.trans hD, hxW', ?_⟩
    have h1 := isFrameOn_iso e.symm hframe
    have h2 : e.symm.hom.app W' (resM hW' (wedgeForm f fun j ↦ resR hD (r (K j)))) =
        resM (hW'.trans hD) (e.inv.app U (wedgeForm f fun j ↦ r (K j))) := by
      rw [← resM_wedgeForm, resM_resM]
      exact app_res e.inv _ _
    rwa [h2] at h1

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations
end

noncomputable section

/-! ### The Plücker line of the normal fibres -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open LineBundleSections CurveDegrees ProjectiveCoordinates NormalVectors PolynomialTuples
open RationalForms

open CategoryTheory.MonoidalCategory Matrix

section Gradients

variable {k B C : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] {M : ℕ}

private theorem map_gradientAt (f : B →ₐ[k] C) (r : Fin M → B) (e : MvPolynomial (Fin M) k)
    (l : Fin M) :
    f (gradientAt r e l) = gradientAt (fun j ↦ f (r j)) e l :=
  MvPolynomial.comp_aeval_apply r f _

private theorem gradientAt_mul {e : MvPolynomial (Fin M) k} {w : ℕ} (he : e.IsHomogeneous w) (b : B)
    (r : Fin M → B) (l : Fin M) : gradientAt (fun j ↦ b * r j) e l =
    b ^ (w - 1) * gradientAt r e l :=
  eval₂_const_mul_of_isHomogeneous he.pderiv (algebraMap k B) b r

private theorem gradientAt_dotProduct_self {e : MvPolynomial (Fin M) k} {w : ℕ}
    (he : e.IsHomogeneous w)
    {r : Fin M → B} (h : MvPolynomial.aeval r e = 0) : gradientAt r e ⬝ᵥ r = 0 := by
  rw [dotProduct_comm]
  exact (sum_mul_gradientAt he).trans (by rw [h, smul_zero])

private theorem gradientAt_dotProduct_tangent {L : Type*} [Field L] [Algebra k L] {n : ℕ}
    (δ : Fin n → Derivation k L L) {g : L} {x x' : Fin M → L} (hx : ∀ l, x l = g * x' l)
    {e : MvPolynomial (Fin M) k} {w : ℕ} (he : e.IsHomogeneous w)
    (h : MvPolynomial.aeval x' e = 0) (b : Fin (n + 1)) : gradientAt x' e ⬝ᵥ tangent δ x b = 0 := by
  have h0 := gradientAt_dotProduct_self he h
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · have : tangent δ x 0 = g • x' := funext hx
    rw [this, dotProduct_smul, h0, smul_zero]
  · have : tangent δ x j.succ = g • (fun l ↦ δ j (x' l)) + δ j g • x' := by
      funext l
      change δ j (x l) = g * δ j (x' l) + δ j g * x' l
      rw [hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (x' l)]
    have h1 : gradientAt x' e ⬝ᵥ (fun l ↦ δ j (x' l)) = δ j (MvPolynomial.aeval x' e) :=
      ((δ j).map_mvPolynomial_aeval x' e).symm
    rw [this, dotProduct_add, dotProduct_smul, dotProduct_smul, h0, h1, h, map_zero, smul_zero,
      smul_zero, add_zero]

end Gradients

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {A : LineBundle X.left}
  {S : System (X := X) A} {r n : ℕ}

/-- The determinant, on a chart, of the gradients of `r` polynomials at the ratios of the sections,
completed by the coordinate vectors with indices `c` and `K`. -/
private def chartDet (hS : EmbeddingCharts S) (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size)
    (I : Fin r → MvPolynomial (Fin S.size) k) (c : Fin S.size) (K : Fin n → Fin S.size) :
    Γ(X.left, chart (S.s c)) :=
  letI := X.hom.sectionsAlgebra (chart (S.s c))
  frameDet σ (fun a ↦ gradientAt (hS.ρ c) (I a)) (coordRows _ (Fin.cons c K))

private theorem map_chartDet (hS : EmbeddingCharts S) (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size)
    (I : Fin r → MvPolynomial (Fin S.size) k) (c : Fin S.size) (K : Fin n → Fin S.size)
    {C : Type*} [CommRing C] [Algebra k C]
    (f : letI := X.hom.sectionsAlgebra (chart (S.s c)); Γ(X.left, chart (S.s c)) →ₐ[k] C) :
    f (chartDet hS σ I c K) =
      frameDet σ (fun a ↦ gradientAt (fun l ↦ f (hS.ρ c l)) (I a))
        (coordRows C (Fin.cons c K)) := by
  let := X.hom.sectionsAlgebra (chart (S.s c))
  refine (map_frameDet σ f.toRingHom _ _).trans ?_
  congr 1
  funext a l
  exact map_gradientAt f _ _ _

section Change

variable [IsIntegral X.left]

/-- The value of functions in the function field as a homomorphism of `k`-algebras. -/
private def germA (U : X.left.Opens) [Nonempty U] :
    letI := X.hom.sectionsAlgebra U; letI := fieldAlgebra X.hom
    Γ(X.left, U) →ₐ[k] X.left.functionField :=
  letI := X.hom.sectionsAlgebra U; letI := fieldAlgebra X.hom
  { (X.left.germToFunctionField U).hom with
    commutes' := fun a ↦
      have : IsScalarTower k Γ(X.left, U) X.left.functionField :=
        isScalarTower_functionField X.hom U
      (IsScalarTower.algebraMap_apply k Γ(X.left, U) X.left.functionField a).symm }

private theorem germA_apply (U : X.left.Opens) [Nonempty U] (a : Γ(X.left, U)) :
    germA U a = X.left.germToFunctionField U a := rfl

variable {ω : LineBundle X.left} (vol : Volume ω n)

/-- On a nonempty chart some `n` of the ratios have a nonzero Jacobian determinant in the function
field. -/
private theorem exists_jac_ne_zero (hS : EmbeddingCharts S) (c : Fin S.size)
    [Nonempty (chart (S.s c))] : ∃ K : Fin n → Fin S.size,
      letI := fieldAlgebra X.hom
      jacobianDet vol.δ (fun j ↦ X.left.germToFunctionField (chart (S.s c)) (hS.ρ c (K j))) ≠
        0 := by
  obtain ⟨x, hx⟩ := Classical.arbitrary (chart (S.s c))
  obtain ⟨K, W, hW, hxW, hf⟩ := vol.exists_frame _ (hS.affine c) (hS.ρ c) (hS.generated c) x hx
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  refine ⟨K, fun h ↦ ?_⟩
  have h1 : vol.coeff W (resM hW (vol.form _ fun j ↦ hS.ρ c (K j))) = 0 := by
    rw [vol.coeff_res, vol.coeff_form]
    exact h
  have h2 : resM hW (vol.form _ fun j ↦ hS.ρ c (K j)) = 0 :=
    vol.coeff_injective W (h1.trans (map_zero _).symm)
  have h3 : (1 : Γ(X.left, W)) = 0 := smul_frame_injective hf le_rfl (by
    rw [h2, resM_zero, smul_zero, smul_zero])
  exact one_ne_zero h3

/-- Let polynomials homogeneous of one degree `w > 0` vanish at the ratios of every chart. The
determinants of their gradients on two charts and the wedges of the differentials of the ratios have
the same transition functions, up to a power of the ratio of the two sections. -/
private theorem chartDet_change (hS : EmbeddingCharts S) {w : ℕ} (hw : 0 < w)
    (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size) {I : Fin r → MvPolynomial (Fin S.size) k}
    (hI : ∀ a, (I a).IsHomogeneous w) (h0 : ∀ c a, letI := X.hom.sectionsAlgebra (chart (S.s c))
      MvPolynomial.aeval (hS.ρ c) (I a) = 0) {c c' : Fin S.size} (K K' : Fin n → Fin S.size)
    {W : X.left.Opens} (hc : W ≤ chart (S.s c)) (hc' : W ≤ chart (S.s c')) :
    (resR hc (hS.ρ c c') ^ (r * w) * resR hc' (chartDet hS σ I c' K')) •
        resM hc (vol.form _ fun j ↦ hS.ρ c (K j)) =
      (resR hc (hS.ρ c c') ^ S.size * resR hc (chartDet hS σ I c K)) •
        resM hc' (vol.form _ fun j ↦ hS.ρ c' (K' j)) := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : W = ⊥ := by
      ext x
      exact ⟨fun hx ↦ (hW.false ⟨x, hx⟩).elim, fun hx ↦ hx.elim⟩
    subst this
    have : Subsingleton Γ(ω.val, ⊥) := Module.subsingleton Γ(X.left, ⊥) _
    exact Subsingleton.elim _ _
  have h1 : Nonempty (chart (S.s c)) := ⟨⟨_, hc hW.some.2⟩⟩
  have h2 : Nonempty (chart (S.s c')) := ⟨⟨_, hc' hW.some.2⟩⟩
  apply vol.coeff_injective W
  let := fieldAlgebra X.hom
  let x (l : Fin S.size) := germA (chart (S.s c)) (hS.ρ c l)
  let x' (l : Fin S.size) := germA (chart (S.s c')) (hS.ρ c' l)
  have hx (l : Fin S.size) : x l = x c' * x' l := by
    have h := congrArg (X.left.germToFunctionField W) (hS.ρ_mul hc hc' l)
    rw [map_mul, X.left.presheaf.germ_res_apply, X.left.presheaf.germ_res_apply,
      X.left.presheaf.germ_res_apply] at h
    exact h.symm
  have hxc : x c = 1 := (congrArg (germA (chart (S.s c))) (hS.ρ_self c)).trans
    (map_one (X.left.germToFunctionField (chart (S.s c))).hom)
  have hxc' : x' c' = 1 := (congrArg (germA (chart (S.s c'))) (hS.ρ_self c')).trans
    (map_one (X.left.germToFunctionField (chart (S.s c'))).hom)
  obtain ⟨K₁, hK₁⟩ := exists_jac_ne_zero vol hS c
  have hzero (a : Fin r) : MvPolynomial.aeval x' (I a) = 0 := by
    let := X.hom.sectionsAlgebra (chart (S.s c'))
    exact (MvPolynomial.comp_aeval_apply (hS.ρ c') (germA (chart (S.s c'))) (I a)).symm.trans
      ((congrArg (germA (chart (S.s c'))) (h0 c' a)).trans
        (map_zero (X.left.germToFunctionField (chart (S.s c'))).hom))
  have key := frameDet_change σ vol.δ hx hxc hxc' K K' hK₁ hw
    (G := fun a ↦ gradientAt x (I a)) (G' := fun a ↦ gradientAt x' (I a))
    (fun a l ↦ by
      rw [← gradientAt_mul (hI a)]
      congr 1
      exact funext hx)
    (fun a b ↦ gradientAt_dotProduct_tangent vol.δ hx (hI a) (hzero a) b)
  rw [_root_.map_smul, _root_.map_smul, vol.coeff_res, vol.coeff_res, vol.coeff_form,
    vol.coeff_form, Algebra.smul_def, Algebra.smul_def]
  change X.left.germToFunctionField W _ * _ = X.left.germToFunctionField W _ * _
  rw [map_mul, map_mul, map_pow, map_pow, X.left.presheaf.germ_res_apply,
    X.left.presheaf.germ_res_apply, X.left.presheaf.germ_res_apply, ← germA_apply, ← germA_apply,
    ← germA_apply, map_chartDet, map_chartDet]
  exact key

/-- Let polynomials homogeneous of one degree `w > 0` vanish at the ratios of every chart. On an
open set where a wedge of differentials of ratios on one chart is a frame, the determinants of their
gradients on two charts are proportional by a power of the ratio of the two sections and the
coefficient of a wedge of differentials of ratios on the second chart. -/
private theorem chartDet_compat (hS : EmbeddingCharts S) {w : ℕ} (hw : 0 < w)
    (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size) {I : Fin r → MvPolynomial (Fin S.size) k}
    (hI : ∀ a, (I a).IsHomogeneous w) (h0 : ∀ c a, letI := X.hom.sectionsAlgebra (chart (S.s c))
      MvPolynomial.aeval (hS.ρ c) (I a) = 0) {c c' : Fin S.size} {K K' : Fin n → Fin S.size}
    {W : X.left.Opens} (hc : W ≤ chart (S.s c)) (hc' : W ≤ chart (S.s c'))
    (hf : IsFrameOn (resM hc (vol.form _ fun j ↦ hS.ρ c (K j))) W) {h : Γ(X.left, W)}
    (hh : resM hc' (vol.form _ fun j ↦ hS.ρ c' (K' j)) =
      h • resM hc (vol.form _ fun j ↦ hS.ρ c (K j))) :
    resR hc (hS.ρ c c') ^ (r * w) * resR hc' (chartDet hS σ I c' K') =
      resR hc (hS.ρ c c') ^ S.size * h * resR hc (chartDet hS σ I c K) := by
  have h1 := chartDet_change vol hS hw σ hI h0 K K' hc hc'
  rw [hh, smul_smul] at h1
  apply smul_frame_injective hf le_rfl
  rw [resM_refl, h1]
  congr 1
  ring

end Change

section Point

variable {hS : EmbeddingCharts S} {E : Set (MvPolynomial (Fin S.size) k)} {w : ℕ}
  (hE : ChartEquations hS E w) [SmoothOfRelativeDimension n X.hom] (hr : r + n + 1 = S.size)
  {c : Fin S.size}
  (ε : letI := X.hom.sectionsAlgebra (chart (S.s c)); Γ(X.left, chart (S.s c)) →ₐ[k] k)

include hE hr in
/-- If `X` is smooth of relative dimension `n`, the gradients of the equations at a `k`-point of a
chart span a space of dimension `r = S.size - n - 1`. -/
private theorem finrank_gradients : Module.finrank k (Submodule.span k (Set.range fun (e : E) l ↦
    letI := X.hom.sectionsAlgebra (chart (S.s c)); ε (gradientAt (hS.ρ c) e.1 l))) = r := by
  let := X.hom.sectionsAlgebra (chart (S.s c))
  let : Algebra Γ(X.left, chart (S.s c)) k := ε.toRingHom.toAlgebra
  have h1 := finrank_rowsAt (κ := k) (hS.generated c) (hS.ρ_self c) (hE.zero c) (hE.ker c)
    hE.homogeneous
  have h2 := finrank_cotangent n (hS.affine c) ε
  have h3 : rowsAt k (hS.ρ c) E = Submodule.span k (Set.range fun (e : E) l ↦
      ε (gradientAt (hS.ρ c) e.1 l)) := by
    rw [rowsAt, Set.image_eq_range]
    rfl
  rw [← h3]
  omega

include hE hr in
/-- If `X` is smooth of relative dimension `n`, some determinant of the gradients of `r` of the
equations, completed by coordinate vectors, does not vanish at a given `k`-point of a chart. -/
private theorem exists_chartDet_ne_zero (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size) :
    ∃ (I : Fin r → E) (K : Fin n → Fin S.size),
      ε (chartDet hS σ (fun a ↦ (I a).1) c K) ≠ 0 := by
  let := X.hom.sectionsAlgebra (chart (S.s c))
  obtain ⟨I, K, h⟩ := exists_frameDet_ne_zero σ (fun (e : E) l ↦ ε (gradientAt (hS.ρ c) e.1 l))
    (finrank_gradients hE hr ε) (x := fun l ↦ ε (hS.ρ c l)) (c := c)
    (by rw [hS.ρ_self, map_one]) fun e ↦ by
      have h := congrArg ε (gradientAt_dotProduct_self (hE.homogeneous e.1 e.2) (hE.zero c e.1 e.2))
      rw [dotProduct, map_sum, map_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl fun l _ ↦ (map_mul ε _ _).symm
  refine ⟨I, K, ?_⟩
  rw [map_chartDet]
  convert h using 3
  funext l
  exact (map_gradientAt ε _ _ _).symm

include hE hr in
/-- At every closed point of an open set where a wedge of differentials of ratios is a frame, the
corresponding determinant of the gradients of some equations does not vanish. -/
private theorem exists_mem_basicOpen [IsAlgClosed k] [IsIntegral X.left] [IsProper X.hom]
    {ω : LineBundle X.left} (vol : Volume ω n) (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size) {y : X.left}
    (hy : IsClosed {y}) {K : Fin n → Fin S.size} {W : X.left.Opens} (hW : W ≤ chart (S.s c))
    (hyW : y ∈ W) (hf : IsFrameOn (resM hW (vol.form _ fun j ↦ hS.ρ c (K j))) W) :
    ∃ I : Fin r → E, y ∈ X.left.basicOpen (resR hW (chartDet hS σ (fun a ↦ (I a).1) c K)) := by
  let p : closedPoints X.left := ⟨y, hy⟩
  let := X.hom.sectionsAlgebra (chart (S.s c))
  let ε : Γ(X.left, chart (S.s c)) →ₐ[k] k :=
    { Frames.pointEval X.hom p (hW hyW) with
      commutes' := fun a ↦ Frames.pointEval_const X.hom p (hW hyW) a }
  obtain ⟨I, K', h⟩ := exists_chartDet_ne_zero hE hr ε σ
  refine ⟨I, ?_⟩
  have h1 : y ∈ X.left.basicOpen (chartDet hS σ (fun a ↦ (I a).1) c K') :=
    (Frames.pointEval_ne X.hom p (hW hyW) _).mp h
  obtain ⟨b, hb⟩ := exists_coeff hf (resM hW (vol.form _ fun j ↦ hS.ρ c (K' j)))
  have h2 := chartDet_compat vol hS hE.positive σ (I := fun a ↦ (I a).1)
    (fun a ↦ hE.homogeneous _ (I a).2) (fun c a ↦ hE.zero c _ (I a).2) hW hW hf hb
  rw [hS.ρ_self, resR_one, one_pow, one_pow, one_mul, one_mul] at h2
  have h3 : y ∈ X.left.basicOpen (resR hW (chartDet hS σ (fun a ↦ (I a).1) c K')) := by
    rw [Scheme.basicOpen_res]
    exact ⟨hyW, h1⟩
  rw [h2, Scheme.basicOpen_mul] at h3
  exact h3.2

include hE hr in
/-- At the projective coordinates of a point, the maximal minors of vectors in the normal fibre are
proportional to the determinants of the gradients of the equations, when one of these does not
vanish, with a nonzero factor for independent vectors. -/
private theorem exists_minor_eq_chartDet [IsAlgClosed k] [Fintype E]
    (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size) {x : X.left} {z : Fin S.size → k}
    (hz : Evaluates S x z) (hε : ∀ l, z l = z c * ε (hS.ρ c l))
    {K : Fin n → Fin S.size} {I₀ : Fin r → E}
    (h : ε (chartDet hS σ (fun a ↦ (I₀ a).1) c K) ≠ 0) (v : Fin r → E → k)
    (hv : ∀ j, v j ∈ fibre E z) : ∃ b : k, (LinearIndependent k v → b ≠ 0) ∧
      ∀ I : Fin r → E, minor v I = b * ε (chartDet hS σ (fun a ↦ (I a).1) c K) := by
  let := X.hom.sectionsAlgebra (chart (S.s c))
  let G (e : E) (l : Fin S.size) : k := ε (gradientAt (hS.ρ c) e.1 l)
  have hG (I : Fin r → E) : ε (chartDet hS σ (fun a ↦ (I a).1) c K) =
      frameDet σ (fun a ↦ G (I a)) (coordRows k (Fin.cons c K)) := by
    rw [map_chartDet]
    congr 1
    funext a l
    exact (map_gradientAt ε _ _ _).symm
  have hspan : Submodule.span k (Set.range (column E z)) ≤
      Submodule.span k (Set.range fun l e ↦ G e l) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have h1 : column E z l = z c ^ (w - 1) • fun e ↦ G e l := by
      funext e
      exact (column_apply l e).trans (eval_point ε hε _ ((hE.homogeneous e.1 e.2).pderiv (i := l)))
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨b, hb, hm⟩ := exists_minor_eq σ G (finrank_gradients hE hr ε) (Fin.cons c K) (I₀ := I₀)
    (by rw [← hG]; exact h) v fun j ↦ hspan ((fibre_facts n hE x z hz).2 (hv j))
  exact ⟨b, hb, fun I ↦ by rw [hG, hm]⟩

end Point

section Cover

variable [IsIntegral X.left] {ω : LineBundle X.left}

/-- A choice, at each point, of a chart and of a neighbourhood on which a wedge of differentials of
ratios of that chart is a frame. -/
private structure FrameCover (vol : Volume ω n) (hS : EmbeddingCharts S) where
  /-- The chart. -/
  c : X.left → Fin S.size
  /-- The indices of the ratios. -/
  K : X.left → Fin n → Fin S.size
  /-- The neighbourhood. -/
  W : X.left → X.left.Opens
  le : ∀ x, W x ≤ chart (S.s (c x))
  mem : ∀ x, x ∈ W x
  frame : ∀ x, IsFrameOn (resM (le x) (vol.form _ fun j ↦ hS.ρ (c x) (K x j))) (W x)

/-- Every volume has a cover by neighbourhoods on which wedges of differentials of ratios are
frames. -/
private theorem exists_frameCover (vol : Volume ω n) (hS : EmbeddingCharts S) :
    Nonempty (FrameCover vol hS) := by
  choose c hc using S.free
  choose K W hWc hxW hWf using fun x ↦ vol.exists_frame _ (hS.affine (c x)) (hS.ρ (c x))
    (hS.generated (c x)) x (mem_chart_iff.mpr (hc x))
  exact ⟨⟨c, K, W, hWc, hxW, hWf⟩⟩

namespace FrameCover

variable {vol : Volume ω n} {hS : EmbeddingCharts S} (F : FrameCover vol hS)

/-- The section of the chart at a point. -/
private def coordinate (x : X.left) : Γ(A.val, F.W x) := resM le_top (S.s (F.c x))

/-- The wedge of differentials of ratios at a point. -/
private def form (x : X.left) : Γ(ω.val, F.W x) :=
  resM (F.le x) (vol.form _ fun j ↦ hS.ρ (F.c x) (F.K x j))

/-- The ratio of the sections at two points. -/
private def ratio (x y : X.left) : Γ(X.left, F.W x ⊓ F.W y) :=
  resR (inf_le_left.trans (F.le x)) (hS.ρ (F.c x) (F.c y))

/-- The determinant of the gradients of equations on the chart at a point. -/
private def det {E : Set (MvPolynomial (Fin S.size) k)} (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size)
    (I : Fin r → E) (x : X.left) : Γ(X.left, F.W x) :=
  resR (F.le x) (chartDet hS σ (fun b ↦ (I b).1) (F.c x) (F.K x))

private theorem isFrameOn_coordinate (x : X.left) : IsFrameOn (F.coordinate x) (F.W x) := by
  have h := ((isFrameOn_chart (S.s (F.c x))).mono (F.le x)).map (homOfLE (F.le x))
  have h1 : F.coordinate x = resM (F.le x) (resM le_top (S.s (F.c x))) := (resM_resM _ _ _).symm
  rw [h1]
  exact h

private theorem coordinate_res (x y : X.left) :
    resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (F.coordinate y) =
      F.ratio x y • resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) (F.coordinate x) := by
  have h := congrArg (resM (inf_le_left.trans (F.le x) : F.W x ⊓ F.W y ≤ _))
    (hS.ratio (F.c x) (F.c y))
  rw [resM_smul, resM_resM, resM_resM] at h
  exact (resM_resM _ _ _).trans (h.trans (congrArg _ (resM_resM _ _ _).symm))

private theorem isFrameOn_res {M : X.left.Modules} {x : X.left} {s : Γ(M, F.W x)}
    (hs : IsFrameOn s (F.W x)) (y : X.left) :
    IsFrameOn (resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) s) (F.W x ⊓ F.W y) :=
  (hs.mono inf_le_left).map (homOfLE inf_le_left)

variable {E : Set (MvPolynomial (Fin S.size) k)} {w : ℕ} (hE : ChartEquations hS E w)
  (σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size)

include hE in
/-- The determinants at two points, times the transition functions of the powers of `A` and of the
wedges of differentials, agree. -/
private theorem det_compat (I : Fin r → E) (x y : X.left) {h : Γ(X.left, F.W x ⊓ F.W y)}
    (hh : resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (F.form y) =
      h • resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) (F.form x)) :
    F.ratio x y ^ S.size * h * resR inf_le_left (F.det σ I x) =
      F.ratio x y ^ (r * w) * resR inf_le_right (F.det σ I y) := by
  have h2 : resM (inf_le_left.trans (F.le x)) (vol.form _ fun j ↦ hS.ρ (F.c x) (F.K x j)) =
      resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) (F.form x) := (resM_resM _ _ _).symm
  have h3 : resM (inf_le_right.trans (F.le y)) (vol.form _ fun j ↦ hS.ρ (F.c y) (F.K y j)) =
      resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (F.form y) := (resM_resM _ _ _).symm
  have key := chartDet_compat vol hS hE.positive σ (I := fun b ↦ (I b).1)
    (fun b ↦ hE.homogeneous _ (I b).2) (fun c b ↦ hE.zero c _ (I b).2)
    (inf_le_left.trans (F.le x)) (inf_le_right.trans (F.le y)) (K := F.K x) (K' := F.K y) (h := h)
    (by rw [h2]; exact F.isFrameOn_res (F.frame x) y) (by rw [h2, h3]; exact hh)
  rw [det, det, resR_resR, resR_resR]
  exact key.symm

section Powers

variable {m : ℕ} {pw : ∀ U : X.left.Opens, Γ(A.val, U) → Γ((powerLine A m).val, U)}
  (hpw : ∀ U (a : Γ(X.left, U)) s, pw U (a • s) = a ^ m • pw U s)
  (hres : ∀ {U V : X.left.Opens} (h : V ≤ U) s, resM h (pw U s) = pw V (resM h s))

include hpw hres

private theorem power_res (x y : X.left) :
    resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (pw _ (F.coordinate y)) =
      F.ratio x y ^ m • resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) (pw _ (F.coordinate x)) := by
  rw [hres, hres, coordinate_res, hpw]

private theorem tensor_res (x y : X.left) {h : Γ(X.left, F.W x ⊓ F.W y)}
    (hh : resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (F.form y) =
      h • resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x) (F.form x)) :
    resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y)
        (tensorSections (pw _ (F.coordinate y)) (F.form y)) =
      (F.ratio x y ^ m * h) • resM (inf_le_left : F.W x ⊓ F.W y ≤ F.W x)
        (tensorSections (pw _ (F.coordinate x)) (F.form x)) := by
  have h1 (z : X.left) (hz : F.W x ⊓ F.W y ≤ F.W z) :
      resM hz (tensorSections (pw _ (F.coordinate z)) (F.form z)) =
        tensorSections (resM hz (pw _ (F.coordinate z))) (resM hz (F.form z)) :=
    map_homOfLE_tensorSections _ _ _
  rw [h1, h1, F.power_res hpw hres, hh, tensorSections_smul_left, tensorSections_smul_right,
    smul_smul]

end Powers

include hE in
/-- The determinants of the gradients of the equations are the coefficients of global sections of
the quotient of the `r * w`th power of `A` by the product of its power of exponent `S.size` with
`ω`. -/
private theorem exists_sections : ∃ (L Q : LineBundle X.left) (φ : ∀ x, Γ(L.val, F.W x))
    (t : (Fin r → E) → Γ(L.val, ⊤)),
      Nonempty ((tensorLine L Q).val ≅ (powerLine A (r * w)).val) ∧
      Nonempty (Q.val ≅ (tensorLine (powerLine A S.size) ω).val) ∧
      (∀ x, IsFrameOn (φ x) (F.W x)) ∧
      ∀ I x, resM (le_top : F.W x ≤ ⊤) (t I) = F.det σ I x • φ x := by
  obtain ⟨pw, hpwf, hpwm, hpwr⟩ := exists_powers A (r * w)
  obtain ⟨qw, hqwf, hqwm, hqwr⟩ := exists_powers A S.size
  let Q : LineBundle X.left := ⟨(powerLine A S.size).val ⊗ ω.val,
    (powerLine A S.size).2.tensor ω.2⟩
  have hp (x : X.left) := hpwf _ _ (F.isFrameOn_coordinate x)
  have hq (x : X.left) : IsFrameOn (M := Q.val)
      (tensorSections (qw _ (F.coordinate x)) (F.form x)) (F.W x) :=
    (hqwf _ _ (F.isFrameOn_coordinate x)).tensorSections (F.frame x)
  obtain ⟨L, φ, iso, hφ, hglue⟩ := exists_quotient_sections (powerLine A (r * w)) Q F.W
    (fun x ↦ ⟨x, F.mem x⟩) (fun x ↦ pw _ (F.coordinate x)) hp
    (fun x ↦ tensorSections (qw _ (F.coordinate x)) (F.form x)) hq
  have hcompat (I : Fin r → E) (x y : X.left) (u v : Γ(X.left, F.W x ⊓ F.W y))
      (hu : resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (pw _ (F.coordinate y)) =
        u • resM inf_le_left (pw _ (F.coordinate x)))
      (hv : resM (M := Q.val) (inf_le_right : F.W x ⊓ F.W y ≤ F.W y)
          (tensorSections (qw _ (F.coordinate y)) (F.form y)) =
        v • resM (M := Q.val) inf_le_left
          (tensorSections (qw _ (F.coordinate x)) (F.form x))) :
      v * resR inf_le_left (F.det σ I x) = u * resR inf_le_right (F.det σ I y) := by
    obtain ⟨h, hh⟩ := exists_coeff (F.isFrameOn_res (F.frame x) y)
      (resM (inf_le_right : F.W x ⊓ F.W y ≤ F.W y) (F.form y))
    have hu' : F.ratio x y ^ (r * w) = u := smul_frame_injective (hp x) inf_le_left
      ((F.power_res hpwm hpwr x y).symm.trans hu)
    have hv' : F.ratio x y ^ S.size * h = v := smul_frame_injective (hq x) inf_le_left
      ((F.tensor_res hqwm hqwr x y hh).symm.trans hv)
    rw [← hu', ← hv']
    exact F.det_compat hE σ I x y hh
  choose t ht using fun I ↦ hglue (F.det σ I) (hcompat I)
  exact ⟨L, Q, φ, t, iso, ⟨(moduleTensorIso _ _).symm⟩, hφ, ht⟩

include hE in
/-- The global sections with coefficients the determinants of the gradients of the equations have no
common zeros. -/
private theorem exists_notMem_zeroSet [IsAlgClosed k] [IsProper X.hom]
    [SmoothOfRelativeDimension n X.hom]
    (hr : r + n + 1 = S.size) {L : LineBundle X.left} {φ : ∀ x, Γ(L.val, F.W x)}
    (hφ : ∀ x, IsFrameOn (φ x) (F.W x)) {t : (Fin r → E) → Γ(L.val, ⊤)}
    (ht : ∀ I x, resM (le_top : F.W x ≤ ⊤) (t I) = F.det σ I x • φ x) (x : X.left) :
    ∃ I, x ∉ zeroSet (t I) := by
  by_contra! hx
  have hZ : IsClosed (⋂ I, zeroSet (t I)) := isClosed_iInter fun I ↦ isClosed_zeroSet _
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨y, hyZ, hy⟩ := hZ.exists_closed_singleton ⟨x, Set.mem_iInter.mpr hx⟩
  obtain ⟨I, hI⟩ := exists_mem_basicOpen hE hr vol σ hy (F.le y) (F.mem y) (F.frame y)
  exact (frame_iff (hφ y) (ht I y) y (F.mem y)).mpr hI (Set.mem_iInter.mp hyZ I)

include hE in
/-- The maximal minors of vectors in the normal fibre at a point are proportional to the coordinates
of the point in every basepoint-free system whose sections have the determinants of the gradients of
the equations as coefficients, with a nonzero factor for independent vectors. -/
private theorem exists_minor_eq_coordinate [IsAlgClosed k] [SmoothOfRelativeDimension n X.hom]
    [Fintype E] (hr : r + n + 1 = S.size)
    {L : LineBundle X.left} {φ : ∀ x, Γ(L.val, F.W x)} (hφ : ∀ x, IsFrameOn (φ x) (F.W x))
    {T : System (X := X) L} {indices : Fin T.size → Fin r → E}
    (ht : ∀ i x, resM (le_top : F.W x ≤ ⊤) (T.s i) = F.det σ (indices i) x • φ x) {x : X.left}
    {z : Fin S.size → k} {y : Fin T.size → k} (hz : Evaluates S x z) (hy : Evaluates T x y)
    (v : Fin r → E → k) (hv : ∀ j, v j ∈ fibre E z) :
    ∃ b : k, (LinearIndependent k v → b ≠ 0) ∧ ∀ i, minor v (indices i) = b * y i := by
  obtain ⟨-, ε, hε, hev⟩ := exists_point_chart hS hz (F.le x (F.mem x))
  let := X.hom.sectionsAlgebra (chart (S.s (F.c x)))
  let β (I : Fin r → E) : k := ε (chartDet hS σ (fun b ↦ (I b).1) (F.c x) (F.K x))
  have hβ (I : Fin r → E) : scalarAt X x (β I) =
      (X.left.evaluation (F.W x) x (F.mem x)).hom (F.det σ I x) :=
    (hev _).trans (eval_res _ _ _ _).symm
  obtain ⟨s, hs, hys⟩ := exists_scale hy (F.mem x) (hφ x) (fun i ↦ ht i x)
    (β := fun i ↦ β (indices i)) fun i ↦ hβ _
  obtain ⟨i₀, hi₀⟩ := T.free x
  have h0 : β (indices i₀) ≠ 0 := by
    have h1 := (frame_iff (hφ x) (ht i₀ x) x (F.mem x)).mp hi₀
    rw [← X.left.evaluation_ne_zero_iff_mem_basicOpen x (F.mem x)] at h1
    intro h2
    exact h1 ((hβ _).symm.trans (by rw [h2, map_zero]))
  obtain ⟨b, hb, hm⟩ := exists_minor_eq_chartDet hE hr ε σ hz hε h0 v hv
  refine ⟨b / s, fun hi ↦ div_ne_zero (hb hi) hs, fun i ↦ ?_⟩
  rw [hm, hys, ← mul_assoc, div_mul_cancel₀ _ hs]

end FrameCover

end Cover

/-- Let `X` be integral, proper and smooth of relative dimension `n` over an algebraically closed
field, and let `E` be chart equations of degree `w` for a system `S` of `A`. There are a list of
maximal minors and a basepoint-free system of a line bundle such that these minors of
`r = S.size - n - 1` vectors in the normal fibre at a point are, up to a factor, the coordinates of
the point in the system, with a nonzero factor for independent vectors. The degree of this line
bundle on every curve is at least `(r * w - S.size) * deg A - deg Ωⁿ`. -/
private theorem exists_plucker [IsAlgClosed k] [IsIntegral X.left] [IsProper X.hom] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] {ω : LineBundle X.left}
    (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n) {hS : EmbeddingCharts S} {E w}
    (hE : ChartEquations hS E w) [Fintype E] {r : ℕ} (hr : r + n + 1 = S.size) :
    ∃ (L : LineBundle X.left) (T : System (X := X) L) (indices : Fin T.size → Fin r → E),
      (∀ x z y, Evaluates S x z → Evaluates T x y → ∀ v : Fin r → E → k,
        (∀ j, v j ∈ fibre E z) →
          ∃ c : k, (LinearIndependent k v → c ≠ 0) ∧ ∀ i, minor v (indices i) = c * y i) ∧
      ∀ C : Curve X,
        (r * (w : ℝ) - S.size) * curveDegrees C A - curveDegrees C ω ≤ curveDegrees C L := by
  classical
  obtain ⟨vol⟩ := exists_volume n e
  obtain ⟨F⟩ := exists_frameCover vol hS
  let σ : Fin r ⊕ Fin (n + 1) ≃ Fin S.size := finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨L, Q, φ, t, ⟨iso⟩, ⟨iso'⟩, hφ, ht⟩ := F.exists_sections hE σ
  let idx := (Fintype.equivFin (Fin r → E)).symm
  let T : System (X := X) L :=
    { size := Fintype.card (Fin r → E)
      s := fun i ↦ t (idx i)
      free := fun x ↦ by
        obtain ⟨I, hI⟩ := F.exists_notMem_zeroSet hE σ hr hφ ht x
        exact ⟨idx.symm I, by rwa [idx.apply_symm_apply]⟩ }
  refine ⟨L, T, idx, fun x z y hz hy v hv ↦
    F.exists_minor_eq_coordinate hE σ hr hφ (T := T) (fun i ↦ ht (idx i)) hz hy v hv, fun C ↦ ?_⟩
  have h1 := curveDegrees_congr C iso
  rw [curveDegrees_tensor, curveDegrees_congr C iso', curveDegrees_tensor,
    curveDegrees_power, curveDegrees_power] at h1
  push_cast at h1
  linarith

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

end

public section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open ProjectiveCoordinates NormalVectors

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {A : LineBundle X.left}
  {S : System (X := X) A}

/-- Let `X` be integral, proper and smooth of relative dimension `n` over an algebraically closed
field. Every system with embedding charts of a line bundle on `X` has cone equations with normal
data for every line bundle isomorphic to the sheaf of top differential forms. -/
private theorem normalData_of_charts [IsAlgClosed k] [IsIntegral X.left] [IsProper X.hom] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] {ω : LineBundle X.left}
    (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n) (hS : EmbeddingCharts S) :
    ∃ B : ConeEquations S, Nonempty (NormalData B ω n) := by
  obtain ⟨E, w, hE⟩ := exists_chartEquations hS
  let B : ConeEquations S :=
    { equations := E
      holds := solves_of_charts hE
      realizes := fun d p _ hp hs ↦ realizes_of_charts hE d p hp hs }
  have : Fintype E := hE.finite.fintype
  obtain ⟨x₀, z₀, hz₀⟩ := exists_evaluates hS
  have hle : n + 1 ≤ S.size := by
    have := (fibre_facts n hE x₀ z₀ hz₀).1
    omega
  obtain ⟨L, T, indices, hpl, hdeg⟩ := exists_plucker n e hE
    (r := S.size - n - 1) (by omega)
  refine ⟨B, ⟨{ finite := this
                w := w
                positive := hE.positive
                homogeneous := hE.homogeneous
                r := S.size - n - 1
                codim := by omega
                rank := fun x z hz ↦ by
                  have h := (fibre_facts n hE x z hz).1
                  change Module.finrank k (fibre E z) = _
                  omega
                columns := fun x z hz ↦ (fibre_facts n hE x z hz).2
                L := L
                T := T
                indices := indices
                plucker := hpl
                degree := hdeg }⟩⟩

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations
end

@[expose] public noncomputable section

/-! ### Normal data for the top differential forms -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open ProjectiveCoordinates Internal.ProjectiveCharts NormalVectors

variable {k : Type u} [Field k]

/- Let `X` be a Noetherian integral projective scheme, smooth of relative dimension `n` over an
algebraically closed field, and let `ω` be a line bundle isomorphic to the sheaf of top differential
forms. For some fixed line bundle `L`, every twist `L ⊗ G` by a globally generated line bundle `G`
admits normal data for `ω`. -/
theorem normal_presentations_omega [IsAlgClosed k] {X : Over (Spec (.of k))} [IsIntegral X.left]
    [IsNoetherian X.left] (n : ℕ) [SmoothOfRelativeDimension n X.hom]
    (projective : ProjectiveSpace.IsProjective X) (ω : LineBundle X.left)
    (e : ω.val ≅ Scheme.Hom.topDifferentials X.hom n) : NormalPresentations (X := X) ω n := by
  have := projective.isProper
  obtain ⟨m, f, hc, hf⟩ := projective
  have : Nonempty X.left := inferInstance
  cases m with
  | zero => exact isEmpty_proj_zero.elim (f (Classical.arbitrary X.left))
  | succ a =>
    have hf' : X.hom = f ≫ ProjSpace.π k a := by
      rw [hf]; rfl
    refine ⟨((Standard.ratios k a).pull f).line, fun G hG ↦ ?_⟩
    obtain ⟨T⟩ := exists_system (X := X) G hG
    obtain ⟨S, ⟨hS⟩⟩ := exists_charts_tensor f hf' T
    exact ⟨S, normalData_of_charts n e hS⟩

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations
