/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.Operations
import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates

/-!
# 3. Curves of genus zero in polynomial coordinates

The key statement is `rational_coordinates`: over an algebraically closed field, every curve `C` of
genus zero on `X` is `Parametrized`. This means that there are points `p t` of `C`, one for each `t`
in the field, such that for every line bundle `L` on `X` and every finite system of sections of `L`
without common zero the coordinates of the points `p t` in this system are given by polynomials in
`t`; the polynomials have no common zero, and their largest degree is exactly the degree of `L` on
`C`. One parametrization serves all systems at once. Here `C` is an integral proper curve with a
morphism to `X`, and genus zero means that the first cohomology of its structure sheaf vanishes.
Smoothness of `C` is not assumed.

The proof never shows that `C` is isomorphic to the projective line. It works with functions on the
closed points of `C`.

**Linear algebra of series.** A `Series` is a space of functions of finite dimension `d + 1` on a
set, without common zero, whose nonzero members have finitely many zeros, and in which every member
has a zero if `d > 0`. Two series `S` and `T` satisfy `Good S T` if the products of their members
span a space of dimension at most `S.d + T.d + 1`, whose nonzero members again have finitely many
zeros. From this alone:

1. If `S.d > 0`, then `S` contains two independent members `a` and `b` such that `a·T + b·T` has at
   most one dimension more than `T`, for every `T` with `Good S T` (`Series.exists_pencil`). They
   are what remains of `S` when a zero is prescribed at `S.d - 1` points.
2. For such a pencil and `T` there are members `w 0, …, w d` of `T`, `d = T.d`, not all zero, with
   `a·w (i + 1) = b·w i` (`exists_chain`): the relation is a system of linear equations with more
   unknowns than conditions. So `w i` is `w 0` times the `i`-th power of the function `b / a`,
   wherever `a` is not zero.
3. On an infinite set, sending a polynomial `∑ cᵢ tⁱ` of degree at most `d` to `∑ cᵢ·w i` is a
   bijection onto `T` (`Chain.expand_bijective`). So, outside finitely many points, every member of
   `T` is `w 0` times a polynomial in `b / a`.
4. Over an algebraically closed field there is for each `t` a point `p t` at which `w i = tⁱ·w 0`
   and `w 0` is not zero, namely a zero of the member of `S` that step 3 assigns to `(X - t)^S.d`.
   The same points serve for every `T` with `Good S T`, because an identity between products of
   members of `S` and `T` that holds outside finitely many points holds everywhere. If members of
   `T` have no common zero, their polynomials have none either, and one of them has degree `d`, as
   one sees at a point where all `w i` of `S` but the last are zero (`Series.simultaneous`; it
   assumes `Good S S` and `S.d > 0`).

**The series of a curve.** Let `f` be the structure morphism of an integral proper curve of genus
zero, and `M` a line bundle on it whose sections have no common zero. In chosen frames at the closed
points the sections of `M` become functions; they form a series of degree `deg M` (`Frames.series`,
with `Frames.series_degree`). A nonzero section of `M` embeds the structure sheaf in `M` with a
quotient that lives at finitely many points; so the first cohomology of `M` vanishes along with that
of the structure sheaf, and `dim H⁰(M) = deg M + 1` (by the results of chapter A). If the section
has no zero, the quotient is zero, and so is the degree; hence in positive degree every section has
a zero (`Frames.exists_root`). The product of two such series lies in the series of the tensor
product, whose degree is the sum; hence any two are `Good` (`Frames.good`).

For `rational_coordinates` one pulls all systems back to `C`. If one of them has positive degree,
step 4 applies with it as `S`. If all have degree zero, their coordinates are constant, and a single
point serves for all `t`.

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open Module

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalCoordinates

open PolynomialTuples

/-! ### Pencils in linear systems of minimal product dimension -/

section

open Filter Polynomial

variable {k α : Type*} [Field k]

/- A finite-dimensional space of functions with no common zero and only finitely many zeros
of each nonzero function. In dimension greater than one no member is nowhere zero. -/
structure Series (k α : Type*) [Field k] where
  /-- The space of functions in the series. -/
  V : Submodule k (α → k)
  /-- The function space is finite-dimensional. -/
  finite : Module.Finite k V
  /-- The degree parameter of the series. -/
  d : ℕ
  /-- The dimension is one more than the degree. -/
  dim : finrank k V = d + 1
  /-- At every point some member is nonzero. -/
  free : ∀ x, ∃ a ∈ V, a x ≠ 0
  /-- Every nonzero member has a finite zero set. -/
  zeros : ∀ a ∈ V, a ≠ 0 → {x | a x = 0}.Finite
  /-- In positive degree every member vanishes somewhere. -/
  root : 0 < d → ∀ a ∈ V, ∃ x, a x = 0

attribute [instance] Series.finite

namespace Series

/- The product span is finite-dimensional of dimension at most the sum of the degrees plus one,
and its nonzero elements have finitely many zeros. -/
structure Good (S T : Series k α) : Prop where
  /-- The space spanned by pairwise products is finite-dimensional. -/
  finite : Module.Finite k (S.V * T.V : Submodule k (α → k))
  /-- The dimension of the product span is at most the sum of the degrees plus one. -/
  dim : finrank k (S.V * T.V : Submodule k (α → k)) ≤ S.d + T.d + 1
  /-- Each nonzero function in the product span has finitely many zeros. -/
  zeros : ∀ a ∈ S.V * T.V, a ≠ 0 → {x | a x = 0}.Finite

variable {S T : Series k α}

private theorem smaller (W : Submodule k (α → k)) [Module.Finite k W] (x : α)
    (h : ∃ a ∈ W, a x ≠ 0) :
    finrank k ↥(W ⊓ LinearMap.ker (LinearMap.proj (φ := fun _ : α ↦ k) (R := k) x)) + 1 =
      finrank k W := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  refine Module.Dual.finrank_ker_add_one_of_ne_zero
    (f := (LinearMap.proj (φ := fun _ : α ↦ k) (R := k) x).comp W.subtype) fun e ↦ ?_
  obtain ⟨a, ha, hx⟩ := h
  exact hx (LinearMap.congr_fun e ⟨a, ha⟩)

private theorem shrink (S : Series k α) (hd : 0 < S.d) :
    ∃ W : Submodule k (α → k), W ≤ S.V ∧ finrank k W = 2 ∧
      ∀ T, Good S T → finrank k ↥(W * T.V) ≤ T.d + 2 := by
  suffices h : ∀ W : Submodule k (α → k), W ≤ S.V → 2 ≤ finrank k W →
      (∀ T, Good S T → finrank k ↥(W * T.V) ≤ T.d + finrank k W) →
      ∃ W : Submodule k (α → k), W ≤ S.V ∧ finrank k W = 2 ∧
        ∀ T, Good S T → finrank k ↥(W * T.V) ≤ T.d + 2 by
    exact h S.V le_rfl (by rw [S.dim]; omega) (fun T hT ↦ by
      rw [S.dim]; have := hT.dim; omega)
  intro W hW hw hT
  induction hn : finrank k W using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases he : n = 2
    · exact ⟨W, hW, hn.trans he, fun T ht ↦ by simpa only [hn, he] using hT T ht⟩
    have : Module.Finite k W := Module.Finite.of_injective (Submodule.inclusion hW)
      (Submodule.inclusion_injective _)
    have hne : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank k W)
    obtain ⟨a, ha⟩ := exists_ne (0 : W)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (show a.val ≠ 0 from fun h ↦ ha (Subtype.ext h))
    let K := LinearMap.ker (LinearMap.proj (φ := fun _ : α ↦ k) (R := k) x)
    let D := W ⊓ K
    have hD : D ≤ W := inf_le_left
    have hd' : finrank k D + 1 = finrank k W := smaller W x ⟨a, a.property, hx⟩
    refine ih (finrank k D) (by omega) D (hD.trans hW) (by omega) (fun T h ↦ ?_) rfl
    have hlt : D * T.V < W * T.V := by
      have hle : D * T.V ≤ K := Submodule.mul_le.mpr fun u hu v _ ↦ by
        change u x * v x = 0
        rw [show u x = 0 from hu.2, zero_mul]
      refine lt_of_le_not_ge (Submodule.mul_le.mpr fun u hu v hv ↦
        Submodule.mul_mem_mul (hD hu) hv) fun h' ↦ ?_
      obtain ⟨b, hb, hb0⟩ := T.free x
      exact mul_ne_zero hx hb0 (hle (h' (Submodule.mul_mem_mul a.property hb)))
    have hle : W * T.V ≤ S.V * T.V := Submodule.mul_le.mpr fun u hu v hv ↦
      Submodule.mul_mem_mul (hW hu) hv
    have := h.finite
    have : Module.Finite k ↥(W * T.V) := Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective _)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := hT T h
    omega

/- A pencil of sections whose products with each compatible system have at most one
more dimension than that system. -/
structure Pencil (S : Series k α) where
  /-- The first function of the pencil. -/
  a : α → k
  /-- The second function of the pencil. -/
  b : α → k
  /-- The first function belongs to the series. -/
  ha : a ∈ S.V
  /-- The second function belongs to the series. -/
  hb : b ∈ S.V
  /-- The first function is not identically zero. -/
  ha0 : a ≠ 0
  /-- The second function is not a scalar multiple of the first. -/
  indep : ∀ c : k, b ≠ c • a
  /-- Products with a compatible series lie in a space of dimension at most one more than the
  dimension of that series. -/
  small : ∀ T, Good S T → ∃ R : Submodule k (α → k), Module.Finite k R ∧
    finrank k R ≤ T.d + 2 ∧ ∀ z ∈ T.V, a * z ∈ R ∧ b * z ∈ R

/-- Every positive-degree series contains a pencil whose products with any compatible series
span a space of dimension at most one more than that series. -/
private theorem exists_pencil (hd : 0 < S.d) : Nonempty (Pencil S) := by
  obtain ⟨W, hW, hw, hs⟩ := shrink S hd
  have : Module.Finite k W := Module.Finite.of_injective (Submodule.inclusion hW)
    (Submodule.inclusion_injective _)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hw]; decide : 0 < finrank k W)
  obtain ⟨a, ha⟩ := exists_ne (0 : W)
  have ha0 : a.val ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hex : ∃ b ∈ W, b ∉ Submodule.span k {a.val} := by
    by_contra! h
    have := Submodule.finrank_mono (show W ≤ Submodule.span k {a.val} from fun b hb ↦ h b hb)
    rw [finrank_span_singleton ha0, hw] at this
    omega
  obtain ⟨b, hb, hb'⟩ := hex
  refine ⟨⟨a, b, hW a.property, hW hb, ha0, fun c h ↦ ?_, fun T h ↦ ?_⟩⟩
  · exact hb' (Submodule.mem_span_singleton.mpr ⟨c, h.symm⟩)
  · have := h.finite
    have hle : W * T.V ≤ S.V * T.V := Submodule.mul_le.mpr fun u hu v hv ↦
      Submodule.mul_mem_mul (hW hu) hv
    exact ⟨_, Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective _), hs T h, fun z hz ↦
        ⟨Submodule.mul_mem_mul a.property hz, Submodule.mul_mem_mul hb hz⟩⟩

end Series

end

/-! ### Monomial bases for systems of minimal product dimension -/

namespace Series

open Filter Polynomial

variable {k α : Type*} [Field k] {S T : Series k α}

/- A nonzero tuple of sections whose consecutive terms satisfy the pointwise relation of the
pencil. -/
structure Chain (P : S.Pencil) (T : Series k α) where
  /-- The tuple of sections, indexed from zero through the degree of `T`. -/
  w : Fin (T.d + 1) → T.V
  /-- The tuple is not identically zero. -/
  ne : w ≠ 0
  /-- Successive terms satisfy the cross-multiplication identity of the pencil at each point. -/
  step : ∀ (i : Fin T.d) x, P.a x * (w i.succ).val x = P.b x * (w i.castSucc).val x

variable (P : S.Pencil)

/-- For any pencil of `S`, a series `T` satisfying `Good S T` admits a chain of `T.d + 1`
sections for that pencil. -/
private theorem exists_chain (h : Good S T) : Nonempty (Chain P T) := by
  obtain ⟨R, hR, hd, hr⟩ := P.small T h
  let F : (Fin (T.d + 1) → T.V) →ₗ[k] (Fin T.d → R) :=
    { toFun := fun w i ↦ ⟨P.a * (w i.succ).val - P.b * (w i.castSucc).val,
        R.sub_mem (hr _ (w i.succ).property).1 (hr _ (w i.castSucc).property).2⟩
      map_add' := by
        intro w v
        ext i x
        simp only [Pi.add_apply, Submodule.coe_add, Pi.sub_apply, Pi.mul_apply]
        ring
      map_smul' := by
        intro c w
        ext i x
        simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.mul_apply,
          RingHom.id_apply, smul_eq_mul]
        ring }
  have hk : LinearMap.ker F ≠ ⊥ := by
    intro he
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [finrank_pi_fintype, finrank_pi_fintype] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, T.dim] at hle
    nlinarith [Nat.mul_le_mul_left T.d hd]
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨⟨w, hn, fun i x ↦ sub_eq_zero.mp ?_⟩⟩
  exact congrArg (fun g : Fin T.d → R ↦ (g i).val x) (LinearMap.mem_ker.mp hw)

namespace Pencil

/-- The quotient of the second pencil function by the first, with value zero when the
denominator vanishes. -/
private def param (x : α) : k := P.b x / P.a x

/-- The first function of a pencil is nonzero outside a finite set. -/
private theorem eventually_a : ∀ᶠ x in cofinite, P.a x ≠ 0 := by
  simpa only [eventually_cofinite, not_not] using S.zeros _ P.ha P.ha0

private theorem eventually_param (c : k) : ∀ᶠ x in cofinite, P.param x ≠ c := by
  have h : ∀ᶠ x in cofinite, (P.b - c • P.a) x ≠ 0 := by
    simpa only [eventually_cofinite, not_not] using
      S.zeros _ (S.V.sub_mem P.hb (S.V.smul_mem c P.ha)) (sub_ne_zero.mpr (P.indep c))
  filter_upwards [h, P.eventually_a] with x hx ha
  exact fun he ↦ hx (sub_eq_zero.mpr ((div_eq_iff ha).mp he))

private theorem eventually_poly {q : k[X]} (hq : q ≠ 0) :
    ∀ᶠ x in cofinite, q.eval (P.param x) ≠ 0 := by
  have hf := finite_setOfPred_isRoot hq
  have h : (⋃ c ∈ {y | q.IsRoot y}, {x | ¬P.param x ≠ c}).Finite :=
    hf.biUnion fun c _ ↦ eventually_cofinite.mp (P.eventually_param c)
  exact eventually_cofinite.mpr (h.subset fun x hx ↦ Set.mem_iUnion₂.mpr
    ⟨P.param x, not_not.mp hx, not_not.mpr rfl⟩)

end Pencil

namespace Chain

variable {P} (Z : Chain P T)

/-- Where the first pencil function is nonzero, the term at index `i` is the initial term times
the `i`th power of the pencil parameter. -/
private theorem value (x : α) (hx : P.a x ≠ 0) (i : Fin (T.d + 1)) :
    (Z.w i).val x = (Z.w 0).val x * (P.param x) ^ (i : ℕ) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    apply mul_left_cancel₀ hx
    rw [Z.step, ih, Fin.val_succ, pow_succ, Fin.val_castSucc, Pencil.param]
    field_simp

/-- Expansion of a polynomial in the sections of the chain. -/
private def expand : degreeLT k (T.d + 1) →ₗ[k] T.V where
  toFun p := ∑ i : Fin (T.d + 1), p.val.coeff i • Z.w i
  map_add' p q := by simp only [Submodule.coe_add, coeff_add, add_smul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Submodule.coe_smul_of_tower, AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply,
      Finset.smul_sum, smul_smul, smul_eq_mul]

/-- At any point, the expansion of a polynomial of degree at most `T.d` is the sum of the chain
values weighted by the polynomial coefficients. -/
private theorem expand_apply (p : degreeLT k (T.d + 1)) (x : α) :
    (Z.expand p).val x = ∑ i : Fin (T.d + 1), p.val.coeff i * (Z.w i).val x := by
  change (∑ i : Fin (T.d + 1), p.val.coeff i • Z.w i : T.V).val x = _
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul]

/-- A polynomial of degree less than `T.d + 1` has natural degree at most `T.d`, including the
zero polynomial. -/
private theorem bound (p : degreeLT k (T.d + 1)) : p.val.natDegree ≤ T.d := by
  by_cases h : p.val = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property))

/-- If the chain values at a point are its initial value times the successive powers of `t`, the
expansion of a polynomial of degree at most `T.d` has value equal to the initial value times its
evaluation at `t`. -/
private theorem formula (p : degreeLT k (T.d + 1)) (x : α) (t : k)
    (h : ∀ i, (Z.w i).val x = (Z.w 0).val x * t ^ (i : ℕ)) :
    (Z.expand p).val x = (Z.w 0).val x * p.val.eval t := by
  rw [Z.expand_apply, eval_eq_sum_range' (Nat.lt_succ_of_le (bound p)),
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, mul_left_comm]

variable [Infinite α]

private theorem head_ne : (Z.w 0).val ≠ 0 := by
  intro h0
  apply Z.ne
  funext i
  apply Subtype.ext
  by_contra hi
  have he : ∀ᶠ x in cofinite, (Z.w i).val x ≠ 0 := by
    simpa only [eventually_cofinite, not_not] using T.zeros _ (Z.w i).property hi
  obtain ⟨x, hx, hi⟩ := (P.eventually_a.and he).exists
  exact hi (by rw [Z.value x hx, h0, Pi.zero_apply, zero_mul])

/-- On an infinite point set, expansion along a chain gives a bijection from polynomials of
degree at most `T.d` to the sections of `T`. -/
private theorem expand_bijective : Function.Bijective Z.expand := by
  have : Module.Finite k (degreeLT k (T.d + 1)) :=
    Module.Finite.equiv (degreeLTEquiv k (T.d + 1)).symm
  have hd : finrank k (degreeLT k (T.d + 1)) = finrank k T.V := by
    rw [(degreeLTEquiv k _).finrank_eq, finrank_pi, Fintype.card_fin, T.dim]
  suffices hi : Function.Injective Z.expand from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro p h
  apply Subtype.ext
  by_contra hp
  have hz : ∀ᶠ x in cofinite, (Z.w 0).val x ≠ 0 := by
    simpa only [eventually_cofinite, not_not] using T.zeros _ (Z.w 0).property Z.head_ne
  obtain ⟨x, ⟨hx, hz⟩, he⟩ := ((P.eventually_a.and hz).and (P.eventually_poly hp)).exists
  exact mul_ne_zero hz he ((Z.formula p x _ (Z.value x hx)).symm.trans
    (congrArg (fun a : T.V ↦ a.val x) h))

/-- On an infinite point set, at least one term of the chain is nonzero at each point. -/
private theorem point_nonzero (x : α) : ∃ i, (Z.w i).val x ≠ 0 := by
  by_contra! h
  obtain ⟨v, hv, hv0⟩ := T.free x
  obtain ⟨p, hp⟩ := Z.expand_bijective.2 ⟨v, hv⟩
  apply hv0
  change (show T.V from ⟨v, hv⟩).val x = 0
  rw [← hp, Z.expand_apply]
  simp [h]

end Chain

end Series

/-! ### Simultaneous polynomial coordinates for linear systems of minimal product dimension -/

namespace Series

open Filter Polynomial

variable {k α : Type*} [Field k] {S T : Series k α} {P : S.Pencil} {m : ℕ}

namespace Chain

variable [Infinite α] (Z : Chain P S) (W : Chain P T)

private theorem cross (h : Good S T) (i : Fin S.d) (j : Fin T.d) (x : α) :
    (Z.w i.castSucc).val x * (W.w j.succ).val x =
      (Z.w i.succ).val x * (W.w j.castSucc).val x := by
  let f := (Z.w i.castSucc).val * (W.w j.succ).val - (Z.w i.succ).val * (W.w j.castSucc).val
  have hf : f ∈ S.V * T.V := (S.V * T.V : Submodule k (α → k)).sub_mem
    (Submodule.mul_mem_mul (Z.w _).property (W.w _).property)
    (Submodule.mul_mem_mul (Z.w _).property (W.w _).property)
  have he : f = 0 := by
    by_contra hn
    have hu : ∀ᶠ y in cofinite, f y ≠ 0 := by
      simpa only [eventually_cofinite, not_not] using h.zeros _ hf hn
    obtain ⟨y, hy, h0⟩ := (P.eventually_a.and hu).exists
    apply h0
    simp only [f, Pi.sub_apply, Pi.mul_apply]
    rw [Z.value y hy i.castSucc, W.value y hy j.succ, Z.value y hy i.succ, W.value y hy j.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  exact sub_eq_zero.mp (congrFun he x)

private def FiniteAt (x : α) (t : k) : Prop :=
  ∃ i : Fin S.d, (Z.w i.castSucc).val x ≠ 0 ∧ (Z.w i.succ).val x = t * (Z.w i.castSucc).val x

private def AtInfinity (x : α) : Prop := ∀ i : Fin S.d, (Z.w i.castSucc).val x = 0

omit [Infinite α] in
private theorem dichotomy (x : α) : (∃ t, Z.FiniteAt x t) ∨ Z.AtInfinity x := by
  by_cases h : Z.AtInfinity x
  · exact Or.inr h
  unfold AtInfinity at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Or.inl ⟨_, i, hi, (div_mul_cancel₀ _ hi).symm⟩

private theorem finite_value (h : Good S T) {x : α} {t : k} (hx : Z.FiniteAt x t) :
    (W.w 0).val x ≠ 0 ∧ ∀ j, (W.w j).val x = (W.w 0).val x * t ^ (j : ℕ) := by
  obtain ⟨i, hi, he⟩ := hx
  have hv : ∀ j, (W.w j).val x = (W.w 0).val x * t ^ (j : ℕ) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      apply mul_left_cancel₀ hi
      rw [Z.cross W h, he, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
  obtain ⟨j, hj⟩ := W.point_nonzero x
  exact ⟨fun h0 ↦ hj (by rw [hv, h0, zero_mul]), hv⟩

private theorem atInfinity_last {x : α} (hx : Z.AtInfinity x) : (Z.w (Fin.last S.d)).val x ≠ 0 := by
  obtain ⟨i, hi⟩ := Z.point_nonzero x
  induction i using Fin.lastCases with
  | last => exact hi
  | cast i => exact (hi (hx i)).elim

private theorem transfer (hd : 0 < S.d) (h : Good S T) {x : α} (hx : Z.AtInfinity x) :
    ∀ j : Fin T.d, (W.w j.castSucc).val x = 0 := by
  let i : Fin S.d := ⟨S.d - 1, by omega⟩
  have he : i.succ = Fin.last S.d := Fin.ext (Nat.sub_add_cancel hd)
  intro j
  have e := Z.cross W h i j x
  rw [hx i, zero_mul, he] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Z.atInfinity_last hx)

omit [Infinite α] in
private theorem formula_infty {x : α} (hx : ∀ j : Fin T.d, (W.w j.castSucc).val x = 0)
    (p : degreeLT k (T.d + 1)) : (W.expand p).val x =
      p.val.coeff T.d * (W.w (Fin.last T.d)).val x := by
  rw [W.expand_apply, Finset.sum_eq_single_of_mem (Fin.last T.d) (Finset.mem_univ _)]
  · rfl
  · intro i _ hi
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i => rw [hx i, mul_zero]

private theorem exists_at (hd : 0 < S.d) (h : Good S S) (t : k) : ∃ x, Z.FiniteAt x t := by
  let q : k[X] := (X - C t) ^ S.d
  have hq : q.natDegree = S.d := by
    rw [show q = _ from rfl, natDegree_pow, natDegree_X_sub_C, mul_one]
  let p : degreeLT k (S.d + 1) := ⟨q, mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (by rw [hq]; exact_mod_cast Nat.lt_succ_self S.d))⟩
  obtain ⟨x, hx⟩ := S.root hd _ (Z.expand p).property
  rcases Z.dichotomy x with ⟨u, hu⟩ | hi
  · obtain ⟨h0, hv⟩ := Z.finite_value Z h hu
    rw [Z.formula p x u hv] at hx
    have e : (u - t) ^ S.d = 0 := by
      simpa only [p, q, eval_pow, eval_sub, eval_X, eval_C] using
        (mul_eq_zero.mp hx).resolve_left h0
    exact ⟨x, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero e)) ▸ hu⟩
  · rw [Z.formula_infty hi p] at hx
    have he : q.coeff S.d = 0 := (mul_eq_zero.mp hx).resolve_right (Z.atInfinity_last hi)
    rw [← hq, coeff_natDegree, leadingCoeff_eq_zero] at he
    rw [he, natDegree_zero] at hq
    omega

private theorem exists_atInfinity (hd : 0 < S.d) (h : Good S S) : ∃ x, Z.AtInfinity x := by
  obtain ⟨x, hx⟩ := S.root hd _ (Z.w 0).property
  rcases Z.dichotomy x with ⟨t, ht⟩ | hi
  · exact ((Z.finite_value Z h ht).1 hx).elim
  · exact ⟨x, hi⟩

end Chain

variable [IsAlgClosed k] [Infinite α]

/-- Over an algebraically closed field, a positive-degree series `S` on an infinite set with
`Good S S` admits one parametrization for all series `T` with `Good S T`. Each basepoint-free
tuple in `T` has primitive polynomial coordinates of degree `T.d` up to a nonzero scalar at each
parameter. -/
private theorem simultaneous (hd : 0 < S.d) (h : Good S S) :
    ∃ p : k → α, ∀ T, Good S T → ∀ (m : ℕ) (s : Fin m → T.V),
      (∀ x, ∃ i, (s i).val x ≠ 0) →
      ∃ u : Fin m → k[X], Primitive u T.d ∧ ∀ t, ∃ c : k, c ≠ 0 ∧
        ∀ i, (s i).val (p t) = c * (u i).eval t := by
  obtain ⟨P⟩ := exists_pencil hd
  obtain ⟨Z⟩ := exists_chain P h
  choose p hp using Z.exists_at hd h
  refine ⟨p, fun T hT m s hs ↦ ?_⟩
  obtain ⟨W⟩ := exists_chain P hT
  choose u hu using fun i ↦ W.expand_bijective.2 (s i)
  have hv : ∀ t, ∃ c : k, c ≠ 0 ∧ ∀ i, (s i).val (p t) = c * (u i).val.eval t := by
    intro t
    obtain ⟨h0, he⟩ := Z.finite_value W hT (hp t)
    exact ⟨_, h0, fun i ↦ by rw [← hu, W.formula (u i) _ _ he]⟩
  refine ⟨fun i ↦ (u i).val, ⟨exists_sum_mul_eq_one _ ?_, fun i ↦ Chain.bound (u i), ?_⟩, hv⟩
  · intro t
    obtain ⟨c, -, hc⟩ := hv t
    obtain ⟨i, hi⟩ := hs (p t)
    exact ⟨i, fun he ↦ hi ((hc i).trans (by rw [he, mul_zero]))⟩
  · obtain ⟨x, hx⟩ := Z.exists_atInfinity hd h
    obtain ⟨i, hi⟩ := hs x
    rw [← hu, W.formula_infty (Z.transfer W hd hT hx)] at hi
    have hc := left_ne_zero_of_mul hi
    refine ⟨i, fun he ↦ hc ?_, le_antisymm (Chain.bound (u i)) (le_natDegree_of_ne_zero hc)⟩
    simp [he]

end Series

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalCoordinates

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCoordinates

open LineBundleSections CurveDegrees RationalCoordinates

/-! ### Complete linear series on a curve of arithmetic genus zero -/

namespace Frames

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules CoherentCurveLinearSeries CurveCohomologyCalculus

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y]
  (f : Y ⟶ Spec (.of k)) [IsProperCurve f] {M N : Y.Modules}

private theorem values_injective (F : Frames M) (hM : IsLineBundle M) :
    Function.Injective (F.values f) := by
  rw [injective_iff_map_eq_zero]
  intro s h
  by_contra hs
  have := infinite_closedPoints_of_isProperCurve f
  obtain ⟨x, hx⟩ := (F.finite_zeros f hM s hs).exists_notMem
  exact hx (congrFun h x)

/-- At each closed point some global section has nonzero value in the chosen frame. -/
private def Free (F : Frames M) : Prop := ∀ x, ∃ s : Γ(M, ⊤), F.values f s x ≠ 0

private theorem Free.exists_ne {F : Frames M} (h : F.Free f) : ∃ s : Γ(M, ⊤), s ≠ 0 := by
  have := infinite_closedPoints_of_isProperCurve f
  obtain ⟨s, hs⟩ := h (Classical.arbitrary _)
  refine ⟨s, fun he ↦ hs ?_⟩
  subst s
  exact congrFun (map_zero (F.values f)) _

omit [IsIntegral Y] in
private theorem Free.tensor {F : Frames M} {G : Frames N} (h : F.Free f) (h' : G.Free f) :
    (F.tensor G).Free f := by
  intro x
  obtain ⟨s, hs⟩ := h x
  obtain ⟨t, ht⟩ := h' x
  refine ⟨tensorSections s t, ?_⟩
  rw [values_tensor]
  exact mul_ne_zero hs ht

variable [HasConstantGlobalSections f] (hg : genus f = 0)

omit [IsAlgClosed k] [IsIntegral Y] [IsProperCurve f] in
private theorem euler_one (h : finrank k (cohomology f (structureModule Y) 1) = 0) :
    finrankEuler01 f (structureModule Y) = 1 := by
  rw [finrankEuler01, h, finrank_cohomology_zero_structureModule]
  norm_num

include hg in
private theorem count (F : Frames M) (hM : IsLineBundle M) (h : F.Free f) :
    Module.Finite k (LinearMap.range (F.values f)) ∧
    (finrank k (LinearMap.range (F.values f)) : ℤ) = finrankEuler01 f M ∧
    1 ≤ finrankEuler01 f M := by
  obtain ⟨s, hs⟩ := h.exists_ne f
  have hle := euler_le_of_section f hM hs
  have := (finite_cohomology_zero_iff f M).mp (hasFiniteCohomology_of_isLineBundle f hM).1
  rw [euler_one f hg] at hle
  refine ⟨Module.Finite.range _, ?_, hle⟩
  have h0 : finrank k (cohomology f M 1) = 0 :=
    Nat.eq_zero_of_le_zero ((finrank_cohomology_one_le_of_section f hM hs).trans_eq hg)
  rw [LinearMap.finrank_range_of_inj (F.values_injective f hM), finrankEuler01, h0,
    finrank_cohomology_zero, Nat.cast_zero, sub_zero]

include hg in
private theorem exists_root (F : Frames M) (hM : IsLineBundle M) (hd : 1 < finrankEuler01 f M)
    (s : Γ(M, ⊤)) : ∃ x, F.values f s x = 0 := by
  by_contra! h
  have := infinite_closedPoints_of_isProperCurve f
  have hs : s ≠ 0 := by
    rintro rfl
    exact h (Classical.arbitrary _) (congrFun (map_zero (F.values f)) _)
  have hnone : ∀ x ∈ zeroSet s, x ∉ (⊤ : Y.Opens) := fun x hx _ ↦
    (F.values_ne f s ⟨x, isClosed_of_mem_zeroSet f hM hs hx⟩).mp (h _) hx
  have hL := isLineBundle_structureModule Y
  let Q := cokernel (mulSection (structureModule Y) s)
  have hzero : ∀ q : (sectionsFunctor f).obj Q, q = 0 := fun q ↦
    cokernel_section_eq_zero hL s ⊤ hnone q
  have : Subsingleton ((sectionsFunctor f).obj Q) :=
    ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  have e : structureModule Y ⊗ M ≅ M := λ_ M
  have he := euler_tensor f hL hM hs
  rw [finrankEuler01_eq_of_iso f e, euler_one f hg,
    show finrank k ((sectionsFunctor f).obj Q) = 0 from
      Module.finrank_eq_zero_of_subsingleton k _] at he
  omega

/-- The complete series of a basepoint-free line bundle in chosen frames on an integral proper
genus-zero curve with constant global functions over an algebraically closed field. -/
private def series (hg : genus f = 0) (F : Frames M) (hM : IsLineBundle M) (h : F.Free f) :
    Series k (closedPoints Y) where
  V := LinearMap.range (F.values f)
  finite := by exact (F.count f hg hM h).1
  d := (degree f M hM).toNat
  dim := by
    obtain ⟨-, h1, h2⟩ := F.count f hg hM h
    rw [degree_eq_finrankEuler01_sub, euler_one f hg]
    omega
  free x := by
    obtain ⟨s, hs⟩ := h x
    exact ⟨_, ⟨s, rfl⟩, hs⟩
  zeros := by
    rintro _ ⟨s, rfl⟩ hs
    exact F.finite_zeros f hM s (fun he ↦ hs ((congrArg (F.values f) he).trans (map_zero _)))
  root := by
    rintro hd _ ⟨s, rfl⟩
    rw [degree_eq_finrankEuler01_sub, euler_one f hg] at hd
    exact F.exists_root f hg hM (by omega) s

include hg in
/-- On an integral proper genus-zero curve with constant global functions over an algebraically
closed field, a basepoint-free line bundle has the same degree as its evaluated complete
series. -/
private theorem series_degree (F : Frames M) (hM : IsLineBundle M) (h : F.Free f) :
    degree f M hM = (F.series f hg hM h).d := by
  change _ = ((degree f M hM).toNat : ℤ)
  have := (F.count f hg hM h).2.2
  rw [degree_eq_finrankEuler01_sub, euler_one f hg]
  omega

include hg in
/-- On an integral proper genus-zero curve with constant global functions over an algebraically
closed field, the complete series of two basepoint-free line bundles satisfy the dimension
and finite-zero conditions of `Series.Good`. -/
private theorem good (F : Frames M) (G : Frames N) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (h : F.Free f) (h' : G.Free f) :
    Series.Good (F.series f hg hM h) (G.series f hg hN h') := by
  have hMN : IsLineBundle (M ⊗ N) := hM.tensor hN
  let S := F.series f hg hM h
  let T := G.series f hg hN h'
  let R := (F.tensor G).series f hg hMN (h.tensor f h')
  have hle : S.V * T.V ≤ R.V := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨tensorSections s t, F.values_tensor f G s t⟩
  refine ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _),
    (Submodule.finrank_mono hle).trans ?_, fun a ha ↦ R.zeros _ (hle ha)⟩
  have he := euler_add f hM hN
  rw [euler_one f hg] at he
  have hm := F.series_degree f hg hM h
  have hn := G.series_degree f hg hN h'
  have hmn := (F.tensor G).series_degree f hg hMN (h.tensor f h')
  rw [degree_eq_finrankEuler01_sub, euler_one f hg] at hm hn hmn
  rw [R.dim]
  change (F.series f hg hM h).d + (G.series f hg hN h').d + 1 ≥
    ((F.tensor G).series f hg hMN (h.tensor f h')).d + 1
  omega

end Frames

/-! ### Projective coordinates of genus zero curves -/

namespace System

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open CoherentCurveLinearSeries ProjectiveLineSystems NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))} (C : Curve X)
  {L M : LineBundle X.left}

private theorem free_pull (S : System (X := X) L) : (frames C L).Free C.source.hom := by
  intro x
  obtain ⟨i, hi⟩ := S.free (C.map.left x.val)
  exact ⟨_, ev_ne C hi⟩

variable (hg : genus C.source.hom = 0)

private def series (S : System (X := X) L) : Series k (closedPoints C.source.left) :=
  (frames C L).series C.source.hom hg (L.2.pullback _) (S.free_pull C)

private theorem degree (S : System (X := X) L) : curveDegrees C L = (S.series C hg).d := by
  have e := (frames C L).series_degree C.source.hom hg (L.2.pullback _) (S.free_pull C)
  rw [curveDegrees, e, Int.cast_natCast]
  rfl

private theorem good (S : System (X := X) L) (T : System (X := X) M) :
    Series.Good (S.series C hg) (T.series C hg) :=
  (frames C L).good C.source.hom hg (frames C M) (L.2.pullback _) (M.2.pullback _)
    (S.free_pull C) (T.free_pull C)

private def component (S : System (X := X) L) (i : Fin S.size) : (S.series C hg).V :=
  ⟨ev C L (S.s i), pullSection C.map.left (S.s i), rfl⟩

private theorem component_free (S : System (X := X) L) (x : closedPoints C.source.left) :
    ∃ i, (S.component C hg i).val x ≠ 0 := by
  obtain ⟨i, hi⟩ := S.free (C.map.left x.val)
  exact ⟨i, ev_ne C hi⟩

end System

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.ProjectiveCoordinates

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalCoordinates

open ProjectiveCoordinates PolynomialTuples

section

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open CoherentCurveLinearSeries ProjectiveLineSystems NumericalCurveCones

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (.of k))} (C : Curve X)
  {L M : LineBundle X.left}

/- Let `C` be an integral proper curve of arithmetic genus zero over an algebraically closed field,
with a morphism to `X`. One parametrization of `C` gives the coordinates of every finite
basepoint-free system on `X` as polynomials without common zero, whose largest degree is the degree
of the line bundle on `C`. -/
theorem rational_coordinates (hg : genus C.source.hom = 0) : Parametrized C := by
  have := infinite_closedPoints_of_isProperCurve C.source.hom
  by_cases h : ∃ L : LineBundle X.left, ∃ S : System (X := X) L, 0 < (S.series C hg).d
  · obtain ⟨L, S, hs⟩ := h
    obtain ⟨p, hp⟩ := Series.simultaneous hs (S.good C hg S)
    refine ⟨fun t ↦ (p t).val, fun M T ↦ ?_⟩
    obtain ⟨u, hu, h⟩ := hp _ (S.good C hg T) T.size (T.component C hg) (T.component_free C hg)
    refine ⟨_, u, T.degree C hg, hu, fun t ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := h t
    exact T.evaluates C (p t) _ (c := c) hc
  · let x := Classical.arbitrary (closedPoints C.source.left)
    refine ⟨fun _ ↦ x.val, fun L S ↦ ?_⟩
    let u := fun i ↦ Polynomial.C (System.ev C L (S.s i) x)
    obtain ⟨i, hi⟩ := S.free (C.map.left x.val)
    have he := System.ev_ne C hi
    refine ⟨0, u, ?_, ⟨exists_sum_mul_eq_one u ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · rw [S.degree C hg, Nat.eq_zero_of_not_pos (fun hs ↦ h ⟨L, S, hs⟩)]
    · exact fun t ↦ ⟨i, by simpa only [u, Polynomial.eval_C] using he⟩
    · simp [u]
    · exact ⟨i, by simpa only [u, ne_eq, Polynomial.C_eq_zero] using he, Polynomial.natDegree_C _⟩
    · exact S.evaluates C x _ (c := 1) fun i ↦ by rw [one_mul, Polynomial.eval_C]

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.RationalCoordinates
