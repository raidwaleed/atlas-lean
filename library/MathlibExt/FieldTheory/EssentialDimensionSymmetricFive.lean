/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.EssentialDimensionSymmetricLowerBound
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Essential dimension of the symmetric group on five letters

Deleting one root at a time gives five unordered quadruples. Their projective invariants are
permuted with the roots, but depend only on two cross-ratios. Interpolation recovers the roots
from the invariants over the coefficient field of the generic quintic.
-/

namespace MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric IntermediateField Polynomial

private abbrev K := rootsField 5
private noncomputable abbrev B := generalBaseField 5
private noncomputable abbrev x := root 5

private theorem coe_mem_base {a : K} (h : ∀ σ : K ≃ₐ[B] K, σ a = a) : a ∈ B := by
  have hne : generalPolynomial 5 ≠ 0 := fun he =>
    (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (x i))
      (by simpa [he] using (map_generalPolynomial 5).symm)
  have : (generalPolynomial 5).IsSplittingField B K := by
    rw [isSplittingField_iff_intermediateField, map_generalPolynomial]
    refine ⟨Splits.prod fun _ _ => Splits.X_sub_C _, restrictScalars_injective ℂ ?_⟩
    have hr : (generalPolynomial 5).rootSet K = {a : K | aeval a (generalPolynomial 5) = 0} := by
      ext
      simp [mem_rootSet, hne]
    rw [hr, restrictScalars_top, restrictScalars_adjoin_generalPolynomial]
  have := IsSplittingField.finiteDimensional K (generalPolynomial 5)
  have : IsGalois B K := by
    apply IsGalois.of_separable_splitting_field (p := generalPolynomial 5)
    rw [← separable_map (algebraMap B K), map_generalPolynomial]
    exact separable_prod_roots 5
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := B) a).2 h)
  exact hz ▸ z.property

private lemma permutes_roots (σ : K ≃ₐ[B] K) : ∃ p : Equiv.Perm (Fin 5),
    ∀ i, σ (x i) = x (p i) := by
  classical
  have permutes (i : Fin 5) : ∃ j, σ (x i) = x j := by
    have hz : aeval (σ (x i)) (generalPolynomial 5) = 0 := by
      rw [Polynomial.aeval_algHom_apply, root_mem_generalPolynomial_roots, map_zero]
    simpa [aeval_def, eval₂_eq_eval_map, map_generalPolynomial, eval_prod,
      Finset.prod_eq_zero_iff, sub_eq_zero] using hz
  choose p hp using permutes
  have hi : Function.Injective p := fun i j hij =>
    root_injective 5 (σ.injective ((hp i).trans ((congrArg x hij).trans (hp j).symm)))
  exact ⟨Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hi), hp⟩

/-- The denominator of the projective change of coordinates `u`, at the root `x i`. -/
private noncomputable def den (i : Fin 5) : K :=
  (x i - x 0) * (x 1 - x 2) + (x i - x 2) * (x 1 - x 0)

/-- The projective change of coordinates on the line that sends the first three labelled roots
to 0, 1/2 and 1. The two remaining affine coordinates generate the parameter field. -/
private noncomputable def u (i : Fin 5) : K := (x i - x 0) * (x 1 - x 2) / den i

private noncomputable abbrev E := adjoin ℂ (Set.range ![u 3, u 4])

private lemma root_sub_ne {i j : Fin 5} (h : i ≠ j) : x i - x j ≠ 0 :=
  sub_ne_zero.mpr ((root_injective 5).ne h)

/-- For every index `i`, the denominator `den i` is nonzero: as a polynomial in the roots it does
not vanish at the point (0, 1, 3, 4, 5). -/
private lemma den_ne (i : Fin 5) : den i ≠ 0 := by
  intro h
  have hp : (.X i - .X 0) * (.X 1 - .X 2) + (.X i - .X 2) * (.X 1 - .X 0) =
      (0 : MvPolynomial (Fin 5) ℂ) :=
    IsFractionRing.injective _ K (by simpa [den, x, root] using h)
  have := congrArg (MvPolynomial.eval ![0, 1, 3, 4, 5]) hp
  fin_cases i <;> norm_num at this

private lemma u_mem (i : Fin 5) : u i ∈ E := by
  fin_cases i
  · simp [u]
  · have h : u 1 = 2⁻¹ := by
      have := root_sub_ne (show (1 : Fin 5) ≠ 0 by decide)
      have := root_sub_ne (show (1 : Fin 5) ≠ 2 by decide)
      simp only [u, den]
      field_simp
      norm_num
    exact h ▸ inv_mem (ofNat_mem E 2)
  · have h : u 2 = 1 := by simpa [u, den] using div_self (den_ne 2)
    exact h ▸ E.one_mem
  · exact subset_adjoin ℂ _ (Set.mem_range_self (f := ![u 3, u 4]) 0)
  · exact subset_adjoin ℂ _ (Set.mem_range_self (f := ![u 3, u 4]) 1)

/-- The common factor in the differences of the coordinates `u i`; see `u_sub`. -/
private noncomputable def weight : K := (x 0 - x 2) * (x 1 - x 0) * (x 1 - x 2)

/-- For all indices `i` and `j`, the change of coordinates multiplies the difference `x i - x j`
by `weight / (den i * den j)`. -/
private lemma u_sub (i j : Fin 5) : u i - u j = (x i - x j) * (weight / (den i * den j)) := by
  unfold u
  field_simp [den_ne]
  unfold den weight
  ring

-- The three pairings of four points satisfy A - B + C = 0. The numerator below
-- is symmetric in their squares, and the denominator gives the same projective weight.
private def invNum {F : Type*} [CommRing F] (f : Fin 4 → F) : F :=
  (((f 0 - f 1) * (f 2 - f 3)) ^ 2 + ((f 0 - f 2) * (f 1 - f 3)) ^ 2 +
    ((f 0 - f 3) * (f 1 - f 2)) ^ 2) ^ 3

private def invDen {F : Type*} [CommRing F] (f : Fin 4 → F) : F :=
  (((f 0 - f 1) * (f 2 - f 3)) * ((f 0 - f 2) * (f 1 - f 3)) * ((f 0 - f 3) * (f 1 - f 2))) ^ 2

private def quadInv {F : Type*} [Field F] (f : Fin 4 → F) : F := invNum f / invDen f

private lemma quadInv_perm {F : Type*} [Field F] (f : Fin 4 → F) (p : Equiv.Perm (Fin 4)) :
    quadInv (f ∘ p) = quadInv f := by
  induction p using Equiv.Perm.swap_induction_on generalizing f with
  | one => rfl
  | swap_mul p i j hij ih =>
    change quadInv ((f ∘ Equiv.swap i j) ∘ p) = _
    rw [ih]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      unfold quadInv invNum invDen
      congr 1 <;> norm_num [Function.comp_def, Equiv.swap_apply_def] <;> ring

private noncomputable def label (i : Fin 5) : K := quadInv (x ∘ i.succAbove)

/-- For every index `i`, the invariant `label i` lies in `E`: it is unchanged when the roots are
replaced by their coordinates `u`, all of which lie in `E`. -/
private lemma label_mem (i : Fin 5) : label i ∈ E := by
  let k := weight ^ 2 / ∏ j, den (i.succAbove j)
  have hw : weight ≠ 0 := mul_ne_zero (mul_ne_zero (root_sub_ne (by decide))
    (root_sub_ne (by decide))) (root_sub_ne (by decide))
  have hk : k ^ 6 ≠ 0 := pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hw)
    (Finset.prod_ne_zero_iff.mpr fun j _ => den_ne _))
  have h : label i = quadInv (u ∘ i.succAbove) := by
    rw [label, quadInv, quadInv, ← mul_div_mul_right _ _ hk]
    congr 1 <;> simp only [invNum, invDen, Function.comp_apply, u_sub, k, Fin.prod_univ_four] <;>
      ring
  have hm (a b : Fin 4) := sub_mem (u_mem (i.succAbove a)) (u_mem (i.succAbove b))
  have hp (a b c d : Fin 4) := mul_mem (hm a b) (hm c d)
  rw [h]
  exact div_mem (pow_mem (add_mem (add_mem (pow_mem (hp _ _ _ _) _) (pow_mem (hp _ _ _ _) _))
    (pow_mem (hp _ _ _ _) _)) _) (pow_mem (mul_mem (mul_mem (hp _ _ _ _) (hp _ _ _ _))
      (hp _ _ _ _)) _)

private lemma label_map {σ : K ≃ₐ[B] K} {p : Equiv.Perm (Fin 5)} (hp : ∀ i, σ (x i) = x (p i))
    (i : Fin 5) : σ (label i) = label (p i) := by
  classical
  have reorder (j : Fin 4) : ∃ k : Fin 4, (p i).succAbove k = p (i.succAbove j) :=
    Fin.exists_succAbove_eq (p.injective.ne (Fin.succAbove_ne i j))
  choose q hq using reorder
  have hqi : Function.Injective q := fun j k hjk =>
    Fin.succAbove_right_injective (p.injective ((hq j).symm.trans
      ((congrArg (p i).succAbove hjk).trans (hq k))))
  let e := Equiv.ofBijective q ((Finite.injective_iff_bijective).mp hqi)
  calc
    σ (label i) = quadInv (fun k => x (p (i.succAbove k))) := by
      simp [label, quadInv, invNum, invDen, hp]
    _ = quadInv ((x ∘ (p i).succAbove) ∘ e) := by
      congr 1
      funext j
      exact congrArg x (hq j).symm
    _ = label (p i) := quadInv_perm _ e

private lemma label_injective : Function.Injective label := by
  classical
  let y : Fin 5 → ℤ := ![0, 1, 2, 5, 17]
  intro i j eq
  have hden (k : Fin 5) : invDen (x ∘ k.succAbove) ≠ 0 := by
    simp [invDen, sub_eq_zero, (root_injective 5).eq_iff]
  have he := (div_eq_div_iff (hden i) (hden j)).mp eq
  have hh : invNum (MvPolynomial.X ∘ i.succAbove) * invDen (MvPolynomial.X ∘ j.succAbove) =
      invNum (MvPolynomial.X ∘ j.succAbove) *
        invDen (MvPolynomial.X (R := ℂ) ∘ i.succAbove) := by
    apply IsFractionRing.injective _ K
    simpa [invNum, invDen, x, root] using he
  have hs := congrArg (MvPolynomial.eval fun k => (y k : ℂ)) hh
  simp only [invNum, invDen, Function.comp_apply, map_mul, map_pow, map_add, map_sub,
    MvPolynomial.eval_X] at hs
  let nn (k : Fin 5) := invNum (y ∘ k.succAbove)
  let dd (k : Fin 5) := invDen (y ∘ k.succAbove)
  have key : ∀ i j : Fin 5, nn i * dd j = nn j * dd i → i = j := by decide +kernel
  apply key i j
  dsimp only [nn, dd, invNum, invDen, Function.comp_apply]
  exact_mod_cast hs

private lemma invariant_poly_maps {f : K[X]} (hf : ∀ σ : K ≃ₐ[B] K, f.map σ = f) :
    ∀ k, f.coeff k ∈ B := by
  intro k
  apply coe_mem_base
  intro σ
  simpa using congrArg (fun p : K[X] => p.coeff k) (hf σ)

private noncomputable def interp : K[X] := Lagrange.interpolate Finset.univ label x
private lemma interp_fixed (σ : K ≃ₐ[B] K) : interp.map σ = interp := by
  obtain ⟨p, hp⟩ := permutes_roots σ
  apply Lagrange.eq_interpolate_of_eval_eq x label_injective.injOn
  · exact Polynomial.degree_map_le.trans_lt (Lagrange.degree_interpolate_lt x label_injective.injOn)
  · intro i _
    obtain ⟨j, rfl⟩ := p.surjective i
    rw [← label_map hp j]
    change (interp.map σ.toRingHom).eval (σ.toRingHom (label j)) = _
    rw [Polynomial.eval_map_apply, interp,
      Lagrange.eval_interpolate_at_node x label_injective.injOn (Finset.mem_univ j)]
    exact hp j

private noncomputable abbrev L := adjoin ℂ (Set.range label)
private lemma labels_generate : L ⊔ B = ⊤ := by
  apply top_unique
  rw [← adjoin_roots_eq_top 5]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  have hz : interp.eval (label i) = x i :=
    Lagrange.eval_interpolate_at_node x label_injective.injOn (Finset.mem_univ i)
  change x i ∈ _
  rw [← hz, Polynomial.eval_eq_sum]
  apply IntermediateField.sum_mem
  intro n _
  exact mul_mem ((show B ≤ L ⊔ B from le_sup_right) (invariant_poly_maps interp_fixed n))
    (pow_mem ((show L ≤ L ⊔ B from le_sup_left) (subset_adjoin ℂ _ (Set.mem_range_self i))) _)

private noncomputable def orbitPoly : K[X] := ∏ i : Fin 5, (X - C (label i))

private lemma orbitPoly_fixed (σ : K ≃ₐ[B] K) : orbitPoly.map σ = orbitPoly := by
  obtain ⟨p, hp⟩ := permutes_roots σ
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  change (∏ i : Fin 5, (X - C (σ (label i)))) = _
  simp_rw [label_map hp]
  exact Equiv.prod_comp p (fun i => X - C (label i))

private lemma orbitPoly_separable : orbitPoly.Separable := by
  classical
  rw [orbitPoly]
  exact separable_prod_X_sub_C_iff.mpr label_injective

private lemma five_upper : edSn 5 ≤ 2 := by
  classical
  let F := L ⊓ B
  have hL : L ≤ E := adjoin_le_iff.mpr <| Set.range_subset_iff.mpr label_mem
  have degE : Algebra.trdeg ℂ E ≤ 2 := by
    open scoped algebraAdjoinAdjoin in
      rw [← trdeg_add_eq ℂ (Algebra.adjoin ℂ (Set.range ![u 3, u 4])),
        trdeg_eq_zero (R := Algebra.adjoin ℂ (Set.range ![u 3, u 4])), add_zero,
        Algebra.adjoin_range_eq_range_aeval]
      let φ := MvPolynomial.aeval (R := ℂ) ![u 3, u 4]
      simpa [MvPolynomial.trdeg_of_isDomain] using
        trdeg_le_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hcoeff : ∀ k, orbitPoly.coeff k ∈ F := by
    let g (i : Fin 5) : L := ⟨label i, subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    have hmap : (∏ i : Fin 5, (X - C (g i))).map (algebraMap L K) = orbitPoly := by
      simp [g, orbitPoly, Polynomial.map_prod]
    intro k
    refine ⟨?_, invariant_poly_maps orbitPoly_fixed k⟩
    rw [← hmap, coeff_map]
    exact ((∏ i : Fin 5, (X - C (g i))).coeff k).property
  have hlift : orbitPoly ∈ Polynomial.lifts (algebraMap F K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun k => ⟨⟨_, hcoeff k⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  have hne : f ≠ 0 := fun h => (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (label i)))
    (by simpa [h, orbitPoly] using hf.symm)
  have hroot : {x : K | aeval x f = 0} = Set.range label := by
    ext x
    simp [aeval_def, eval₂_eq_eval_map, hf, orbitPoly, eval_prod, Finset.prod_eq_zero_iff,
      sub_eq_zero, eq_comm (a := x)]
  have hdescent : IsDescent 5 F L := by
    refine ⟨inf_le_right, inf_le_left, rfl, labels_generate, f, hne, ?_, ?_, ?_⟩
    · rw [hf]; exact Splits.prod fun _ _ => Splits.X_sub_C _
    · rw [hf]; exact orbitPoly_separable
    · rw [hroot, restrictScalars_adjoin_eq_sup, sup_eq_right.mpr (show F ≤ L from inf_le_left)]
  apply Nat.sInf_le
  refine ⟨F, L, hdescent, ?_⟩
  have hdeg := trdeg_le_of_injective (inclusion (show F ≤ E from inf_le_left.trans hL))
    (inclusion _).injective
  simpa [transDegNat] using Cardinal.toNat_le_toNat (hdeg.trans degE) (by simp)

/-- **Essential dimension of the symmetric group on five letters.** Write
$\operatorname{ed}(S_n)$ for the essential dimension of the symmetric group $S_n$ over
$\mathbb{C}$ in the general-polynomial sense: the least transcendence degree over $\mathbb{C}$
of a subfield $F_0$ of the coefficient field $\mathbb{C}(a_1, \dots, a_n)$ of the general
polynomial of degree $n$ over which that polynomial descends up to Tschirnhaus transformation.
Then $\operatorname{ed}(S_5) = 2$.

Source: Buhler--Reichstein (1997), exact value `ed_ℂ(S₅) = 2`: their
general bounds `⌊5/2⌋ ≤ ed_ℂ(S₅) ≤ 5 - 3` coincide at `2`. The classical
Bring--Jerrard form `X^5 + pX + q` is not the descent behind that upper
bound here: producing it already requires solving auxiliary equations
over an extension of the coefficient field, and normalizing further to
`X^5 + X + a` is again only a scaling over an extension, so neither form
witnesses a descent over the original field in the sense of this file
(in particular nothing here implies `edSn 5 ≤ 1`). -/
public theorem edSn_five_wanted : edSn 5 = 2 :=
  le_antisymm five_upper (buhlerReichsteinDuncanLowerBound_wanted 5)

end MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted
