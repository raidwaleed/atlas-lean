/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Combinatorics.Additive.PerfectCoverCoordinateOrders
public import MathlibExt.Combinatorics.Additive.PerfectCoverZModTwoPowerCount
public import MathlibExt.Combinatorics.Additive.PerfectCoverPrescribedOddCoordinates
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverErase
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverInit
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple
public import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsOrderTwo
public import MathlibExt.Combinatorics.Additive.PerfectCoverEvenTail
public import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Perfect subset-sum covers of abelian 2-groups (complete)

Proves the four remaining results from John Greene and Clayton Higgins, *Maximal Subset Sums
in a Group of Order a Power of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8:

* `count_zmod_two_pow_prod_recurrence` (Theorem 3): recurrence and polynomial formula for
  `count (ZMod (2 ^ m) × ZMod (2 ^ n))` with `m ≥ n ≥ 1` (and polynomial for all `n ≥ 0`).
* `count_elementary_prod_zmod_two_pow` (Theorem 4): elementary abelian cover count, recurrence,
  and polynomial formula for `count ((Fin m → ZMod 2) × ZMod (2 ^ n))`.
* `count_zmod_two_pow_prod_small_special` (Corollary 25): explicit closed formulas for
  `ZMod (2 ^ n) × ZMod 2` (`n ≥ 0`), `ZMod (2 ^ n) × ZMod 4` (`n ≥ 1`), and
  `ZMod (2 ^ n) × ZMod 8` (`n ≥ 2`).
* `count_elementary_two_three_prod_zmod` (Corollary 26): explicit closed formulas for
  `(Fin 2 → ZMod 2) × ZMod (2 ^ n)` and `(Fin 3 → ZMod 2) × ZMod (2 ^ n)` (`n ≥ 0`).
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open PerfectSubsetSumCover

/-! ### Common helpers: subset sums and discrete polynomial antiderivatives -/

/-- A finite indexed family `s` in an abelian group is a perfect `1`-cover exactly when its subset
sums run through the group once. Adapted from the private `perfect_iff_bijective` of
`MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple`. -/
private theorem isPerfectMCover_one_iff_bijective {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [DecidableEq G] (s : ι → G) :
    IsPerfectMCover 1 s ↔ Function.Bijective fun I : Finset ι => ∑ i ∈ I, s i := by
  rw [Function.bijective_iff_existsUnique]
  exact forall_congr' fun g => by
    rw [coverCount, Finset.card_eq_one, Finset.singleton_iff_unique_mem]
    simp

/-- In a group of order `2 ^ n` (`hG`), a finite set is a perfect cover exactly when it has `n`
elements and distinct subsets have distinct sums. -/
private theorem isPerfectCover_iff_card_and_inj {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G} :
    IsPerfectCover S ↔
      S.card = n ∧ Function.Injective (fun I : Finset S => ∑ i ∈ I, (i : G)) := by
  rw [IsPerfectCover, isPerfectMCover_one_iff_bijective,
    Fintype.bijective_iff_injective_and_card, Fintype.card_finset, Fintype.card_coe, hG,
    (Nat.pow_right_injective le_rfl).eq_iff, and_comm]

/-- A perfect cover `S` (`hS`) of a group of order `2 ^ n` (`hG`) has `n` elements. -/
private theorem card_of_isPerfectCover {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G} (hS : IsPerfectCover S) :
    S.card = n :=
  ((isPerfectCover_iff_card_and_inj hG).mp hS).1

/-- A perfect cover `S` (`hS`) does not contain `0`. -/
private theorem zero_notMem_of_isPerfectCover {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : IsPerfectCover S) : (0 : G) ∉ S := fun h =>
  Finset.singleton_ne_empty (⟨0, h⟩ : S)
    (((isPerfectMCover_one_iff_bijective _).mp hS).1 (by simp))

/-- Discrete antiderivative of a nonzero rational polynomial `R` (`hR`) with respect to the backward
difference, normalized to take the value `b` at `a`. -/
private theorem exists_poly_backward_diff {R : Polynomial ℚ} (hR : R ≠ 0) (a b : ℚ) :
    ∃ Q : Polynomial ℚ, Q.natDegree = R.natDegree + 1 ∧ Q.eval a = b ∧
      ∀ x, Q.eval x = Q.eval (x - 1) + R.eval x := by
  -- Remove the top coefficient of `R` with a multiple of `X ^ d`, by induction on a degree bound.
  have key : ∀ (d : ℕ) (R : Polynomial ℚ), (∀ N, d ≤ N → R.coeff N = 0) →
      ∃ Q : Polynomial ℚ, Q - Q.comp (Polynomial.X + Polynomial.C (-1)) = R ∧
        (∀ N, d < N → Q.coeff N = 0) ∧ Q.coeff d * d = R.coeff (d - 1) := by
    intro d
    induction d with
    | zero =>
      intro R hR
      exact ⟨0, by simp [Polynomial.leadingCoeff_eq_zero.mp (hR _ (Nat.zero_le _))], by simp,
        by simp [hR]⟩
    | succ d ih =>
      intro R hR
      let c : ℚ := R.coeff d / (d + 1)
      let P : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ (d + 1)
      have hc : c * (d + 1) = R.coeff d := div_mul_cancel₀ _ (by positivity)
      obtain ⟨Q, hQ, hQdeg, _⟩ := ih (R - (P - P.comp (Polynomial.X + Polynomial.C (-1))))
        fun N hN => by
          simp only [P, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X_add_C_pow]
          rcases hN.eq_or_lt with rfl | hN
          · simp [← hc]; ring
          · rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN'
            · simp [hR]
            · simp [hR N hN, hN'.ne', Nat.choose_eq_zero_of_lt hN']
      refine ⟨P + Q, ?_, fun N hN => ?_, ?_⟩
      · rw [Polynomial.add_comp, add_sub_add_comm, hQ]; ring
      · simp [P, hQdeg N (by omega), hN.ne']
      · simpa [P, hQdeg (d + 1) (Nat.lt_succ_self d)] using hc
  obtain ⟨Q, hQ, hQdeg, hQlead⟩ := key (R.natDegree + 1) R fun N hN =>
    Polynomial.coeff_eq_zero_of_natDegree_lt hN
  have hne : Q.coeff (R.natDegree + 1) ≠ 0 := fun h => by
    rw [h, zero_mul] at hQlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hR hQlead.symm
  refine ⟨Q + Polynomial.C (b - Q.eval a), ?_, by simp, fun x => ?_⟩
  · rw [Polynomial.natDegree_add_C]
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQdeg) hne
  · have h := congrArg (Polynomial.eval x) hQ
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, ← sub_eq_add_neg] at h ⊢
    linarith

/-! ### Part 1: Perfect covers meeting the kernel of a surjection -/

/-- For a homomorphism `φ : G →+ Q` of finite abelian groups with
`card G = card φ.ker * card Q` (`hG`), a family `s` in the kernel of `φ` indexed by a type `ι` with
`2 ^ card ι = card φ.ker` (`hι`) and a family `t` in `G`, the two families together are a perfect
`1`-cover of `G` exactly when `s` is one of the kernel and `φ ∘ t` is one of `Q`. The direction
from right to left is adapted from the private `injective_subsetSum_sumElim` of
`MathlibExt.Combinatorics.Additive.PerfectCoverPrescribedOddCoordinates`. -/
private theorem isPerfectMCover_sumElim_iff {G Q ι κ : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup G] [DecidableEq G] [Fintype G] [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    {φ : G →+ Q} (hG : Fintype.card G = Nat.card φ.ker * Fintype.card Q)
    (hι : 2 ^ Fintype.card ι = Nat.card φ.ker) (s : ι → φ.ker) (t : κ → G) :
    IsPerfectMCover 1 (Sum.elim (fun i => (s i : G)) t) ↔
      IsPerfectMCover 1 s ∧ IsPerfectMCover 1 fun j => φ (t j) := by
  classical
  have hsum (U : Finset (ι ⊕ κ)) : ∑ u ∈ U, Sum.elim (fun i => (s i : G)) t u =
      φ.ker.subtype (∑ i ∈ U.toLeft, s i) + ∑ j ∈ U.toRight, t j := by
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, map_sum]
    rfl
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := by simp
  rw [Nat.card_eq_fintype_card] at hG hι
  simp only [isPerfectMCover_one_iff_bijective, Fintype.bijective_iff_injective_and_card,
    Fintype.card_finset, hcard, pow_add, hι, hG, and_true, hsum,
    Nat.mul_right_inj Fintype.card_ne_zero]
  constructor
  · rintro ⟨hinj, hκ⟩
    have hs : Function.Injective fun I : Finset ι => ∑ i ∈ I, s i := fun I J h => by
      simpa only [Finset.toLeft_disjSum] using congrArg Finset.toLeft
        (hinj (a₁ := I.disjSum ∅) (a₂ := J.disjSum ∅)
          (by simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum] using
            congrArg (φ.ker.subtype · + ∑ j ∈ ∅, t j) h))
    refine ⟨hs, fun I J h => ?_, hκ⟩
    -- The difference of the two sums lies in the kernel, so it is a subset sum of `s`.
    obtain ⟨U, hU⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hs, by rw [Fintype.card_finset, hι]⟩).2
        ⟨∑ j ∈ I, t j - ∑ j ∈ J, t j, by simpa [AddMonoidHom.mem_ker, sub_eq_zero] using h⟩
    have hU' : φ.ker.subtype (∑ i ∈ U, s i) = ∑ j ∈ I, t j - ∑ j ∈ J, t j :=
      congrArg φ.ker.subtype hU
    simpa only [Finset.toRight_disjSum] using congrArg Finset.toRight
      (hinj (a₁ := (∅ : Finset ι).disjSum I) (a₂ := U.disjSum J)
        (by simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum, hU']; simp))
  · rintro ⟨hs, ht, hκ⟩
    refine ⟨fun U V h => ?_, hκ⟩
    have h0 (x : φ.ker) : φ (φ.ker.subtype x) = 0 := x.2
    have hR : U.toRight = V.toRight := ht (by
      simpa only [map_add, h0, Finset.sum_const_zero, zero_add, map_sum] using congrArg φ h)
    dsimp only at h
    rw [hR, add_left_inj] at h
    exact Finset.sumEquiv.injective (Prod.ext (hs (Subtype.ext h)) hR)

/-- The elements of a finite set `S` that satisfy `p`, counted as a subtype of `S`. -/
private theorem card_subtype_coe {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {x : S // p x} = (S.filter p).card := by
  classical
  rw [Fintype.card_subtype, Finset.univ_eq_attach, Finset.filter_attach, Finset.card_map,
    Finset.card_attach]

/-- If `p` holds on `O` (`hO`) and fails on `T` (`hT`), then it splits `O ∪ T` into `O` and `T`. -/
private theorem filter_union_eq {α : Type*} [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {O T : Finset α} (hO : ∀ x ∈ O, p x) (hT : ∀ x ∈ T, ¬ p x) :
    (O ∪ T).filter p = O ∧ (O ∪ T).filter (¬ p ·) = T := by
  constructor
  · rw [Finset.filter_union, Finset.filter_true_of_mem hO, Finset.filter_false_of_mem hT,
      Finset.union_empty]
  · rw [Finset.filter_union, Finset.filter_true_of_mem hT,
      Finset.filter_false_of_mem fun x hx => not_not.mpr (hO x hx), Finset.empty_union]

/-- A perfect `1`-cover `s` (`hs`) of an abelian group has a perfect cover as its image. Adapted
from the private `perfect_image` of
`MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple`. -/
private theorem isPerfectCover_image {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    {s : ι → G} (hs : IsPerfectMCover 1 s) : IsPerfectCover (Finset.univ.image s) := by
  have hinj : Function.Injective s := fun i j h => Finset.singleton_injective
    (((isPerfectMCover_one_iff_bijective s).mp hs).1 (by simpa using h))
  let e : ι ≃ Finset.univ.image s := (Equiv.ofInjective s hinj).trans
    (Equiv.subtypeEquivRight fun x => by simp)
  intro g
  rw [← coverCount_reindex e]
  exact hs g

/-- Let `φ : G →+ Q` be a surjection (`hφ`) of finite abelian groups of orders `2 ^ (m + k)` (`hG`)
and `2 ^ k` (`hQ`). Then the kernel of `φ` has order `2 ^ m`, a perfect cover of `G` has at most `m`
elements in it, and `2 ^ (m * k) * count Q * count φ.ker` perfect covers have exactly `m`. -/
private theorem card_perfectCover_filter_ker {G Q : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] [AddCommGroup Q] [DecidableEq Q] {φ : G →+ Q} (hφ : Function.Surjective φ)
    {m k : ℕ} (hG : Fintype.card G = 2 ^ (m + k)) (hQ : Nat.card Q = 2 ^ k) :
    Nat.card φ.ker = 2 ^ m ∧
    (∀ S : Finset G, IsPerfectCover S → (S.filter (φ · = 0)).card ≤ m) ∧
      Nat.card {S : Finset G // IsPerfectCover S ∧ (S.filter (φ · = 0)).card = m} =
        2 ^ (m * k) * count Q * count φ.ker := by
  classical
  have hK : Nat.card φ.ker = 2 ^ m := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv, hQ,
      Nat.card_eq_fintype_card (α := G), hG, pow_add, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
  have hK' : Fintype.card φ.ker = 2 ^ m := by rw [← Nat.card_eq_fintype_card, hK]
  have := Fintype.ofSurjective φ hφ
  rw [Nat.card_eq_fintype_card] at hQ
  have hGK : Fintype.card G = Nat.card φ.ker * Fintype.card Q := by rw [hG, hK, hQ, pow_add]
  -- The elements of `S` in the kernel, as a family in the kernel.
  let s (S : Finset G) (x : {x : S // φ x = 0}) : φ.ker := ⟨x.1.1, x.2⟩
  have hle (S : Finset G) (hS : IsPerfectCover S) : (S.filter (φ · = 0)).card ≤ m := by
    have hinj : Function.Injective fun I : Finset {x : S // φ x = 0} => ∑ x ∈ I, s S x := by
      intro I J h
      refine Finset.map_injective (Function.Embedding.subtype _)
        (((isPerfectMCover_one_iff_bijective _).mp hS).1 ?_)
      simpa [s] using congrArg φ.ker.subtype h
    have h := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_finset, hK', card_subtype_coe S (φ · = 0)] at h
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h
  refine ⟨hK, hle, ?_⟩
  -- A cover with `m` elements in the kernel is a cover of the kernel together with one preimage of
  -- each element of a cover of `Q`.
  let f (p : {A : Finset φ.ker // IsPerfectCover A} ×
      Σ B : {B : Finset Q // IsPerfectCover B}, ∀ b : B.1, {g : G // φ g = b}) : Finset G :=
    p.1.1.map (Function.Embedding.subtype _) ∪ Finset.univ.image fun b => (p.2.2 b).1
  have hfilt (p) : (f p).filter (φ · = 0) = p.1.1.map (Function.Embedding.subtype _) ∧
      (f p).filter (¬ φ · = 0) = Finset.univ.image fun b => (p.2.2 b).1 := by
    refine filter_union_eq (fun x hx => ?_) fun x hx h => ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
      exact zero_notMem_of_isPerfectCover p.2.1.2 (((p.2.2 b).2.symm.trans h) ▸ b.2)
  have hf (p) : IsPerfectCover (f p) ∧ ((f p).filter (φ · = 0)).card = m := by
    have hA := card_of_isPerfectCover hK' p.1.2
    refine ⟨?_, by rw [(hfilt p).1, Finset.card_map, hA]⟩
    have h := (isPerfectMCover_sumElim_iff hGK (by rw [Fintype.card_coe, hA, hK])
      (fun a : p.1.1 => (a : φ.ker)) fun b => (p.2.2 b).1).mpr
        ⟨p.1.2, (funext fun b => (p.2.2 b).2 : (fun b => φ (p.2.2 b).1) = fun b => b.1) ▸ p.2.1.2⟩
    convert isPerfectCover_image h using 1
    ext x
    simp [f]
  have hbij : Function.Bijective fun p => (⟨f p, hf p⟩ :
      {S : Finset G // IsPerfectCover S ∧ (S.filter (φ · = 0)).card = m}) := by
    constructor
    · rintro ⟨A, B, g⟩ ⟨A', B', g'⟩ h
      have hS : f ⟨A, B, g⟩ = f ⟨A', B', g'⟩ := congrArg Subtype.val h
      have h1 := (hfilt ⟨A, B, g⟩).1
      have h2 := (hfilt ⟨A, B, g⟩).2
      rw [hS, (hfilt ⟨A', B', g'⟩).1] at h1
      rw [hS, (hfilt ⟨A', B', g'⟩).2] at h2
      have himg (B : {B : Finset Q // IsPerfectCover B}) (g : ∀ b : B.1, {g : G // φ g = b}) :
          (Finset.univ.image fun b => (g b).1).image φ = B.1 := by
        ext b
        simp [(g _).2]
      obtain rfl : A = A' := (Subtype.ext (Finset.map_injective _ h1)).symm
      obtain rfl : B = B' := Subtype.ext (by rw [← himg B g, ← himg B' g', h2])
      obtain rfl : g = g' := by
        funext b
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (h2 ▸ Finset.mem_image_of_mem
          (fun b => (g' b).1) (Finset.mem_univ b))
        obtain rfl : c = b := Subtype.ext ((g c).2.symm.trans ((congrArg φ hc).trans (g' b).2))
        exact Subtype.ext hc
      rfl
    · rintro ⟨S, hS, hm⟩
      have h : IsPerfectMCover 1 (Sum.elim (fun x => (s S x : G))
          fun x : {x : S // ¬ φ x = 0} => (x.1.1)) := fun g => by
        rw [← hS g, ← coverCount_reindex (Equiv.sumCompl fun x : S => φ x = 0)]
        congr 1
        funext x
        cases x <;> rfl
      obtain ⟨hA, hB⟩ := (isPerfectMCover_sumElim_iff hGK
        (by rw [card_subtype_coe S (φ · = 0), hm, hK]) _ _).mp h
      have hex (b : Finset.univ.image fun x : {x : S // ¬ φ x = 0} => φ x.1.1) :
          ∃ g : {g : G // φ g = b}, g.1 ∈ S := by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp b.2
        exact ⟨⟨x.1.1, hx⟩, x.1.2⟩
      choose g hg using hex
      refine ⟨⟨⟨_, isPerfectCover_image hA⟩, ⟨_, isPerfectCover_image hB⟩, g⟩,
        Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.union_subset (fun x hx => ?_)
          (Finset.image_subset_iff.mpr fun b _ => hg b)) ?_)⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        exact x.1.2
      · rw [card_of_isPerfectCover hG hS, card_of_isPerfectCover hG (hf _).1]
  have hfiber (B : {B : Finset Q // IsPerfectCover B}) :
      Nat.card (∀ b : B.1, {g : G // φ g = b}) = 2 ^ (m * k) := by
    have h (b : B.1) : Nat.card {g : G // φ g = b} = 2 ^ m :=
      (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hφ b.1)).trans hK
    rw [Nat.card_pi, Finset.prod_congr rfl fun b _ => h b, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, card_of_isPerfectCover hQ B.2, pow_mul]
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod, Nat.card_sigma]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [count, count]
  ring

/-- If the kernel of a surjection `φ : G →+ Q` (`hφ`) of finite abelian groups of orders
`2 ^ (k + 1)` (`hG`) and `2 ^ k` (`hQ`) consists of `0` and `e` (`hker`), then
`2 ^ k * count Q` perfect covers of `G` contain `e`. -/
private theorem card_perfectCover_mem {G Q : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    [AddCommGroup Q] [DecidableEq Q] {φ : G →+ Q} (hφ : Function.Surjective φ) {k : ℕ}
    (hG : Fintype.card G = 2 ^ (k + 1)) (hQ : Nat.card Q = 2 ^ k) {e : G}
    (hker : ∀ x, φ x = 0 ↔ x = 0 ∨ x = e) :
    Nat.card {S : Finset G // IsPerfectCover S ∧ e ∈ S} = 2 ^ k * count Q := by
  classical
  obtain ⟨hK, -, h⟩ := card_perfectCover_filter_ker hφ (by rw [hG, add_comm]) hQ
  let g : φ.ker := ⟨e, (hker e).mpr (Or.inr rfl)⟩
  have hcount : count φ.ker = 1 := by
    refine ((count_congr (zmodAddEquivOfGenerator (g := g) (fun x => ?_) hK)).symm.trans
      (count_zmod_two_pow 1)).trans (by norm_num)
    rcases (hker x.1).mp x.2 with hx | hx
    · exact (show x = 0 from Subtype.ext hx) ▸ zero_mem _
    · exact (show x = g from Subtype.ext hx) ▸ AddSubgroup.mem_zmultiples g
  rw [hcount, one_mul, mul_one] at h
  rw [← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun S => and_congr_right fun hS => ?_)
  have hS0 := zero_notMem_of_isPerfectCover hS
  have hfilt : S.filter (φ · = 0) = S.filter (· = e) := Finset.filter_congr fun x hx => by
    simp [hker, show x ≠ 0 from fun h => hS0 (h ▸ hx)]
  rw [hfilt, Finset.filter_eq']
  split_ifs with h <;> simp [h]

/-! ### Part 2: Proof of `count_zmod_two_pow_prod_recurrence` (Theorem 3) -/

/-- The element of order two in `ZMod (2 ^ (k + 1))`. -/
private def halfElem (k : ℕ) : ZMod (2 ^ (k + 1)) := (2 ^ k : ℕ)

/-- The representative of `halfElem k` in `{0, …, 2 ^ (k + 1) - 1}` is `2 ^ k`. -/
private theorem val_halfElem (k : ℕ) : (halfElem k).val = 2 ^ k :=
  ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) k.lt_succ_self)

/-- Twice `halfElem k` is `0`. -/
private theorem two_nsmul_halfElem (k : ℕ) : (2 : ℕ) • halfElem k = 0 := by
  rw [halfElem, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (k + 1))), smul_eq_mul, ← Nat.cast_mul,
    ← pow_succ', ZMod.natCast_self]

/-- `halfElem k` is not `0`. -/
private theorem halfElem_ne_zero (k : ℕ) : halfElem k ≠ 0 := fun h => by
  simpa [val_halfElem] using congrArg ZMod.val h

/-- Reduction from `ZMod (2 ^ (k + 1))` to `ZMod (2 ^ k)`. -/
private def reduce (k : ℕ) : ZMod (2 ^ (k + 1)) →+ ZMod (2 ^ k) :=
  (ZMod.castHom (pow_dvd_pow 2 k.le_succ) (ZMod (2 ^ k))).toAddMonoidHom

/-- `reduce k` is surjective. -/
private theorem reduce_surjective (k : ℕ) : Function.Surjective (reduce k) :=
  ZMod.castHom_surjective (pow_dvd_pow 2 k.le_succ)

/-- `reduce k` sends `x` to its value modulo `2 ^ k`. -/
private theorem reduce_apply {k : ℕ} (x : ZMod (2 ^ (k + 1))) :
    reduce k x = (x.val : ZMod (2 ^ k)) :=
  ZMod.cast_eq_val x

/-- The kernel of `reduce k` consists of `0` and `halfElem k`. -/
private theorem reduce_eq_zero_iff {k : ℕ} (x : ZMod (2 ^ (k + 1))) :
    reduce k x = 0 ↔ x = 0 ∨ x = halfElem k := by
  have hx := x.val_lt
  rw [reduce_apply, ZMod.natCast_eq_zero_iff, ← (ZMod.val_injective _).eq_iff,
    ← (ZMod.val_injective _).eq_iff (b := halfElem k), ZMod.val_zero, val_halfElem]
  constructor
  · rintro ⟨q, hq⟩
    have hq2 : q < 2 := by
      by_contra hge
      have : 2 ^ k * 2 ≤ 2 ^ k * q := Nat.mul_le_mul_left _ (by omega)
      have := pow_succ 2 k
      omega
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [hq]
  · rintro (h | h) <;> simp [h]

/-- An element `x` of `ZMod (2 ^ (k + 1))` with `2 • x = 0` (`hx`) reduces to `0`. -/
private theorem reduce_eq_zero_of_two_nsmul {k : ℕ} {x : ZMod (2 ^ (k + 1))}
    (hx : (2 : ℕ) • x = 0) : reduce k x = 0 := by
  have h : ((2 * x.val : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by simpa [two_nsmul, two_mul] using hx
  rw [reduce_apply, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((pow_succ' 2 k).symm.dvd.trans ((ZMod.natCast_eq_zero_iff _ _).mp h))

/-- The product of the cyclic groups of orders `2 ^ m` and `2 ^ n`. -/
private abbrev TwoPowProd (m n : ℕ) : Type := ZMod (2 ^ m) × ZMod (2 ^ n)

/-- The recurrence for `count (ZMod (2 ^ (m + 1)) × ZMod (2 ^ (n + 1)))` when `n ≤ m` (`hnm`),
with the subtracted term on the left. The proof counts, over all perfect covers, how many of the
three elements of order two each contains: one or two. -/
private theorem count_zmod_two_pow_prod_recurrence_eq {m n : ℕ} (hnm : n ≤ m) :
    count (ZMod (2 ^ (m + 1)) × ZMod (2 ^ (n + 1))) +
        3 * 2 ^ (2 * m + 2 * n) * count (ZMod (2 ^ m) × ZMod (2 ^ n)) =
      2 ^ (m + n + 1) * (count (ZMod (2 ^ m) × ZMod (2 ^ (n + 1))) +
        2 * count (ZMod (2 ^ (m + 1)) × ZMod (2 ^ n))) := by
  classical
  let e1 : TwoPowProd (m + 1) (n + 1) := (halfElem m, 0)
  let e2 : TwoPowProd (m + 1) (n + 1) := (0, halfElem n)
  let e3 : TwoPowProd (m + 1) (n + 1) := (halfElem m, halfElem n)
  have hm0 := halfElem_ne_zero m
  have hn0 := halfElem_ne_zero n
  have hG : Fintype.card (TwoPowProd (m + 1) (n + 1)) = 2 ^ (m + n + 1 + 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]; congr 1; omega
  have hcard (a b : ℕ) : Nat.card (TwoPowProd a b) = 2 ^ (a + b) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]
  -- The covers containing `e1`, by reducing the first coordinate.
  have hE1 := card_perfectCover_mem (φ := (reduce m).prodMap (AddMonoidHom.id (ZMod (2 ^ (n + 1)))))
    ((reduce_surjective m).prodMap Function.surjective_id) hG
    ((hcard _ _).trans (by congr 1)) (e := e1)
    fun ⟨x, y⟩ => by simp [e1, reduce_eq_zero_iff, Prod.ext_iff]; tauto
  -- The covers containing `e2`, by reducing the second coordinate.
  have hE2 := card_perfectCover_mem (φ := (AddMonoidHom.id (ZMod (2 ^ (m + 1)))).prodMap (reduce n))
    (Function.surjective_id.prodMap (reduce_surjective n)) hG
    ((hcard _ _).trans (by congr 1; omega)) (e := e2)
    fun ⟨x, y⟩ => by simp [e2, reduce_eq_zero_iff, Prod.ext_iff]; tauto
  -- The covers containing `e3`, by a shear with `ψ (halfElem n) = halfElem m`.
  let ψ : ZMod (2 ^ (n + 1)) →+ ZMod (2 ^ (m + 1)) := ZMod.lift _
    ⟨zmultiplesHom _ ((2 ^ (m - n) : ℕ) : ZMod (2 ^ (m + 1))), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (m + 1))),
        smul_eq_mul, ← Nat.cast_mul, ← pow_add, show n + 1 + (m - n) = m + 1 by omega,
        ZMod.natCast_self]⟩
  have hψ : ψ (halfElem n) = halfElem m := by
    have h : halfElem n = ((2 ^ n : ℕ) : ℤ) := by simp [halfElem]
    rw [h, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (m + 1))), smul_eq_mul, ← Nat.cast_mul, ← pow_add,
      Nat.add_sub_cancel' hnm, halfElem]
  let φ₃ : TwoPowProd (m + 1) (n + 1) →+ TwoPowProd (m + 1) n :=
    (AddMonoidHom.fst _ _ - ψ.comp (AddMonoidHom.snd _ _)).prod
      ((reduce n).comp (AddMonoidHom.snd _ _))
  have hφ₃ (x : TwoPowProd (m + 1) (n + 1)) : φ₃ x = (x.1 - ψ x.2, reduce n x.2) := rfl
  have hE3 := card_perfectCover_mem (φ := φ₃)
    (fun ⟨x, y⟩ => by
      obtain ⟨y, rfl⟩ := reduce_surjective n y
      exact ⟨(x + ψ y, y), by simp [hφ₃]⟩) hG
    ((hcard _ _).trans (by congr 1; omega)) (e := e3)
    fun ⟨x, y⟩ => by
      simp only [e3, hφ₃, Prod.mk_eq_zero, reduce_eq_zero_iff, Prod.mk.injEq, sub_eq_zero]
      constructor
      · rintro ⟨rfl, rfl | rfl⟩
        · simp
        · simp [hψ]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hψ]
  -- The covers containing two of `e1`, `e2`, `e3`, by reducing both coordinates.
  let φ : TwoPowProd (m + 1) (n + 1) →+ TwoPowProd m n := (reduce m).prodMap (reduce n)
  have hφ (x : TwoPowProd (m + 1) (n + 1)) : φ x = 0 ↔ x = 0 ∨ x = e1 ∨ x = e2 ∨ x = e3 := by
    obtain ⟨x, y⟩ := x
    change (reduce m x, reduce n y) = 0 ↔ _
    simp only [e1, e2, e3, Prod.mk_eq_zero, reduce_eq_zero_iff, Prod.mk.injEq]
    tauto
  obtain ⟨hK, hle, hE⟩ := card_perfectCover_filter_ker (φ := φ) (m := 2)
    ((reduce_surjective m).prodMap (reduce_surjective n)) (hG.trans (by congr 1; omega)) (hcard _ _)
  have hcount : count φ.ker = 3 := by
    have h2 (x : φ.ker) : 2 • x = 0 := by
      refine Subtype.ext ?_
      obtain ⟨x, hx⟩ := x
      rcases (hφ x).mp hx with rfl | rfl | rfl | rfl
      exacts [nsmul_zero 2, Prod.ext (two_nsmul_halfElem m) (nsmul_zero 2),
        Prod.ext (nsmul_zero 2) (two_nsmul_halfElem n),
        Prod.ext (two_nsmul_halfElem m) (two_nsmul_halfElem n)]
    have : IsAddKleinFour φ.ker := ⟨hK, by
      refine (Nat.prime_two.eq_one_or_self_of_dvd _
        (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h2)).resolve_left fun h => ?_
      have := AddMonoid.exp_eq_one_iff.mp h
      rw [Nat.card_of_subsingleton (0 : φ.ker)] at hK
      norm_num at hK⟩
    obtain ⟨e⟩ := IsAddKleinFour.nonempty_addEquiv (G₁ := φ.ker) (G₂ := ZMod 2 × ZMod 2)
    rw [count_congr e, count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  -- A perfect cover contains one or two of `e1`, `e2`, `e3`.
  have hkey (S : Finset (TwoPowProd (m + 1) (n + 1))) (hS : IsPerfectCover S) :
      (if e1 ∈ S then 1 else 0) + (if e2 ∈ S then 1 else 0) + (if e3 ∈ S then 1 else 0) =
        1 + if (S.filter (φ · = 0)).card = 2 then 1 else 0 := by
    have hfilt : S.filter (φ · = 0) = ({e1, e2, e3} : Finset _).filter (· ∈ S) := by
      ext x
      have := zero_notMem_of_isPerfectCover hS
      simp only [Finset.mem_filter, hφ, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | h⟩
        · exact (this hx).elim
        · exact ⟨h, hx⟩
      · exact fun ⟨h, hx⟩ => ⟨hx, Or.inr h⟩
    have hsum : (S.filter (φ · = 0)).card = (if e1 ∈ S then 1 else 0) +
        ((if e2 ∈ S then 1 else 0) + (if e3 ∈ S then 1 else 0)) := by
      rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_insert (by simp [e1, e2, e3, hm0, hn0.symm]),
        Finset.sum_pair (by simp [e2, e3, hm0.symm])]
    have hpos : 0 < (S.filter (φ · = 0)).card := by
      obtain ⟨x, hxS, hx⟩ := exists_addOrderOf_eq_two_of_isPerfectCover (by omega) hS
      have h2x : (2 : ℕ) • x = 0 := by simpa [hx] using addOrderOf_nsmul_eq_zero x
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, Prod.ext
        (reduce_eq_zero_of_two_nsmul (congrArg Prod.fst h2x))
        (reduce_eq_zero_of_two_nsmul (congrArg Prod.snd h2x))⟩⟩
    have := hle S hS
    rw [add_assoc, ← hsum]
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl fun S (hS : S ∈ Finset.univ.filter IsPerfectCover) =>
    hkey S (Finset.mem_filter.mp hS).2
  have hnat (p : Finset (TwoPowProd (m + 1) (n + 1)) → Prop) [DecidablePred p] :
      ∑ S ∈ Finset.univ.filter IsPerfectCover, (if p S then 1 else 0) =
        Nat.card {S // IsPerfectCover S ∧ p S} := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_filter,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU : (Finset.univ.filter fun S : Finset (TwoPowProd (m + 1) (n + 1)) =>
      IsPerfectCover S).card = count (TwoPowProd (m + 1) (n + 1)) := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_add_distrib, hnat, hE1, hE2, hE3, hE, hcount, Finset.sum_const, smul_eq_mul,
    mul_one, hU] at hsum
  rw [show 2 * m + 2 * n = 2 * (m + n) by ring]
  linarith

/-- The number of perfect covers of `ZMod (2 ^ m) × ZMod (2 ^ n)`, as a rational number. -/
private noncomputable def cyclicCount (m n : ℕ) : ℚ := count (ZMod (2 ^ m) × ZMod (2 ^ n))

/-- `cyclicCount` is symmetric. -/
private theorem cyclicCount_comm (m n : ℕ) : cyclicCount m n = cyclicCount n m := by
  rw [cyclicCount, count_congr AddEquiv.prodComm, cyclicCount]

/-- `cyclicCount m 0` is the count `2 ^ (m * (m - 1) / 2)` for the cyclic group of order
`2 ^ m`. -/
private theorem cyclicCount_zero (m : ℕ) : cyclicCount m 0 = 2 ^ (m * (m - 1) / 2) := by
  have : Unique (ZMod (2 ^ 0)) := inferInstanceAs (Unique (ZMod 1))
  rw [cyclicCount, count_congr AddEquiv.prodUnique, count_zmod_two_pow]
  norm_cast

/-- The recurrence of `count_zmod_two_pow_prod_recurrence_eq` over the rationals, for `n ≤ m`
(`hnm`). -/
private theorem cyclicCount_succ_succ {m n : ℕ} (hnm : n ≤ m) :
    cyclicCount (m + 1) (n + 1) =
      2 ^ (m + n + 1) * (cyclicCount m (n + 1) + 2 * cyclicCount (m + 1) n) -
        3 * 2 ^ (2 * m + 2 * n) * cyclicCount m n := by
  rw [eq_sub_iff_add_eq]
  simp only [cyclicCount]
  exact_mod_cast count_zmod_two_pow_prod_recurrence_eq hnm

/-- Shifting the variable of a rational polynomial by one keeps its degree and leading
coefficient. -/
private theorem natDegree_leadingCoeff_comp_X_sub_one (p : Polynomial ℚ) :
    (p.comp (Polynomial.X - 1)).natDegree = p.natDegree ∧
      (p.comp (Polynomial.X - 1)).leadingCoeff = p.leadingCoeff := by
  rw [← Polynomial.C_1]
  exact ⟨by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one],
    by rw [Polynomial.leadingCoeff_comp (by simp [-map_one]),
      Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]⟩

/-- For every `n` there is a nonzero rational polynomial `p` of degree `n` such that
`cyclicCount m n * 2 ^ n` is `2 ^ (m * n) * 2 ^ (m * (m - 1) / 2) * p(m)` for all `m ≥ n`. -/
private theorem exists_poly_cyclicCount (n : ℕ) :
    ∃ p : Polynomial ℚ, p.natDegree = n ∧ p ≠ 0 ∧ ∀ m, n ≤ m →
      cyclicCount m n * 2 ^ n = 2 ^ (m * n) * 2 ^ (m * (m - 1) / 2) * p.eval (m : ℚ) := by
  induction n with
  | zero => exact ⟨1, Polynomial.natDegree_one, one_ne_zero, fun m _ => by simp [cyclicCount_zero]⟩
  | succ n ih =>
    obtain ⟨p, hdeg, hp, hev⟩ := ih
    obtain ⟨hcdeg, hclead⟩ := natDegree_leadingCoeff_comp_X_sub_one p
    let R : Polynomial ℚ := Polynomial.C (2 ^ (n + 2)) * p -
      Polynomial.C (3 * 2 ^ n) * p.comp (Polynomial.X - 1)
    have hcoeff : R.coeff n ≠ 0 := by
      have h : R.coeff n = 2 ^ n * p.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hcdeg, hdeg] at hclead
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hclead,
          Polynomial.leadingCoeff, hdeg]
        ring
      rw [h]
      exact mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.mpr hp)
    have hRdeg : R.natDegree = n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans hdeg.le)
        ((Polynomial.natDegree_C_mul_le _ _).trans (hcdeg.trans hdeg).le))) hcoeff
    obtain ⟨Q, hQdeg, hQ0, hQ⟩ := exists_poly_backward_diff (R := R)
      (fun h => hcoeff (by rw [h, Polynomial.coeff_zero])) ((n + 1 : ℕ) : ℚ)
      (cyclicCount (n + 1) (n + 1) * 2 ^ (n + 1) /
        (2 ^ ((n + 1) * (n + 1)) * 2 ^ ((n + 1) * (n + 1 - 1) / 2)))
    refine ⟨Q, by rw [hQdeg, hRdeg], fun h => by simp [h] at hQdeg, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => rw [hQ0]; field_simp
    | succ m hm ihm =>
      have h1 := hev m (by omega)
      have h2 := hev (m + 1) (by omega)
      have h3 := hQ (m + 1 : ℕ)
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] at h2 h3 ⊢
      rw [cyclicCount_succ_succ (by omega), h3, Nat.triangle_succ]
      rw [Nat.triangle_succ] at h2
      linear_combination 2 ^ (m + n + 1) * ihm + 4 * 2 ^ (m + n + 1) * h2 -
        6 * 2 ^ (2 * m + 2 * n) * h1

/-- **Perfect covers of a product of two cyclic 2-groups.** Write $C(K)$ for the number of
perfect covers of a group $K$, and $a_{m,n} = C(\mathbb{Z}_{2^m} \oplus \mathbb{Z}_{2^n})$.
For all $m \ge n \ge 1$,
$a_{m,n} = 2^{m+n-1} (a_{m-1,n} + 2 a_{m,n-1}) -
3 \cdot 2^{2m+2n-4} \, a_{m-1,n-1}$.
Moreover, for every $n \ge 0$ there is a polynomial $p$ of degree $n$ with rational coefficients
such that $a_{m,n} = 2^{(m-1)n} \, 2^{m(m-1)/2} \, p(m)$ for all $m \ge n$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 3
(`jis-2025-25.7.8-thm-3`). -/
public theorem count_zmod_two_pow_prod_recurrence :
    (∀ m n : ℕ, 1 ≤ n → n ≤ m →
      (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℤ) =
        2 ^ (m + n - 1) * (count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ n)) +
          2 * count (ZMod (2 ^ m) × ZMod (2 ^ (n - 1)))) -
        3 * 2 ^ (2 * m + 2 * n - 4) * count (ZMod (2 ^ (m - 1)) × ZMod (2 ^ (n - 1)))) ∧
    ∀ n : ℕ, ∃ p : Polynomial ℚ, p.natDegree = n ∧ ∀ m : ℕ, n ≤ m →
      (count (ZMod (2 ^ m) × ZMod (2 ^ n)) : ℚ) =
        2 ^ ((m - 1) * n) * 2 ^ (m * (m - 1) / 2) * p.eval (m : ℚ) := by
  refine ⟨fun m n hn hnm => ?_, fun n => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hn.trans hnm)
    simp only [show m + 1 + (n + 1) - 1 = m + n + 1 by omega,
      show 2 * (m + 1) + 2 * (n + 1) - 4 = 2 * m + 2 * n by omega]
    rw [eq_sub_iff_add_eq]
    exact_mod_cast count_zmod_two_pow_prod_recurrence_eq (Nat.le_of_succ_le_succ hnm)
  · obtain ⟨p, hdeg, -, hev⟩ := exists_poly_cyclicCount n
    refine ⟨p, hdeg, fun m hm => mul_right_cancel₀ (pow_ne_zero n two_ne_zero)
      ((hev m hm).trans ?_)⟩
    have hmn : m * n = (m - 1) * n + n := by
      cases m with
      | zero => simp [Nat.le_zero.mp hm]
      | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
    rw [hmn, pow_add]
    ring

/-! ### Part 3: Proof of `count_elementary_prod_zmod_two_pow` (Theorem 4) -/

/-- In a module over `ZMod 2`, a finite family `v` is linearly independent exactly when distinct
index sets have distinct sums. -/
private theorem linearIndependent_zmod_two_iff {ι M : Type*} [Finite ι] [AddCommGroup M]
    [Module (ZMod 2) M] (v : ι → M) :
    LinearIndependent (ZMod 2) v ↔ Function.Injective fun I : Finset ι => ∑ i ∈ I, v i := by
  classical
  have := Fintype.ofFinite ι
  let e : Finset ι ≃ (ι → ZMod 2) :=
    { toFun := fun I i => if i ∈ I then 1 else 0
      invFun := fun c => Finset.univ.filter (c · = 1)
      left_inv := fun I => by ext; simp
      right_inv := fun c => funext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize c i = z
        revert z
        decide }
  have h : (fun I : Finset ι => ∑ i ∈ I, v i) = (fun c : ι → ZMod 2 => ∑ i, c i • v i) ∘ e := by
    funext I
    simp [e]
  rw [h, e.injective_comp]
  exact linearIndependent_iff_injective_fintypeLinearCombination

/-- For an injective `v : Fin n → α` (`hv`), the family `g` is linearly independent on the image of
`v` exactly when `g ∘ v` is linearly independent. -/
private theorem linearIndependent_image_iff {α M : Type*} [DecidableEq α] [AddCommGroup M]
    [Module (ZMod 2) M] (g : α → M) {n : ℕ} {v : Fin n → α} (hv : Function.Injective v) :
    LinearIndependent (ZMod 2) (fun x : Finset.univ.image v => g x) ↔
      LinearIndependent (ZMod 2) fun i => g (v i) :=
  (linearIndependent_equiv' ((Equiv.ofInjective v hv).trans
    (Equiv.subtypeEquivRight fun x => by simp)) rfl).symm

/-- Number of ordered `k`-tuples of linearly independent vectors in `Fin m → ZMod 2`. -/
private theorem card_ordered_linIndep_zmod2 (m k : ℕ) :
    Nat.card {v : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) v} =
      ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) := by
  rcases le_or_gt k m with hkm | hmk
  · rw [card_linearIndependent, Module.finrank_fin_fun, ZMod.card, Finset.prod_range]
    simpa using hkm
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (by simp), Finite.card_eq_zero_iff]
    exact ⟨fun v => hmk.not_ge (by simpa using v.2.fintype_card_le_finrank)⟩

/-- For a map `g` from a finite type to a module over `ZMod 2`, each `n`-element set on which `g` is
linearly independent has `n!` orderings, and these are the `n`-tuples `v` with `g ∘ v` linearly
independent. -/
private theorem card_linearIndependent_finset_mul_factorial {α M : Type*} [Finite α]
    [AddCommGroup M] [Module (ZMod 2) M] (g : α → M) (n : ℕ) :
    Nat.card {A : Finset α // A.card = n ∧ LinearIndependent (ZMod 2) fun x : A => g x} *
        n.factorial =
      Nat.card {v : Fin n → α // LinearIndependent (ZMod 2) fun i => g (v i)} := by
  classical
  have := Fintype.ofFinite α
  let f : (Σ A : {A : Finset α // A.card = n ∧ LinearIndependent (ZMod 2) fun x : A => g x},
      Fin n ≃ A.1) → {v : Fin n → α // LinearIndependent (ZMod 2) fun i => g (v i)} :=
    fun p => ⟨fun i => (p.2 i).1, p.1.2.2.comp p.2 p.2.injective⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨A, hA⟩, e⟩ ⟨⟨B, hB⟩, e'⟩ h
      have hv (i : Fin n) : (e i).1 = (e' i).1 := congrFun (congrArg Subtype.val h) i
      obtain rfl : A = B := by
        ext x
        exact ⟨fun hx => by simpa [← hv] using (e' (e.symm ⟨x, hx⟩)).2,
          fun hx => by simpa [hv] using (e (e'.symm ⟨x, hx⟩)).2⟩
      obtain rfl : e = e' := Equiv.ext fun i => Subtype.ext (hv i)
      rfl
    · rintro ⟨v, hv⟩
      have hinj : Function.Injective v := hv.injective.of_comp (f := g)
      exact ⟨⟨⟨Finset.univ.image v, by simp [Finset.card_image_of_injective _ hinj],
        (linearIndependent_image_iff g hinj).mpr hv⟩, (Equiv.ofInjective v hinj).trans
          (Equiv.subtypeEquivRight fun x => by simp)⟩, rfl⟩
  have hfac (A : {A : Finset α // A.card = n ∧ LinearIndependent (ZMod 2) fun x : A => g x}) :
      Nat.card (Fin n ≃ A.1) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Finset.equivFinOfCardEq A.2.1).symm,
      Fintype.card_fin]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp only [hfac, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- The number of complements of a `k`-dimensional (`hU`) subspace `U` of `Fin m → ZMod 2` is
`2 ^ (k * (m - k))`. -/
private theorem card_complements_zmod2 {m k : ℕ} (U : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hU : Module.finrank (ZMod 2) U = k) :
    Nat.card {V : Submodule (ZMod 2) (Fin m → ZMod 2) // IsCompl U V} = 2 ^ (k * (m - k)) := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  have hrank : Module.finrank (ZMod 2) W = m - k := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [hU, Module.finrank_fin_fun] at h
    omega
  -- Projections onto `U` correspond to their restrictions to `W`.
  let e : {f : (Fin m → ZMod 2) →ₗ[ZMod 2] U // ∀ x : U, f x = x} ≃ (W →ₗ[ZMod 2] U) :=
    { toFun := fun f => f.1.domRestrict W
      invFun := fun g => ⟨LinearMap.ofIsCompl hW LinearMap.id g, fun x => by simp⟩
      left_inv := fun f =>
        Subtype.ext (LinearMap.ofIsCompl_eq hW (fun x => (f.2 x).symm) fun _ => rfl)
      right_inv := fun g => LinearMap.ext fun x => by simp }
  rw [Nat.card_congr (U.isComplEquivProj.trans e), Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.finrank_linearMap, hU, hrank, Nat.card_zmod, mul_comm]

/-- A finite subset `S ⊆ Fin m → ZMod 2` is a perfect cover iff `S.card = m` and `S` is linearly
independent over `ZMod 2`. -/
private theorem isPerfectCover_elem_iff_linIndep {m : ℕ} (S : Finset (Fin m → ZMod 2)) :
    IsPerfectCover S ↔
      S.card = m ∧ LinearIndependent (ZMod 2) (fun x : S => (x : Fin m → ZMod 2)) := by
  rw [isPerfectCover_iff_card_and_inj (by simp : Fintype.card (Fin m → ZMod 2) = 2 ^ m),
    linearIndependent_zmod_two_iff]

/-- The number of perfect covers of `Fin m → ZMod 2`, times `m!`, equals
`∏ i ∈ range m, (2 ^ m - 2 ^ i)`. -/
private theorem count_elem_mul_factorial (m : ℕ) :
    count (Fin m → ZMod 2) * m.factorial = ∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i) := by
  rw [count, Nat.card_congr (Equiv.subtypeEquivRight isPerfectCover_elem_iff_linIndep),
    card_linearIndependent_finset_mul_factorial (fun x => x), card_ordered_linIndep_zmod2]

/-- Affine independence over `ZMod 2` of a finite subset `A ⊆ Fin m → ZMod 2`: the vectors `(x, 1)`
with `x ∈ A` are linearly independent. -/
private def IsAffIndep {m : ℕ} (A : Finset (Fin m → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) fun x : A => ((x : Fin m → ZMod 2), (1 : ZMod 2))

/-- For vectors `v 0, …, v k` over `ZMod 2`, the `(v i, 1)` are linearly independent exactly when
the `v i + v 0` with `i ≥ 1` are. -/
private theorem linearIndependent_prod_one_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {k : ℕ} (v : Fin (k + 1) → V) :
    LinearIndependent (ZMod 2) (fun i => (v i, (1 : ZMod 2))) ↔
      LinearIndependent (ZMod 2) fun i : Fin k => v i.succ + v 0 := by
  let c : Fin (k + 1) → ZMod 2 := Fin.cons 0 fun _ => 1
  let u : Fin (k + 1) → V × ZMod 2 := fun i => (v i, 1)
  have htail : Fin.tail (u + (c · • u 0)) =
      LinearMap.inl (ZMod 2) V (ZMod 2) ∘ fun i : Fin k => v i.succ + v 0 := by
    funext i
    exact Prod.ext (by simp [Fin.tail, u, c]) (by simp [Fin.tail, u, c, ZModModule.add_self])
  rw [← linearIndependent_add_smul_iff (v := u) (c := c) (i := 0) rfl, linearIndependent_finSucc,
    htail, LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective),
    and_iff_left]
  intro h
  have hle : Submodule.span (ZMod 2) (Set.range (LinearMap.inl (ZMod 2) V (ZMod 2) ∘
      fun i : Fin k => v i.succ + v 0)) ≤ Submodule.prod ⊤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  simpa [u, c] using hle h

/-- Number of affinely independent subsets of `Fin m → ZMod 2` of size `k + 1`, times `(k + 1)!`,
equals `2 ^ m * ∏ i ∈ range k, (2 ^ m - 2 ^ i)`. -/
private theorem card_affIndep_mul_factorial (m k : ℕ) :
    Nat.card {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A} *
        (k + 1).factorial =
      2 ^ m * ∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) := by
  -- Record an ordered tuple by its first vector and the differences from it.
  let e : {v : Fin (k + 1) → (Fin m → ZMod 2) //
        LinearIndependent (ZMod 2) fun i => (v i, (1 : ZMod 2))} ≃
      (Fin m → ZMod 2) × {w : Fin k → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) w} :=
    { toFun := fun v =>
        (v.1 0, ⟨fun i => v.1 i.succ + v.1 0, (linearIndependent_prod_one_iff _).mp v.2⟩)
      invFun := fun p => ⟨Fin.cons p.1 fun i => p.2.1 i + p.1,
        (linearIndependent_prod_one_iff _).mpr
          (by simpa [add_assoc, ZModModule.add_self] using p.2.2)⟩
      left_inv := fun v => Subtype.ext (funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [add_assoc, ZModModule.add_self])
      right_inv := fun p => Prod.ext rfl (Subtype.ext (funext fun i => by
        simp [add_assoc, ZModModule.add_self])) }
  simp only [IsAffIndep]
  rw [card_linearIndependent_finset_mul_factorial fun x : Fin m → ZMod 2 => (x, (1 : ZMod 2)),
    Nat.card_congr e, Nat.card_prod, card_ordered_linIndep_zmod2, Nat.card_eq_fintype_card]
  simp

/-- The span of the differences of vectors `v 0, …, v k` over `ZMod 2` is the span of the
`v i + v 0` with `i ≥ 1`. -/
private theorem vectorSpan_range_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {k : ℕ}
    (v : Fin (k + 1) → V) :
    vectorSpan (ZMod 2) (Set.range v) =
      Submodule.span (ZMod 2) (Set.range fun i : Fin k => v i.succ + v 0) := by
  have h : (Set.range fun i => v i -ᵥ v 0) =
      insert 0 (Set.range fun i : Fin k => v i.succ + v 0) := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm, ZModModule.sub_eq_add, ZModModule.add_self]
  rw [vectorSpan_range_eq_span_range_vsub_right _ _ 0, h, Submodule.span_insert_zero]

/-- The differences of an affinely independent (`hA`) set `A` with `k + 1` elements (`hcard`) span a
space of dimension `k`. -/
private theorem finrank_vectorSpan_of_isAffIndep {m k : ℕ} {A : Finset (Fin m → ZMod 2)}
    (hA : IsAffIndep A) (hcard : A.card = k + 1) :
    Module.finrank (ZMod 2) (vectorSpan (ZMod 2) (A : Set (Fin m → ZMod 2))) = k := by
  let e := (A.equivFinOfCardEq hcard).symm
  have hrange : (A : Set (Fin m → ZMod 2)) = Set.range fun i => (e i).1 := by
    rw [← Function.comp_def, e.surjective.range_comp, Subtype.range_coe]
  rw [hrange, vectorSpan_range_zmod_two, finrank_span_eq_card
    ((linearIndependent_prod_one_iff _).mp (hA.comp e e.injective)), Fintype.card_fin]

/-- Reduction from `ZMod (2 ^ (n + 1))` to `ZMod 2`. -/
private def parity (n : ℕ) : ZMod (2 ^ (n + 1)) →+ ZMod 2 :=
  (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)).toAddMonoidHom

/-- `parity n` sends `z` to its value modulo `2`. -/
private theorem parity_apply {n : ℕ} (z : ZMod (2 ^ (n + 1))) : parity n z = (z.val : ZMod 2) :=
  ZMod.cast_eq_val z

/-- `z` has an odd value exactly when its parity is `1`. -/
private theorem odd_val_iff {n : ℕ} (z : ZMod (2 ^ (n + 1))) : Odd z.val ↔ parity n z = 1 := by
  rw [parity_apply, ZMod.natCast_eq_one_iff_odd]

/-- `z` has an even value exactly when its parity is `0`. -/
private theorem even_val_iff {n : ℕ} (z : ZMod (2 ^ (n + 1))) : Even z.val ↔ parity n z = 0 := by
  rw [parity_apply, ZMod.natCast_eq_zero_iff_even]

/-- The parity of `z` is not `1` exactly when it is `0`. -/
private theorem parity_ne_one_iff {n : ℕ} (z : ZMod (2 ^ (n + 1))) :
    ¬ parity n z = 1 ↔ parity n z = 0 := by
  generalize parity n z = c
  revert c
  decide

/-- There is an injective additive map from `ZMod (2 ^ n)` to `ZMod (2 ^ (n + 1))` whose range is
the kernel of `parity n`. -/
private theorem exists_doubleMap (n : ℕ) :
    ∃ f : ZMod (2 ^ n) →+ ZMod (2 ^ (n + 1)), Function.Injective f ∧
      ∀ z, parity n z = 0 ↔ ∃ y, f y = z := by
  let f : ZMod (2 ^ n) →+ ZMod (2 ^ (n + 1)) :=
    { toFun := fun y => ((2 * y.val : ℕ) : ZMod (2 ^ (n + 1)))
      map_zero' := by simp
      map_add' := fun x y => by
        rw [ZMod.val_add, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, mul_add,
          Nat.cast_add] }
  have hval (y : ZMod (2 ^ n)) : (f y).val = 2 * y.val :=
    ZMod.val_natCast_of_lt (by have := y.val_lt; have := pow_succ' 2 n; omega)
  refine ⟨f, fun x y h => ZMod.val_injective _ (Nat.mul_left_cancel two_pos ?_), fun z => ?_⟩
  · rw [← hval, ← hval, h]
  rw [← even_val_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hlt : r < 2 ^ n := by have := z.val_lt; have := pow_succ' 2 n; omega
    refine ⟨r, ZMod.val_injective _ ?_⟩
    rw [hval, ZMod.val_natCast_of_lt hlt, hr, two_mul]
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, (hval y).trans (two_mul _)⟩

/-- A finite set `T` in `(Fin m → ZMod 2) × ZMod (2 ^ (n + 1))` is a tail over the subspace `W` if
it lies in the subgroup of the pairs with first coordinate in `W` and even second coordinate, and
each element of this subgroup is the sum of exactly one subset of `T`. -/
private def IsTail {m n : ℕ} (W : Submodule (ZMod 2) (Fin m → ZMod 2))
    (T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))) : Prop :=
  (∀ x ∈ T, x.1 ∈ W ∧ parity n x.2 = 0) ∧
    ∀ g : (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)), g.1 ∈ W → parity n g.2 = 0 →
      coverCount (fun x : T => (x : (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))) g = 1

/-- The tails over a subspace `W` of dimension `r` (`hW`) are the images of the perfect covers of
`(Fin r → ZMod 2) × ZMod (2 ^ n)` under some embedding. -/
private theorem exists_embedding_isTail_iff {m n r : ℕ} {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = r) :
    ∃ f : (Fin r → ZMod 2) × ZMod (2 ^ n) ↪ (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)),
      ∀ T, IsTail W T ↔ ∃ U, IsPerfectCover U ∧ U.map f = T := by
  classical
  obtain ⟨d, hd, hdrange⟩ := exists_doubleMap n
  let e : W ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hW, Module.finrank_fin_fun])
  let φ : (Fin r → ZMod 2) × ZMod (2 ^ n) →+ (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)) :=
    AddMonoidHom.prodMap (W.subtype ∘ₗ e.symm.toLinearMap).toAddMonoidHom d
  have hφ : Function.Injective φ := (W.injective_subtype.comp e.symm.injective).prodMap hd
  have hrange (g : (Fin m → ZMod 2) × ZMod (2 ^ (n + 1))) :
      g.1 ∈ W ∧ parity n g.2 = 0 ↔ ∃ y, φ y = g := by
    rw [hdrange]
    constructor
    · rintro ⟨hg, y, hy⟩
      exact ⟨(e ⟨g.1, hg⟩, y), Prod.ext (by simp [φ]) hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(e.symm y.1).2, y.2, rfl⟩
  -- An injective homomorphism preserves cover counts.
  have hcount (U : Finset ((Fin r → ZMod 2) × ZMod (2 ^ n))) (y) :
      coverCount (fun x : U.map ⟨φ, hφ⟩ => (x : (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))) (φ y) =
        coverCount (fun x : U => (x : (Fin r → ZMod 2) × ZMod (2 ^ n))) y := by
    rw [← coverCount_reindex (U.equivMap ⟨φ, hφ⟩)]
    unfold coverCount
    congr 1
    refine Finset.filter_congr fun I _ => ?_
    change ∑ i ∈ I, φ i = φ y ↔ _
    rw [← map_sum, hφ.eq_iff]
  refine ⟨⟨φ, hφ⟩, fun T => ⟨fun ⟨hT, hcov⟩ => ?_, ?_⟩⟩
  · obtain ⟨U, -, rfl⟩ := Finset.subset_map_iff (s := T) (t := Finset.univ) (f := ⟨φ, hφ⟩) |>.mp
      fun x hx => by simpa using (hrange x).mp (hT x hx)
    have h (y) := (hrange (φ y)).mpr ⟨y, rfl⟩
    exact ⟨U, fun y => (hcount U y).symm.trans (hcov _ (h y).1 (h y).2), rfl⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨fun x hx => ?_, fun g hgW hg => ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact (hrange _).mpr ⟨y, rfl⟩
    · obtain ⟨y, rfl⟩ := (hrange g).mp ⟨hgW, hg⟩
      exact (hcount U y).trans (hU y)

/-- A tail `T` (`hT`) over `W` spans `W` with its first coordinates. -/
private theorem span_of_isTail {m n : ℕ} {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    {T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))} (hT : IsTail W T) :
    Submodule.span (ZMod 2) {v | ∃ x ∈ T, v = x.1} = W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hT.1 x hx).1
  · obtain ⟨J, hJ⟩ := Finset.card_pos.mp ((hT.2 (v, 0) hv (map_zero _)).symm ▸ Nat.one_pos)
    have hsum := congrArg Prod.fst (Finset.mem_filter.mp hJ).2
    rw [Prod.fst_sum] at hsum
    rw [← show _ = v from hsum]
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨x.1, x.2, rfl⟩

/-- The set of the pairs `(v, a v)` with `v ∈ A`, for a map `a` from `A` to the elements of
`ZMod (2 ^ (n + 1))` with parity `1`. -/
private def graphOn {m n : ℕ} {A : Finset (Fin m → ZMod 2)}
    (a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}) :
    Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1))) :=
  Finset.univ.map ⟨fun v : A => (v.1, (a v).1), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩

/-- `graphOn a` consists of the pairs `(v, a v)`. -/
private theorem mem_graphOn {m n : ℕ} {A : Finset (Fin m → ZMod 2)}
    {a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}} {x} :
    x ∈ graphOn a ↔ ∃ v : A, (v.1, (a v).1) = x := by
  simp only [graphOn, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

/-- `graphOn a` has as many elements as the domain `A` of `a`. -/
private theorem card_graphOn {m n : ℕ} {A : Finset (Fin m → ZMod 2)}
    (a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}) : (graphOn a).card = A.card := by
  rw [graphOn, Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- The first coordinates of `graphOn a` are the elements of the domain `A` of `a`. -/
private theorem image_fst_graphOn {m n : ℕ} {A : Finset (Fin m → ZMod 2)}
    (a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}) :
    (graphOn a).image Prod.fst = A := by
  ext v
  simp [mem_graphOn]

/-- Let `A` be affinely independent (`hA`) with `k + 1` elements (`hcard`), and let `T` be a tail
(`hT`) over a complement `W` (`hW`) of the span of the differences of `A`. Then the pairs `(v, a v)`
with `v ∈ A`, all with odd second coordinate, and `T` form a perfect cover. -/
private theorem isPerfectCover_graphOn_union {m n k : ℕ} {A : Finset (Fin m → ZMod 2)}
    (hcard : A.card = k + 1) (hA : IsAffIndep A)
    (a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1})
    {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hW : IsCompl (vectorSpan (ZMod 2) (A : Set (Fin m → ZMod 2))) W)
    {T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))} (hT : IsTail W T) :
    IsPerfectCover (graphOn a ∪ T) := by
  classical
  let s : A ⊕ T → (Fin m → ZMod 2) × ZMod (2 ^ (n + 1)) := Sum.elim (fun v => (v.1, (a v).1)) (↑)
  have himg : graphOn a ∪ T = Finset.univ.image s := by
    ext x
    simp [mem_graphOn, s]
  rw [himg]
  refine isPerfectCover_image ?_
  rw [isPerfectMCover_one_iff_bijective, Fintype.bijective_iff_injective_and_card]
  constructor
  · intro I J h
    simp only [s, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, Sum.elim_inl, Sum.elim_inr] at h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg (fun g => parity n g.2) h
    have hodd (I : Finset A) : ∑ v ∈ I, parity n (a v).1 = I.card := by simp [(a _).2]
    have heven (I : Finset T) : ∑ x ∈ I, parity n x.1.2 = 0 :=
      Finset.sum_eq_zero fun x _ => (hT.1 x.1 x.2).2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, map_add, map_sum, hodd,
      heven, add_zero] at hfst hsnd
    -- The difference of the two sums over `A` lies in both complementary subspaces.
    have hdir : ∑ v ∈ I.toLeft, v.1 - ∑ v ∈ J.toLeft, v.1 ∈
        vectorSpan (ZMod 2) (A : Set (Fin m → ZMod 2)) := by
      obtain ⟨v₀, hv₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      have hmem (I : Finset A) : ∑ v ∈ I, (v.1 - v₀) ∈
          vectorSpan (ZMod 2) (A : Set (Fin m → ZMod 2)) :=
        Submodule.sum_mem _ fun v _ => vsub_mem_vectorSpan _ v.2 hv₀
      have hsub := Submodule.sub_mem _ (hmem I.toLeft) (hmem J.toLeft)
      rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul (ZMod 2), ← Nat.cast_smul_eq_nsmul (ZMod 2), hsnd,
        sub_sub_sub_cancel_right] at hsub
    have hWmem : ∑ v ∈ I.toLeft, v.1 - ∑ v ∈ J.toLeft, v.1 ∈ W := by
      rw [sub_eq_sub_iff_add_eq_add.mpr (hfst.trans (add_comm _ _))]
      exact W.sub_mem (W.sum_mem fun x _ => (hT.1 x.1 x.2).1)
        (W.sum_mem fun x _ => (hT.1 x.1 x.2).1)
    have hleft : I.toLeft = J.toLeft := (linearIndependent_zmod_two_iff _).mp hA (Prod.ext
      (by simpa [Prod.fst_sum] using
        sub_eq_zero.mp ((Submodule.disjoint_def.mp hW.disjoint) _ hdir hWmem))
      (by simpa [Prod.snd_sum] using hsnd))
    have hright : I.toRight = J.toRight := by
      rw [hleft, add_right_inj] at h
      refine Finset.card_le_one_iff.mp (hT.2 (∑ x ∈ J.toRight, x.1) ?_ ?_).le (by simpa using h)
        (by simp)
      · rw [Prod.fst_sum]
        exact W.sum_mem fun x _ => (hT.1 x.1 x.2).1
      · rw [Prod.snd_sum, map_sum, heven]
    rw [← Finset.toLeft_disjSum_toRight (u := I), hleft, hright, Finset.toLeft_disjSum_toRight]
  · obtain ⟨f, hf⟩ := exists_embedding_isTail_iff (n := n) (W := W) rfl
    obtain ⟨U, hU, hUT⟩ := (hf T).mp hT
    have hUcard := card_of_isPerfectCover (n := Module.finrank (ZMod 2) W + n)
      (by simp [pow_add]) hU
    have hrank := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_vectorSpan_of_isAffIndep hA hcard, Module.finrank_fin_fun] at hrank
    have hTcard : T.card = Module.finrank (ZMod 2) W + n := by rw [← hUT, Finset.card_map, hUcard]
    have hAT : Fintype.card (A ⊕ T) = A.card + T.card := by simp
    rw [Fintype.card_finset, hAT, hcard, hTcard, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

/-- In the union of `graphOn a` with a tail `T` (`hT`), the elements with odd second coordinate are
those of `graphOn a`, and the others are those of `T`. -/
private theorem filter_graphOn_union {m n : ℕ} {A : Finset (Fin m → ZMod 2)}
    (a : A → {z : ZMod (2 ^ (n + 1)) // parity n z = 1})
    {W : Submodule (ZMod 2) (Fin m → ZMod 2)}
    {T : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))} (hT : IsTail W T) :
    (graphOn a ∪ T).filter (parity n ·.2 = 1) = graphOn a ∧
      (graphOn a ∪ T).filter (¬ parity n ·.2 = 1) = T := by
  refine filter_union_eq (fun x hx => ?_) fun x hx => (parity_ne_one_iff _).mpr (hT.1 x hx).2
  obtain ⟨v, rfl⟩ := mem_graphOn.mp hx
  exact (a v).2

/-- A finite set `S` with `N` elements (`hN`) can be listed with the elements satisfying `p`
first. -/
private theorem exists_equiv_fin_filter_first {α : Type*} (S : Finset α) (p : α → Prop)
    [DecidablePred p] {N : ℕ} (hN : S.card = N) :
    ∃ e : Fin N ≃ S, ∀ i, p (e i) ↔ i.val < (S.filter p).card := by
  classical
  have hle : (S.filter p).card ≤ N := hN ▸ Finset.card_filter_le _ _
  have h1 : Fintype.card {i : Fin N // i.val < (S.filter p).card} =
      Fintype.card {x : S // p x} := by
    rw [Fintype.card_fin_lt_of_le hle, card_subtype_coe]
  have h2 : Fintype.card {i : Fin N // ¬ i.val < (S.filter p).card} =
      Fintype.card {x : S // ¬ p x} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1, Fintype.card_fin,
      Fintype.card_coe, hN]
  let e := (Equiv.sumCompl fun i : Fin N => i.val < (S.filter p).card).symm.trans
    (((Fintype.equivOfCardEq h1).sumCongr (Fintype.equivOfCardEq h2)).trans
      (Equiv.sumCompl fun x : S => p x))
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i.val < (S.filter p).card
  · simpa [e, Equiv.sumCompl_symm_apply_of_pos hi, hi] using
      (Fintype.equivOfCardEq h1 ⟨i, hi⟩).2
  · simpa [e, Equiv.sumCompl_symm_apply_of_neg hi, hi] using
      (Fintype.equivOfCardEq h2 ⟨i, hi⟩).2

/-- In a perfect cover `S` (`hS`) of `(Fin m → ZMod 2) × ZMod (2 ^ (n + 1))` with `k + 1` elements
having an odd second coordinate (`hodd`), the first coordinates of these elements are distinct and
affinely independent, and the other elements form a tail over a complement of the span of the
differences of these first coordinates. -/
private theorem isTail_of_isPerfectCover {m n k : ℕ}
    {S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))} (hS : IsPerfectCover S)
    (hodd : (S.filter (parity n ·.2 = 1)).card = k + 1) :
    ∃ A : Finset (Fin m → ZMod 2), ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2),
      A = (S.filter (parity n ·.2 = 1)).image Prod.fst ∧ A.card = k + 1 ∧ IsAffIndep A ∧
        IsCompl (vectorSpan (ZMod 2) (A : Set (Fin m → ZMod 2))) W ∧
          IsTail W (S.filter (¬ parity n ·.2 = 1)) := by
  classical
  have hScard : S.card = m + (n + 1) := card_of_isPerfectCover (by simp [pow_add]) hS
  have hk : k + 1 ≤ m + (n + 1) := by
    rw [← hodd, ← hScard]
    exact Finset.card_filter_le _ _
  obtain ⟨e, he⟩ := exists_equiv_fin_filter_first S (parity n ·.2 = 1) hScard
  rw [hodd] at he
  let s (i : Fin (m + (n + 1))) := (e i).1
  have hs : IsPerfectMCover 1 s := fun g => (coverCount_reindex e _ g).trans (hS g)
  have hsodd (i : Fin (m + (n + 1))) : Odd (s i).2.val ↔ i.val < k + 1 :=
    (odd_val_iff _).trans (he i)
  obtain ⟨hU, -, hbot, htop⟩ := perfectCover_odd_even_span hk hs hsodd
  have htail := perfectCover_even_tail_coverCount hk hs hsodd
  -- The first coordinates of the odd elements.
  let v (i : Fin (k + 1)) : Fin m → ZMod 2 := (s (Fin.castLE hk i)).1
  have hUset : {v | ∃ i : Fin (m + (n + 1)), 1 ≤ i.val ∧ i.val < k + 1 ∧
      v = (s ⟨0, by omega⟩).1 + (s i).1} = Set.range fun i : Fin k => v i.succ + v 0 := by
    ext w
    constructor
    · rintro ⟨i, hi1, hik, rfl⟩
      let j : Fin k := ⟨i.val - 1, by omega⟩
      have hj : Fin.castLE hk j.succ = i := Fin.ext (Nat.sub_add_cancel hi1)
      exact ⟨j, by rw [← hj]; exact add_comm _ _⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hk i.succ, by simp, by simp, add_comm _ _⟩
  rw [hUset] at hU hbot htop
  have hLI : LinearIndependent (ZMod 2) fun i => (v i, (1 : ZMod 2)) :=
    (linearIndependent_prod_one_iff v).mpr (linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin k).trans hU.symm))
  have hv : Function.Injective v := hLI.injective.of_comp (f := fun x => (x, (1 : ZMod 2)))
  have hA : (S.filter (parity n ·.2 = 1)).image Prod.fst = Finset.univ.image v := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
      have hi := (he (e.symm ⟨x, hx⟩)).mp (by simpa using hx1)
      exact ⟨⟨_, hi⟩, by simp [v, s]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨s (Fin.castLE hk i), ⟨(e _).2, (he _).mpr i.isLt⟩, rfl⟩
  -- The remaining elements.
  have hmem (i : Fin (m + (n + 1))) : s i ∈ S.filter (¬ parity n ·.2 = 1) ↔ k + 1 ≤ i.val := by
    rw [Finset.mem_filter, he i, and_iff_right (e i).2, not_lt]
  have hWset : {v | ∃ i : Fin (m + (n + 1)), k + 1 ≤ i.val ∧ v = (s i).1} =
      {v | ∃ x ∈ S.filter (¬ parity n ·.2 = 1), v = x.1} := by
    ext w
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨s i, (hmem i).mpr hi, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h : s (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) = x := by simp [s]
      exact ⟨_, (hmem _).mp (h.symm ▸ hx), by rw [h]⟩
  rw [hWset] at hbot htop htail
  have hAff : IsAffIndep (Finset.univ.image v) :=
    (linearIndependent_image_iff (fun x => (x, (1 : ZMod 2))) hv).mpr hLI
  have hcompl : IsCompl (vectorSpan (ZMod 2) (Finset.univ.image v : Set (Fin m → ZMod 2)))
      (Submodule.span (ZMod 2) {v | ∃ x ∈ S.filter (¬ parity n ·.2 = 1), v = x.1}) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, vectorSpan_range_zmod_two]
    exact ⟨disjoint_iff.mpr hbot, codisjoint_iff.mpr htop⟩
  have hT : IsTail (Submodule.span (ZMod 2) {v | ∃ x ∈ S.filter (¬ parity n ·.2 = 1), v = x.1})
      (S.filter (¬ parity n ·.2 = 1)) := by
    refine ⟨fun x hx => ⟨Submodule.subset_span ⟨x, hx, rfl⟩,
      (parity_ne_one_iff _).mp (Finset.mem_filter.mp hx).2⟩, fun g hgW hg => ?_⟩
    let e' : {i : Fin (m + (n + 1)) // k + 1 ≤ i.val} ≃ S.filter (¬ parity n ·.2 = 1) :=
      Equiv.ofBijective (fun i => ⟨s i, (hmem _).mpr i.2⟩)
        ⟨fun i j h => Subtype.ext (e.injective (Subtype.ext (Subtype.mk.inj h))),
          fun ⟨x, hx⟩ => by
            have h : s (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) = x := by simp [s]
            exact ⟨⟨_, (hmem _).mp (h.symm ▸ hx)⟩, Subtype.ext h⟩⟩
    exact (coverCount_reindex e' _ g).symm.trans (htail g hgW ((even_val_iff _).mpr hg))
  exact ⟨_, _, hA.symm, by rw [Finset.card_image_of_injective _ hv, Finset.card_univ,
    Fintype.card_fin], hAff, hcompl, hT⟩

/-- The number of perfect covers of `(Fin m → ZMod 2) × ZMod (2 ^ n)`, as a rational number. -/
private noncomputable def elementaryCount (m n : ℕ) : ℚ := count ((Fin m → ZMod 2) × ZMod (2 ^ n))

/-- The number of perfect covers of `(Fin m → ZMod 2) × ZMod (2 ^ (n + 1))` with exactly `k + 1`
elements having an odd second coordinate, for `k ≤ m` (`hkm`). -/
private theorem card_isPerfectCover_filter_odd {m n k : ℕ} (hkm : k ≤ m) :
    (Nat.card {S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1))) //
        IsPerfectCover S ∧ (S.filter (parity n ·.2 = 1)).card = k + 1} : ℚ) =
      ((2 : ℚ) ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
        2 ^ (k * (m - k)) * 2 ^ ((k + 1) * n) * elementaryCount (m - k) n := by
  classical
  let G := (Fin m → ZMod 2) × ZMod (2 ^ (n + 1))
  -- A cover is determined by the first coordinates `A` of its odd elements, their second
  -- coordinates, the span `W` of the first coordinates of its even elements, and these elements.
  let Param := Σ A : {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A},
    (A.1 → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}) ×
      Σ W : {W // IsCompl (vectorSpan (ZMod 2) (A.1 : Set (Fin m → ZMod 2))) W},
        {T : Finset G // IsTail W.1 T}
  let f (p : Param) :
      {S : Finset G // IsPerfectCover S ∧ (S.filter (parity n ·.2 = 1)).card = k + 1} :=
    ⟨graphOn p.2.1 ∪ p.2.2.2.1,
      isPerfectCover_graphOn_union p.1.2.1 p.1.2.2 p.2.1 p.2.2.1.2 p.2.2.2.2, by
        rw [(filter_graphOn_union p.2.1 p.2.2.2.2).1, card_graphOn, p.1.2.1]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨A, hA⟩, a, ⟨W, hW⟩, ⟨T, hT⟩⟩ ⟨⟨A', hA'⟩, a', ⟨W', hW'⟩, ⟨T', hT'⟩⟩ h
      have hS : graphOn a ∪ T = graphOn a' ∪ T' := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := filter_graphOn_union a hT
      obtain ⟨h1', h2'⟩ := filter_graphOn_union a' hT'
      obtain rfl : T = T' := by rw [← h2, ← h2', hS]
      obtain rfl : W = W' := (span_of_isTail hT).symm.trans (span_of_isTail hT')
      have hO : graphOn a = graphOn a' := by rw [← h1, ← h1', hS]
      obtain rfl : A = A' :=
        (image_fst_graphOn a).symm.trans ((congrArg _ hO).trans (image_fst_graphOn a'))
      obtain rfl : a = a' := by
        funext v
        obtain ⟨w, hw⟩ := mem_graphOn.mp (hO ▸ mem_graphOn.mpr ⟨v, rfl⟩ :
          (v.1, (a v).1) ∈ graphOn a')
        obtain rfl : w = v := Subtype.ext (congrArg Prod.fst hw)
        exact Subtype.ext (congrArg Prod.snd hw).symm
      rfl
    · rintro ⟨S, hS, hodd⟩
      obtain ⟨A, W, hAS, hcard, hA, hW, hT⟩ := isTail_of_isPerfectCover hS hodd
      have hex (v : A) : ∃ x ∈ S.filter (parity n ·.2 = 1), x.1 = v :=
        Finset.mem_image.mp (hAS ▸ v.2)
      choose b hb hbv using hex
      let a (v : A) : {z : ZMod (2 ^ (n + 1)) // parity n z = 1} :=
        ⟨(b v).2, (Finset.mem_filter.mp (hb v)).2⟩
      have hO : graphOn a = S.filter (parity n ·.2 = 1) := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨v, rfl⟩ := mem_graphOn.mp hx
          rw [show (v.1, (a v).1) = b v from Prod.ext (hbv v).symm rfl]
          exact hb v
        · rw [hodd, card_graphOn, hcard]
      refine ⟨⟨⟨A, hcard, hA⟩, a, ⟨W, hW⟩, ⟨_, hT⟩⟩, Subtype.ext ?_⟩
      change graphOn a ∪ _ = S
      rw [hO, Finset.filter_union_filter_not_eq]
  have : Finite (Submodule (ZMod 2) (Fin m → ZMod 2)) :=
    Finite.of_injective _ (SetLike.coe_injective (B := Fin m → ZMod 2))
  have hOdd : Nat.card {z : ZMod (2 ^ (n + 1)) // parity n z = 1} = 2 ^ n := by
    have hsurj : Function.Surjective (parity n) :=
      ZMod.castHom_surjective (dvd_pow_self 2 n.succ_ne_zero)
    exact (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hsurj 1)).trans
      (card_perfectCover_filter_ker hsurj (k := 1) (ZMod.card _) (Nat.card_zmod _)).1
  -- Each `A` admits the same number of choices of the other data.
  have hfiber (A : {A : Finset (Fin m → ZMod 2) // A.card = k + 1 ∧ IsAffIndep A}) :
      Nat.card ((A.1 → {z : ZMod (2 ^ (n + 1)) // parity n z = 1}) ×
        Σ W : {W // IsCompl (vectorSpan (ZMod 2) (A.1 : Set (Fin m → ZMod 2))) W},
          {T : Finset G // IsTail W.1 T}) =
      2 ^ ((k + 1) * n) * (2 ^ (k * (m - k)) * count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ n))) := by
    have hrank := finrank_vectorSpan_of_isAffIndep A.2.2 A.2.1
    have htail (W : {W // IsCompl (vectorSpan (ZMod 2) (A.1 : Set (Fin m → ZMod 2))) W}) :
        Nat.card {T : Finset G // IsTail W.1 T} =
          count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ n)) := by
      have hW := Submodule.finrank_add_eq_of_isCompl W.2
      rw [hrank, Module.finrank_fin_fun] at hW
      obtain ⟨g, hg⟩ := exists_embedding_isTail_iff (n := n) (W := W.1) (r := m - k) (by omega)
      let j (U : {U : Finset ((Fin (m - k) → ZMod 2) × ZMod (2 ^ n)) // IsPerfectCover U}) :
          {T : Finset G // IsTail W.1 T} := ⟨U.1.map g, (hg _).mpr ⟨U.1, U.2, rfl⟩⟩
      refine (Nat.card_congr (Equiv.ofBijective j
        ⟨fun U U' h => Subtype.ext (Finset.map_injective g (congrArg Subtype.val h)),
          fun ⟨T, hT⟩ => ?_⟩)).symm
      obtain ⟨U, hU, rfl⟩ := (hg T).mp hT
      exact ⟨⟨U, hU⟩, rfl⟩
    have := Fintype.ofFinite
      {W // IsCompl (vectorSpan (ZMod 2) (A.1 : Set (Fin m → ZMod 2))) W}
    rw [Nat.card_prod, Nat.card_fun, hOdd, Nat.card_eq_fintype_card (α := A.1), Fintype.card_coe,
      A.2.1, ← pow_mul, mul_comm n, Nat.card_sigma, ← card_complements_zmod2 _ hrank]
    simp only [htail, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card]
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_sigma] at hcard
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hcard
  have hprod : ((∏ i ∈ Finset.range k, (2 ^ m - 2 ^ i) : ℕ) : ℚ) =
      ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos ((Finset.mem_range.mp hi).le.trans hkm))]
    push_cast
    rfl
  have haff := congrArg (Nat.cast (R := ℚ)) (card_affIndep_mul_factorial m k)
  rw [Nat.cast_mul, Nat.cast_mul, hprod] at haff
  rw [← hcard, elementaryCount]
  push_cast at haff ⊢
  rw [← haff]
  field_simp

/-- `elementaryCount 0 n` is the count `2 ^ (n * (n - 1) / 2)` for the cyclic group of order
`2 ^ n`. -/
private theorem elementaryCount_zero_left (n : ℕ) :
    elementaryCount 0 n = 2 ^ (n * (n - 1) / 2) := by
  rw [elementaryCount, count_congr AddEquiv.uniqueProd, count_zmod_two_pow]
  norm_cast

/-- `elementaryCount m 0` is the count for `Fin m → ZMod 2`. -/
private theorem elementaryCount_zero_right (m : ℕ) :
    elementaryCount m 0 = count (Fin m → ZMod 2) := by
  have : Unique (ZMod (2 ^ 0)) := inferInstanceAs (Unique (ZMod 1))
  rw [elementaryCount, count_congr AddEquiv.prodUnique]

/-- The recurrence for `elementaryCount m (n + 1)`, by the number `k + 1` of elements of a cover
having an odd second coordinate. -/
private theorem elementaryCount_succ (m n : ℕ) :
    elementaryCount m (n + 1) = 2 ^ (m + n) * elementaryCount m n +
      ∑ k ∈ Finset.Icc 1 m,
        (2 ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
          2 ^ (k * (m - k)) * 2 ^ ((k + 1) * n) * elementaryCount (m - k) n := by
  classical
  have hodd (S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1)))) (hS : IsPerfectCover S) :
      ∃ k ≤ m, (S.filter (parity n ·.2 = 1)).card = k + 1 := by
    rcases Nat.eq_zero_or_eq_succ_pred (S.filter (parity n ·.2 = 1)).card with h0 | hk
    · -- Without odd elements, no subset has the sum `(0, 1)`.
      have h0' (x) (hx : x ∈ S) : parity n x.2 = 0 := (parity_ne_one_iff _).mp
        (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0) hx)
      obtain ⟨I, hI⟩ := Finset.card_pos.mp ((hS (0, 1)).symm ▸ Nat.one_pos)
      have h := congrArg (fun g => parity n g.2) (Finset.mem_filter.mp hI).2
      have h1 : parity n 1 = 1 := map_one (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2))
      simp only [Prod.snd_sum, map_sum, h1] at h
      rw [Finset.sum_eq_zero fun x _ => h0' x.1 x.2] at h
      exact (zero_ne_one h).elim
    · obtain ⟨A, W, -, hcard, hA, -⟩ := isTail_of_isPerfectCover hS hk
      refine ⟨_, ?_, hk⟩
      rw [← finrank_vectorSpan_of_isAffIndep hA hcard]
      exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun _).le
  have hsum : count ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1))) = ∑ k ∈ Finset.range (m + 1),
      Nat.card {S : Finset ((Fin m → ZMod 2) × ZMod (2 ^ (n + 1))) //
        IsPerfectCover S ∧ (S.filter (parity n ·.2 = 1)).card = k + 1} := by
    rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise
      (f := fun S => (S.filter (parity n ·.2 = 1)).card - 1) (t := Finset.range (m + 1))
      fun S hS => by
        obtain ⟨k, hk, h⟩ := hodd S (by simpa using hS)
        simp only [h, Finset.coe_range, Set.mem_Iio]
        omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun S _ => and_congr_right fun hS => ?_
    obtain ⟨j, -, hj⟩ := hodd S hS
    omega
  rw [elementaryCount, hsum, Nat.cast_sum, Finset.sum_range_eq_add_Ico _ m.succ_pos]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk =>
    card_isPerfectCover_filter_odd (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2))
  rw [card_isPerfectCover_filter_odd m.zero_le]
  simp [pow_add]

/-- For every `m` there is a nonzero rational polynomial `q` of degree `m` such that
`elementaryCount m n * 2 ^ m` is `2 ^ (m * n) * 2 ^ (n * (n - 1) / 2) * q(n)` for all `n`. -/
private theorem exists_poly_elementaryCount (m : ℕ) :
    ∃ q : Polynomial ℚ, q.natDegree = m ∧ q ≠ 0 ∧ ∀ n : ℕ,
      elementaryCount m n * 2 ^ m = 2 ^ (m * n) * 2 ^ (n * (n - 1) / 2) * q.eval (n : ℚ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  cases m with
  | zero =>
    exact ⟨1, Polynomial.natDegree_one, one_ne_zero, fun n => by simp [elementaryCount_zero_left]⟩
  | succ m =>
    choose! q hdeg hq hev using ih
    let c (k : ℕ) : ℚ := (2 ^ (m + 1) * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ (m + 1) - 2 ^ i)) /
      (k + 1).factorial * 2 ^ (k * (m + 1 - k)) / 2 ^ (m + 1 - k)
    let R : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (c k) * (q (m + 1 - k)).comp (Polynomial.X - 1)
    have hterm {k : ℕ} (hk : k ∈ Finset.Icc 1 (m + 1)) :
        (Polynomial.C (c k) * (q (m + 1 - k)).comp (Polynomial.X - 1)).natDegree ≤ m + 1 - k := by
      have := (Finset.mem_Icc.mp hk).1
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [(natDegree_leadingCoeff_comp_X_sub_one _).1, hdeg _ (by omega)]
    have hcoeff : R.coeff m ≠ 0 := by
      obtain ⟨hcdeg, hclead⟩ := natDegree_leadingCoeff_comp_X_sub_one (q m)
      rw [Polynomial.leadingCoeff, hcdeg, hdeg m m.lt_succ_self] at hclead
      have h1 : R.coeff m = c 1 * (q m).leadingCoeff := by
        change Polynomial.lcoeff ℚ m R = _
        rw [map_sum, Finset.sum_eq_single_of_mem 1 (by simp) fun k hk hk1 => ?_,
          Polynomial.lcoeff_apply, Nat.add_sub_cancel, Polynomial.coeff_C_mul, hclead]
        have := Finset.mem_Icc.mp hk
        exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm hk).trans_lt (by omega))
      have hpow : (2 : ℚ) ^ (m + 1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ one_lt_two m.succ_ne_zero).ne'
      rw [h1]
      refine mul_ne_zero ?_ (Polynomial.leadingCoeff_ne_zero.mpr (hq m m.lt_succ_self))
      simp [c, hpow]
    have hRdeg : R.natDegree = m := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((Polynomial.natDegree_sum_le _ _).trans ?_) hcoeff
      exact (Finset.fold_max_le _).mpr ⟨m.zero_le, fun k hk => (hterm hk).trans (by
        have := (Finset.mem_Icc.mp hk).1
        omega)⟩
    obtain ⟨Q, hQdeg, hQ0, hQ⟩ := exists_poly_backward_diff (R := R)
      (fun h => hcoeff (by rw [h, Polynomial.coeff_zero])) 0
      (elementaryCount (m + 1) 0 * 2 ^ (m + 1))
    refine ⟨Q, by rw [hQdeg, hRdeg], fun h => by simp [h] at hQdeg, fun n => ?_⟩
    induction n with
    | zero => simp [hQ0]
    | succ n ihn =>
      have hR : R.eval ((n + 1 : ℕ) : ℚ) =
          ∑ k ∈ Finset.Icc 1 (m + 1), c k * (q (m + 1 - k)).eval (n : ℚ) := by
        simp [R, Polynomial.eval_finsetSum, Polynomial.eval_comp]
      rw [elementaryCount_succ, Nat.triangle_succ, hQ, hR, Nat.cast_succ, add_sub_cancel_right,
        add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by linear_combination 2 ^ (m + 1 + n) * ihn)
        (Finset.sum_congr rfl fun k hk => ?_)
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      have h := hev (m + 1 - k) (by omega) n
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkm
      simp only [c, hj, Nat.add_sub_cancel_left] at h ⊢
      rw [eq_div_of_mul_eq (by positivity) h]
      field_simp
      ring

/-- **Perfect covers of $(\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n}$.** Write $C(K)$ for the number
of perfect covers of a group $K$, and for natural numbers $m$ and $n$ let
$b_{m,n} = C((\mathbb{Z}_2)^m \oplus \mathbb{Z}_{2^n})$. Then:
for every $m \ge 0$, $C((\mathbb{Z}_2)^m) \cdot m! = \prod_{i=0}^{m-1} (2^m - 2^i)$;
for all $m, n \ge 1$, writing $B_{m,k} = 2^m \prod_{i=0}^{k-1} (2^m - 2^i) / (k+1)!$ for
$1 \le k \le m$, we have $b_{m,n} = 2^{m+n-1} b_{m,n-1} +
\sum_{k=1}^{m} B_{m,k} \, 2^{k(m-k)} \, 2^{(k+1)(n-1)} \, b_{m-k,n-1}$;
and for every $m \ge 0$ there is a polynomial $q$ of degree $m$ with rational coefficients such
that $b_{m,n} = 2^{m(n-1)} \, 2^{n(n-1)/2} \, q(n)$ for all $n \ge 0$, where the power
$2^{m(n-1)}$ has an integer exponent (it is $2^{-m}$ at $n = 0$).

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 4
(`jis-2025-25.7.8-thm-4`). -/
public theorem count_elementary_prod_zmod_two_pow :
    (∀ m : ℕ, count (Fin m → ZMod 2) * m.factorial =
      ∏ i ∈ Finset.range m, (2 ^ m - 2 ^ i)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
        2 ^ (m + n - 1) * count ((Fin m → ZMod 2) × ZMod (2 ^ (n - 1))) +
          ∑ k ∈ Finset.Icc 1 m,
            (2 ^ m * ∏ i ∈ Finset.range k, ((2 : ℚ) ^ m - 2 ^ i)) / (k + 1).factorial *
              2 ^ (k * (m - k)) * 2 ^ ((k + 1) * (n - 1)) *
              count ((Fin (m - k) → ZMod 2) × ZMod (2 ^ (n - 1)))) ∧
    ∀ m : ℕ, ∃ q : Polynomial ℚ, q.natDegree = m ∧ ∀ n : ℕ,
      (count ((Fin m → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
        (2 : ℚ) ^ ((m : ℤ) * ((n : ℤ) - 1)) * 2 ^ (n * (n - 1) / 2) * q.eval (n : ℚ) := by
  refine ⟨count_elem_mul_factorial, fun m n hm hn => ?_, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact elementaryCount_succ (m + 1) n
  · obtain ⟨q, hdeg, -, hev⟩ := exists_poly_elementaryCount m
    refine ⟨q, hdeg, fun n => ?_⟩
    rw [show (m : ℤ) * ((n : ℤ) - 1) = ((m * n : ℕ) : ℤ) - (m : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div,
      eq_div_iff (by positivity)]
    exact hev n

/-! ### Part 4: Corollaries 25 and 26 -/

/-- The closed formula for `2 * cyclicCount n 1`. -/
private theorem cyclicCount_one (n : ℕ) :
    cyclicCount n 1 * 2 = 2 ^ n * 2 ^ (n * (n - 1) / 2) * (n + 2) := by
  induction n with
  | zero => rw [cyclicCount_comm, cyclicCount_zero]; norm_num
  | succ n ih =>
    have h := cyclicCount_succ_succ n.zero_le
    rw [cyclicCount_zero, cyclicCount_zero, Nat.triangle_succ, zero_add] at h
    rw [h, Nat.triangle_succ]
    push_cast
    linear_combination 2 ^ (n + 1) * ih

/-- The closed formula for `4 * cyclicCount n 2` when `n ≥ 1` (`hn`). -/
private theorem cyclicCount_two {n : ℕ} (hn : 1 ≤ n) :
    cyclicCount n 2 * 4 = 2 ^ (2 * n) * 2 ^ (n * (n - 1) / 2) * (n ^ 2 + 11 * n + 4) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := cyclicCount_one 2
    rw [cyclicCount_comm]
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have h := cyclicCount_succ_succ hn
    have h1 := cyclicCount_one (n + 1)
    simp only [Nat.reduceAdd] at h
    rw [Nat.triangle_succ] at h1
    rw [h, Nat.triangle_succ]
    push_cast at h1 ⊢
    linear_combination 2 ^ (n + 2) * ih + 4 * 2 ^ (n + 2) * h1 -
      6 * 2 ^ (2 * n + 2) * cyclicCount_one n

/-- The closed formula for `24 * cyclicCount n 3` when `n ≥ 2` (`hn`). -/
private theorem cyclicCount_three {n : ℕ} (hn : 2 ≤ n) :
    cyclicCount n 3 * 24 =
      2 ^ (3 * n) * 2 ^ (n * (n - 1) / 2) * (4 * n ^ 3 + 108 * n ^ 2 + 512 * n - 384) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := cyclicCount_two (n := 3) (by decide)
    rw [cyclicCount_comm]
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have h := cyclicCount_succ_succ hn
    have h2 := cyclicCount_two (n := n + 1) (by omega)
    simp only [Nat.reduceAdd] at h
    rw [Nat.triangle_succ] at h2
    rw [h, Nat.triangle_succ]
    push_cast at h2 ⊢
    linear_combination 2 ^ (n + 3) * ih + 12 * 2 ^ (n + 3) * h2 -
      18 * 2 ^ (2 * n + 4) * cyclicCount_two (n := n) (by omega)

/-- **Perfect covers of a cyclic 2-group times a cyclic group of order 2, 4 or 8.** Write
$C(K)$ for the number of perfect covers of a group $K$. For every $n \ge 0$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_2) = 2^{n-1} \, 2^{n(n-1)/2} \, (n + 2)$, where $2^{n-1}$
is an integer power of $2$ (equal to $1/2$ at $n = 0$). For every $n \ge 1$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_4) = 2^{2n-2} \, 2^{n(n-1)/2} \, (n^2 + 11n + 4)$.
For every $n \ge 2$,
$C(\mathbb{Z}_{2^n} \oplus \mathbb{Z}_8) =
2^{3n-3} \, 2^{n(n-1)/2} \, (4n^3 + 108n^2 + 512n - 384)/3$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 25
(`jis-2025-25.7.8-cor-25`). The record gives no range; the second identity fails at
`n = 0` (`C(ℤ₄) = 2`, formula `1`) and the third at `n = 0, 1` (`C(ℤ₈) = 8`, formula `-16`;
`C(ℤ₂ ⊕ ℤ₈) = 160`, formula `80`), matching Theorem 3's range `m ≥ n`. -/
public theorem count_zmod_two_pow_prod_small_special :
    (∀ n : ℕ, (count (ZMod (2 ^ n) × ZMod 2) : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 1) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) + 2)) ∧
    (∀ n : ℕ, 1 ≤ n → (count (ZMod (2 ^ n) × ZMod 4) : ℚ) =
      2 ^ (2 * n - 2) * 2 ^ (n * (n - 1) / 2) * ((n : ℚ) ^ 2 + 11 * n + 4)) ∧
    ∀ n : ℕ, 2 ≤ n → (count (ZMod (2 ^ n) × ZMod 8) : ℚ) =
      2 ^ (3 * n - 3) * 2 ^ (n * (n - 1) / 2) *
        ((4 * (n : ℚ) ^ 3 + 108 * n ^ 2 + 512 * n - 384) / 3) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have h := cyclicCount_one n
    rw [zpow_sub_one₀ two_ne_zero, zpow_natCast]
    change cyclicCount n 1 = _
    linear_combination h / 2
  · have h := cyclicCount_two hn
    rw [show 2 * n = 2 * n - 2 + 2 by omega, pow_add] at h
    change cyclicCount n 2 = _
    linear_combination h / 4
  · have h := cyclicCount_three hn
    rw [show 3 * n = 3 * n - 3 + 3 by omega, pow_add] at h
    change cyclicCount n 3 = _
    linear_combination h / 24

/-- `elementaryCount 1 n` is `cyclicCount n 1`. -/
private theorem elementaryCount_one (n : ℕ) : elementaryCount 1 n = cyclicCount n 1 := by
  rw [elementaryCount, cyclicCount, count_congr (AddEquiv.prodComm.trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.funUnique (Fin 1) (ZMod 2))))]
  rfl

/-- The closed formula for `4 * elementaryCount 2 n`. -/
private theorem elementaryCount_two (n : ℕ) :
    elementaryCount 2 n * 4 =
      2 ^ (2 * n) * 2 ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12) := by
  induction n with
  | zero =>
    have h := count_elem_mul_factorial 2
    norm_num [Finset.prod_range_succ] at h
    rw [elementaryCount_zero_right, show count (Fin 2 → ZMod 2) = 3 by omega]
    norm_num
  | succ n ih =>
    have h1 := cyclicCount_one n
    rw [← elementaryCount_one] at h1
    rw [elementaryCount_succ, Nat.triangle_succ]
    norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ, Nat.factorial,
      elementaryCount_zero_left]
    linear_combination 2 ^ (2 + n) * ih + 24 * 2 ^ (2 * n) * h1

/-- The closed formula for `8 * elementaryCount 3 n`. -/
private theorem elementaryCount_three (n : ℕ) :
    elementaryCount 3 n * 8 =
      2 ^ (3 * n) * 2 ^ (n * (n - 1) / 2) * (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
  induction n with
  | zero =>
    have h := count_elem_mul_factorial 3
    norm_num [Finset.prod_range_succ, Nat.factorial] at h
    rw [elementaryCount_zero_right, show count (Fin 3 → ZMod 2) = 28 by omega]
    norm_num
  | succ n ih =>
    have h1 := cyclicCount_one n
    rw [← elementaryCount_one] at h1
    rw [elementaryCount_succ, Nat.triangle_succ]
    norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ, Nat.factorial,
      elementaryCount_zero_left]
    linear_combination 2 ^ (3 + n) * ih + 224 * 2 ^ (2 * n) * elementaryCount_two n +
      896 * 2 ^ (3 * n) * h1

/-- **Perfect covers of an elementary abelian group of order 4 or 8 times a cyclic 2-group.**
Write $C(K)$ for the number of perfect covers of a group $K$. For every $n \ge 0$,
$C((\mathbb{Z}_2)^2 \oplus \mathbb{Z}_{2^n}) = 2^{2n-2} \, 2^{n(n-1)/2} \, (3n^2 + 13n + 12)$
and
$C((\mathbb{Z}_2)^3 \oplus \mathbb{Z}_{2^n}) =
2^{3n-3} \, 2^{n(n-1)/2} \, (28n^3 + 196n^2 + 392n + 224)$,
where $2^{2n-2}$ and $2^{3n-3}$ are integer powers of $2$ (fractional at $n = 0$).

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Corollary 26
(`jis-2025-25.7.8-cor-26`). The record's third identity, for `(ℤ₂)^4 ⊕ ℤ_{2^n}`, is
omitted: it fails as printed at `n = 1` (`C((ℤ₂)^5) = 83328`, formula `72328`). -/
public theorem count_elementary_two_three_prod_zmod :
    (∀ n : ℕ, (count ((Fin 2 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (2 * (n : ℤ) - 2) * 2 ^ (n * (n - 1) / 2) * (3 * (n : ℚ) ^ 2 + 13 * n + 12)) ∧
    ∀ n : ℕ, (count ((Fin 3 → ZMod 2) × ZMod (2 ^ n)) : ℚ) =
      (2 : ℚ) ^ (3 * (n : ℤ) - 3) * 2 ^ (n * (n - 1) / 2) *
        (28 * (n : ℚ) ^ 3 + 196 * n ^ 2 + 392 * n + 224) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := elementaryCount_two n
    rw [show 2 * (n : ℤ) - 2 = ((2 * n : ℕ) : ℤ) - (2 : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    change elementaryCount 2 n = _
    linear_combination h / 4
  · have h := elementaryCount_three n
    rw [show 3 * (n : ℤ) - 3 = ((3 * n : ℕ) : ℤ) - (3 : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    change elementaryCount 3 n = _
    linear_combination h / 8

end

end MetaMathlibExt
