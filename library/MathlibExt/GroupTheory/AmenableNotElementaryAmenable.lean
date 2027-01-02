/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvable

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.GroupTheory.SimpleIntermediateGrowth.SimpleQuotient

/-!
# An amenable group that is not elementary amenable (Kourovka Notebook Problem 8.6)

The Følner condition `IsAmenable` does not imply the inductive predicate `IsElementaryAmenable` of
`MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvable`. The group `baseGroup` of
`MathlibExt.GroupTheory.SimpleIntermediateGrowth.TileGroupGrowth`, a finitely generated group of
permutations of a self-similar line of tiles, satisfies the former, because it has a finite
generating family of subexponential growth. It does not satisfy the latter, because it has an
infinite simple quotient, while every finitely generated simple quotient of an elementary amenable
group is finite.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 8.6 (not read; unverified). UnsolvedMath
record UM-00700458 (`KOU-8.6`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmenableNotElementaryAmenableKourovka8Problem6Wanted

open MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvableKourovka16Problem52Wanted
  (IsElementaryAmenable)

/-- **Kourovka Problem 8.6, as a proposition.** For every group $G$, the Følner condition holds for
$G$ if and only if $G$ is elementary amenable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 8.6, posed by R. I. Grigorchuk after
M. M. Day (not read; unverified). -/
def amenableIffElementaryAmenable : Prop :=
  ∀ (G : Type) [Group G], IsAmenable G ↔ IsElementaryAmenable G

open Function
open scoped Pointwise symmDiff

/-! ### Simple sections of elementary amenable groups -/

/-- A finitely generated simple quotient `f : K → Q` of a subgroup `i : K → G` of an elementary
amenable group is finite. -/
private theorem finite_of_simple_section {G : Type} [Group G] (hG : IsElementaryAmenable G) :
    ∀ {K Q : Type} [Group K] [Group Q] (i : K →* G) (f : K →* Q), Injective i → Surjective f →
      IsMulFG Q → IsSimpleGroup Q → Finite Q := by
  induction hG with
  | of_finite G =>
    intro K Q _ _ i f hi hf _ _
    have := Finite.of_injective i hi
    exact Finite.of_surjective f hf
  | of_comm G h =>
    intro K Q _ _ i f hi hf _ hs
    let : CommGroup Q := { ‹Group Q› with
      mul_comm := hf.forall₂.mpr fun x y ↦ by
        rw [← map_mul, ← map_mul, hi (show i (x * y) = i (y * x) by rw [map_mul, map_mul, h])] }
    exact IsSimpleGroup.finite
  | of_mulEquiv e _ ih =>
    intro K Q _ _ i f hi hf
    exact ih (e.symm.toMonoidHom.comp i) f (e.symm.injective.comp hi) hf
  | subgroup L _ ih =>
    intro K Q _ _ i f hi hf
    exact ih (L.subtype.comp i) f (L.subtype_injective.comp hi) hf
  | quotient N _ ih =>
    intro K Q _ _ i f hi hf
    let q := QuotientGroup.mk' N
    let e := (MonoidHom.ofInjective hi).symm
    exact ih (i.range.comap q).subtype ((f.comp e.toMonoidHom).comp (q.subgroupComap i.range))
      (Subgroup.subtype_injective _) ((hf.comp e.surjective).comp
        (q.subgroupComap_surjective _ (QuotientGroup.mk'_surjective N)))
  | extension N _ _ ihN ihQ =>
    intro K Q _ _ i f hi hf hQ hs
    let M := N.comap i
    have : (M.map f).Normal := Subgroup.Normal.map inferInstance f hf
    rcases this.eq_bot_or_eq_top with h | h
    · have hM : M ≤ f.ker := (Subgroup.map_eq_bot_iff M).mp h
      exact ihQ (QuotientGroup.map M N i le_rfl) (QuotientGroup.lift M f hM)
        ((QuotientGroup.map_injective_iff ..).mpr le_rfl)
        (QuotientGroup.lift_surjective_of_surjective _ _ hf hM) hQ hs
    · exact ihN ((i.comp M.subtype).codRestrict N fun x ↦ x.2) (f.comp M.subtype)
        (fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h)))
        (by rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, M.range_subtype, h]) hQ hs
  | @directedUnion G _ S hd _ hS ih =>
    intro K Q _ _ i f hi hf _ hs
    classical
    obtain ⟨T, hT⟩ := Group.exists_of_isMulFG Q
    choose r hr using hf
    obtain ⟨H, hHS, hH⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun H : Subgroup G ↦ (H : Set G)) (s := T.image fun q ↦ i (r q))
      ((hS 1).imp fun _ h ↦ h.1) hd fun g _ ↦ by simpa using hS g
    let M := H.comap i
    refine ih H hHS ((i.comp M.subtype).codRestrict H fun x ↦ x.2) (f.comp M.subtype)
      (fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h))) ?_ inferInstance hs
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← hT, Subgroup.closure_le]
    exact fun q hq ↦ ⟨⟨r q, hH (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))⟩, hr q⟩

/-! ### Amenability from subexponential growth -/

/-- A group with a finite generating family `P` is amenable if, for every real `c > 1`, the growth
function of `P` is at most `c ^ n` for all large enough `n`. -/
private theorem isAmenable_of_subexponential {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι)
    (hP : ∀ c : ℝ, 1 < c → ∀ᶠ n in Filter.atTop, (P.growth n : ℝ) ≤ c ^ n) : IsAmenable G := by
  intro K ε hε
  classical
  have (n : ℕ) := P.finite_wordLength_le n
  let B (n : ℕ) : Finset G := {g | P.wordLength g ≤ n}.toFinite.toFinset
  have hB {n : ℕ} {g : G} : g ∈ B n ↔ P.wordLength g ≤ n := by simp [B]
  have hcard (n : ℕ) : (B n).card = P.growth n := by
    rw [← Nat.card_eq_card_finite_toFinset]; rfl
  have hne (n : ℕ) : (B n).Nonempty := ⟨1, hB.mpr (by simp)⟩
  let r := K.sup P.wordLength + 1
  by_contra! hno
  -- Without a Følner set among the balls, each increase of the radius by `r` multiplies their size
  -- by at least `1 + ε / 2`.
  have hstep (n : ℕ) : (1 + ε / 2) * (B n).card ≤ (B (n + r)).card := by
    obtain ⟨s, hs, hle⟩ := hno (B n) (hne n)
    rw [le_div_iff₀ (by exact_mod_cast (hne n).card_pos), Finset.symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
      Finset.card_sdiff_comm (Finset.card_smul_finset s (B n)).symm] at hle
    have hsub : s • B n ∪ B n ⊆ B (n + r) := by
      refine Finset.union_subset (fun g hg ↦ ?_) fun g hg ↦ hB.mpr ((hB.mp hg).trans (by omega))
      obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.mp hg
      have := Finset.le_sup (f := P.wordLength) hs
      exact hB.mpr ((P.wordLength_mul_le s h).trans (by have := hB.mp hh; omega))
    have h := Finset.card_le_card hsub
    rw [← Finset.card_sdiff_add_card] at h
    have h' : (((s • B n \ B n).card + (B n).card : ℕ) : ℝ) ≤ (B (n + r)).card :=
      Nat.cast_le.mpr h
    push_cast at h' hle
    linarith
  have hpow (n : ℕ) : (1 + ε / 2) ^ n ≤ (B (n * r)).card := by
    induction n with
    | zero => simpa using (hne 0).card_pos
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep _)
  -- The growth is at most `(d ^ (1 / r)) ^ n` for large `n`, where `d ^ 2 = 1 + ε / 2`.
  let d := √(1 + ε / 2)
  have hd : 1 < d := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (hP _ (Real.one_lt_rpow hd (show 0 < (r : ℝ)⁻¹ by positivity)))
  have hnr : n ≤ (n + 1) * r := n.le_succ.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h := (hpow (n + 1)).trans ((hcard _).symm ▸ hn _ hnr)
  rw [mul_comm (n + 1) r, pow_mul, Real.rpow_inv_natCast_pow (by positivity) (by omega),
    ← Real.sq_sqrt (show 0 ≤ 1 + ε / 2 by positivity), ← pow_mul, mul_comm 2, pow_mul, sq] at h
  exact h.not_gt (lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ hd n.succ_ne_zero))

/-! ### A group of subexponential growth with an infinite simple quotient -/

open SimpleIntermediateGrowth

private theorem baseGroup_not_isElementaryAmenable : ¬ IsElementaryAmenable baseGroup := by
  classical
  intro h
  obtain ⟨D, -, hD⟩ := exists_many_short_elements
  have : Nontrivial baseGroup := by
    obtain ⟨F, hF, -⟩ := hD 0
    exact Set.nontrivial_of_nontrivial
      (Finset.one_lt_card_iff_nontrivial.mp (show 1 < F.card by omega))
  obtain ⟨N, _, hN⟩ := exists_isSimpleGroup_quotient (Finset.univ.image baseGen.val)
    (by simpa using baseGen.closure_eq_top)
  have : IsMulFG baseGroup := baseGen.fg
  have : Finite (baseGroup ⧸ N) :=
    finite_of_simple_section h (.id _) (QuotientGroup.mk' N) injective_id
      (QuotientGroup.mk'_surjective N) inferInstance hN
  obtain ⟨⟨u, a⟩, ha⟩ : ∃ i, baseGen.val i ∉ N := by
    by_contra! hc
    refine QuotientGroup.nontrivial_iff.mp hN.toNontrivial (top_le_iff.mp ?_)
    rw [← baseGen.closure_eq_top, Subgroup.closure_le]
    exact Set.range_subset_iff.mpr hc
  -- The quotient by `N` contains at least `2 ^ 2 ^ j` elements for every `j`.
  obtain ⟨j, hj⟩ := exists_lt_two_pow_two_pow (Nat.card (baseGroup ⧸ N)) 1
  obtain ⟨F, hF, hF'⟩ := hD j
  have := Nat.card_le_card_of_injective
    (fun x : F ↦ QuotientGroup.mk' N (conjBase u x.1)) fun x y e ↦
    have ⟨_, hk⟩ := (hF' x.1 x.2).2
    have ⟨_, hk'⟩ := (hF' y.1 y.2).2
    Subtype.ext (mk_conjBase_injOn ha hk hk' e)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  rw [one_pow, mul_one] at hj
  omega

/-- **The answer to Kourovka Problem 8.6 is negative.** The Følner condition is not equivalent to
elementary amenability: some group has exactly one of these two properties.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 8.6 (not read; unverified); resolution:
R. I. Grigorchuk, On the Milnor problem of group growth, Soviet Math. Dokl. 28 (1983), 23-26. -/
public theorem amenableIffElementaryAmenable_refuted : ¬ amenableIffElementaryAmenable := fun h ↦
  baseGroup_not_isElementaryAmenable
    ((h baseGroup).mp (isAmenable_of_subexponential baseGen fun _ ↦ subexponential_baseGen))

end MathlibExt.GroupTheory.AmenableNotElementaryAmenableKourovka8Problem6Wanted
