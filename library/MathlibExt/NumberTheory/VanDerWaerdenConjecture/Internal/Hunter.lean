/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Pitch

/-!
# Van der Waerden's conjecture: Hunter's theorem and the tail

Primitive number fields of small discriminant have generators all of whose conjugates are small,
by Minkowski's convex body theorem; and the tail of the sieve in high degree.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter
open MathlibExt.NumberTheory.VanDerWaerdenConjectureWanted.vanDerWaerdenConjecture (E)

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL
section Hunter

open Module NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped IntermediateField ENNReal NNReal

variable {F : Type} [Field F] [NumberField F]

private lemma outside_bot (a : 𝓞 F) (ha : a ≠ 0) (w : InfinitePlace F)
    (h : |(w.embedding a).re| < 1) : (a : F) ∉ (⊥ : IntermediateField ℚ F) := by
  intro hb
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hb
  let φ : ℚ →ₐ[ℤ] F := IsScalarTower.toAlgHom ℤ ℚ F
  have hi : IsIntegral ℤ q := (isIntegral_algHom_iff φ φ.injective).mp (by
    change IsIntegral ℤ (algebraMap ℚ F q)
    rw [hq]; exact a.isIntegral_coe)
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← IsScalarTower.algebraMap_apply, eq_intCast] at hq
  have hz : z ≠ 0 := by
    intro he
    apply ha
    apply RingOfIntegers.ext
    rw [← hq, he]; simp
  rw [← hq, map_intCast, Complex.intCast_re] at h
  exact h.not_ge (by exact_mod_cast Int.one_le_abs hz)

open scoped Classical in
private lemma body_weight (w₀ : InfinitePlace F) {B c : ℝ≥0} (hb : 1 ≤ B)
    (h : c ^ w₀.mult * B = B ^ w₀.mult) :
    (∏ w : InfinitePlace F, (if w = w₀ then c else B) ^ w.mult) =
      B ^ (Module.finrank ℚ F - 1) := by
  classical
  have hsum := Finset.add_sum_erase Finset.univ (fun w : InfinitePlace F ↦ w.mult)
    (Finset.mem_univ w₀)
  rw [sum_mult_eq] at hsum
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀), ite_eq_left rfl]
  have he : (∏ w ∈ Finset.univ.erase w₀, (if w = w₀ then c else B) ^ w.mult) =
      B ^ (∑ w ∈ Finset.univ.erase w₀, w.mult) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun w hw ↦ by rw [ite_eq_right (Finset.mem_erase.mp hw).1]
  rw [he]
  have hm : 0 < w₀.mult := by unfold InfinitePlace.mult; split <;> decide
  apply mul_right_cancel₀ (zero_lt_one.trans_le hb).ne'
  rw [mul_right_comm, h, ← pow_add, hsum, ← pow_succ, Nat.sub_add_cancel (by omega)]

open scoped Classical in
private lemma small_nonrational (F : Type) [Field F] [NumberField F] {B : ℝ≥0} (hb : 1 ≤ B)
    (hvol : minkowskiBound F 1 < (↑(B ^ (Module.finrank ℚ F - 1)) : ℝ≥0∞)) :
    ∃ a : 𝓞 F, (a : F) ∉ (⊥ : IntermediateField ℚ F) ∧
      ∀ w : InfinitePlace F, w a ≤ 2 * (B : ℝ) := by
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have body_bound {C c : ℝ≥0} (hC : 1 ≤ C) (hc : c ^ w₀.mult * B = B ^ w₀.mult) :
      minkowskiBound F 1 < (C : ℝ≥0∞) *
        ↑(∏ w : InfinitePlace F, (if w = w₀ then c else B) ^ w.mult) := by
    rw [body_weight w₀ hb hc]
    exact hvol.trans_le (le_mul_of_one_le_left' (by exact_mod_cast hC))
  rcases isReal_or_isComplex w₀ with hw | hw
  · let f (w : InfinitePlace F) : ℝ≥0 := if w = w₀ then 1 else B
    have h : minkowskiBound F 1 < MeasureTheory.volume (convexBodyLT F f) := by
      rw [convexBodyLT_volume]
      refine body_bound (one_le_convexBodyLTFactor F) ?_
      rw [show w₀.mult = 1 from mult_isReal ⟨w₀, hw⟩, one_pow, one_mul, pow_one]
    obtain ⟨a, ha, hlt⟩ := exists_ne_zero_mem_ringOfIntegers_lt F h
    refine ⟨a, outside_bot a ha w₀ ?_, fun w ↦ ?_⟩
    · refine (Complex.abs_re_le_norm _).trans_lt ?_
      rw [norm_embedding_eq]; simpa [f] using hlt w₀
    · have ht := hlt w
      unfold f at ht
      split at ht <;> norm_num at ht <;> linarith
  · let f (w : InfinitePlace F) : ℝ≥0 := if w = w₀ then NNReal.sqrt B else B
    let w' : {w : InfinitePlace F // IsComplex w} := ⟨w₀, hw⟩
    have h : minkowskiBound F 1 < MeasureTheory.volume (convexBodyLT' F f w') := by
      rw [convexBodyLT'_volume]
      refine body_bound (one_le_convexBodyLT'Factor F) ?_
      rw [show w₀.mult = 2 from mult_isComplex w', NNReal.sq_sqrt, sq]
    obtain ⟨a, ha, hlt, hr, hi⟩ := exists_ne_zero_mem_ringOfIntegers_lt' F w' h
    refine ⟨a, outside_bot a ha w₀ hr, fun w ↦ ?_⟩
    by_cases he : w = w₀
    · subst w
      have hi' : |(w₀.embedding a).im| < (B : ℝ) := by
        simpa [f, w', ← NNReal.coe_pow] using hi
      have hr' : |(w₀.embedding a).re| < 1 := hr
      rw [← norm_embedding_eq]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    · have hl : w a < (B : ℝ) := by simpa [f, he] using hlt w he
      linarith

/-- Every element of `F` outside `ℚ` generates `F` over `ℚ`. -/
def primitiveField (F : Type) [Field F] [NumberField F] :=
  ∀ y : F, y ∉ (⊥ : IntermediateField ℚ F) → ℚ⟮y⟯ = ⊤

private lemma fibre_block (f : R p → K) (hf : ∀ (σ : G) x, f (restrictPerm p σ • x) = σ (f x))
    (x : R p) : IsBlock (imageGroup p) {y | f y = f x} := by
  let lift := surjInv (restrictPerm_surj p)
  have equivariant (g : imageGroup p) (y : R p) : f (g • y) = lift g • f y := by
    simpa only [lift, surjInv_eq] using! hf (lift g) y
  exact IsBlock.preimage (MulActionHom.mk f equivariant) (IsBlock.singleton (a := f x))

/-- If the Galois group of `p` acts primitively on its roots, `p ∈ fromField F n H` and `[F : ℚ] =
n`, then `F` is primitive. -/
lemma primitiveField_of_fromField (hprim : IsPreprimitive (imageGroup p) (R p))
    (hp : p ∈ fromField F n H) (hd : Module.finrank ℚ F = n) : primitiveField F := by
  classical
  obtain ⟨hp, x, hx, hgen⟩ := hp
  let ev : (F →ₐ[ℚ] K) → R p := fun φ ↦ ⟨φ x, mem_rootSet.mpr ⟨hp.2.1.ne_zero,
    by rw [aeval_algHom_apply, hx, map_zero]⟩⟩
  have he : Bijective ev := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card, hd, root_card hp]
    refine ⟨fun φ ψ h ↦ AlgHom.ext_of_adjoin_eq_top hgen ?_, rfl⟩
    rintro z (rfl : z = x)
    exact congrArg Subtype.val h
  let e := Equiv.ofBijective ev he
  intro y hy
  let f : R p → K := fun r ↦ e.symm r y
  have hf (σ : G) (r : R p) : f (restrictPerm p σ • r) = σ (f r) := by
    have ha : e.symm (restrictPerm p σ • r) = σ.toAlgHom.comp (e.symm r) := by
      apply e.symm_apply_eq.mpr
      apply Subtype.ext
      rw [restrictPerm_val]
      exact congrArg σ (congrArg Subtype.val (e.apply_symm_apply r)).symm
    unfold f
    rw [ha]; rfl
  let φ : F →ₐ[ℚ] K := IsAlgClosed.lift
  rcases hprim.isTrivialBlock_of_isBlock (fibre_block f hf (e φ)) with hsub | hall
  · apply (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (fun _ ↦ IsAlgClosed.splits _) y φ).mpr
    intro ψ hψ
    apply e.injective
    apply hsub (show f (e φ) = f (e φ) from rfl)
    change f (e ψ) = f (e φ)
    simpa only [f, e.symm_apply_apply] using hψ.symm
  · have hfix (σ : G) : σ (f (e φ)) = f (e φ) := by
      rw [← hf]
      exact Set.eq_univ_iff_forall.mp hall _
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (f (e φ))).mpr hfix
    exfalso
    refine hy (IntermediateField.mem_bot.mpr ⟨q, φ.injective ((φ.commutes q).trans ?_)⟩)
    simpa only [f, e.symm_apply_apply] using! hq

private lemma minkowski_of_discr (F : Type) [Field F] [NumberField F] {B : ℝ≥0}
    (hd : NNReal.sqrt ‖NumberField.discr F‖₊ * 2 ^ Module.finrank ℚ F <
      B ^ (Module.finrank ℚ F - 1)) :
    minkowskiBound F 1 < (↑(B ^ (Module.finrank ℚ F - 1)) : ℝ≥0∞) := by
  classical
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr hd)
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
    ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  exact mul_le_of_le_one_left' (pow_le_one₀ (by positivity) (by simp))

/-- If `F` is primitive, `B ≥ 1` and `√|D_F| 2 ^ [F : ℚ] < B ^ ([F : ℚ] - 1)`, then some algebraic
integer generating `F` has all its complex embeddings of absolute value at most `2 B`. -/
lemma hunter (hprim : primitiveField F) {B : ℝ≥0} (hb : 1 ≤ B)
    (hd : NNReal.sqrt ‖NumberField.discr F‖₊ * 2 ^ Module.finrank ℚ F <
      B ^ (Module.finrank ℚ F - 1)) :
    ∃ x : F, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 2 * (B : ℝ) := by
  obtain ⟨a, ha, h⟩ := small_nonrational F hb (minkowski_of_discr F hd)
  exact ⟨a, a.isIntegral_coe, hprim _ ha, (InfinitePlace.le_iff_le _ _).mp h⟩

/-- The number `Y ^ (n - i) 2 ^ n`. -/
def side (n : ℕ) (Y : ℝ) (i : Fin (n + 1)) := Y ^ (n - i.val) * (2 : ℝ) ^ n

/-- The integer polynomials of degree at most `n` whose coefficient of degree `i` has absolute value
at most `side n Y i` for each `i ≤ n`. -/
def profiles (n : ℕ) (Y : ℝ) : Set ℤ[X] :=
  {q | q.natDegree ≤ n ∧ ∀ i : Fin (n + 1), |(q.coeff i : ℝ)| ≤ side n Y i}

/-- The binomial coefficient `(n + 1).choose 2`. -/
abbrev weight (n : ℕ) : ℕ := (n + 1).choose 2

private def dataSet (n : ℕ) (Y : ℝ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (-⌊side n Y i⌋) ⌊side n Y i⌋

private lemma profile_data (n : ℕ) (Y : ℝ) : (profiles n Y).Finite ∧
    (profiles n Y).ncard ≤ (dataSet n Y).card := by
  let code : profiles n Y → ↥(dataSet n Y) := fun q ↦ ⟨fun i ↦ q.val.coeff i,
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr
      (by rw [Int.cast_abs]; exact q.property.2 i)))⟩
  have hi : Injective code := by
    intro p q he
    apply Subtype.ext
    ext i
    by_cases h : i ≤ n
    · exact congrArg (fun z ↦ z.val ⟨i, by omega⟩) he
    · rw [coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (by omega))]
  refine ⟨Finite.of_injective _ hi, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective code hi

/-- For `Y ≥ 1`, `profiles n Y` has at most `(3 2 ^ n) ^ (n + 1) Y ^ weight n` elements. -/
lemma profiles_card (n : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    ((profiles n Y).ncard : ℝ) ≤ (3 * (2 : ℝ) ^ n) ^ (n + 1) * Y ^ (weight n) := by
  have hw : (∑ i : Fin (n + 1), (n - i.val)) = weight n := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - i) (n + 1)]
    simpa [weight, Nat.choose_two_right] using (Finset.sum_range_reflect (fun i ↦ i) (n + 1)).trans
      (Finset.sum_range_id (n + 1))
  refine (Nat.cast_le.mpr (profile_data n Y).2).trans ?_
  rw [dataSet, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ ≤ ∏ i : Fin (n + 1), ((3 * (2 : ℝ) ^ n) * Y ^ (n - i.val)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ?_
      intro i _
      have h : 1 ≤ side n Y i := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy)
        (one_le_pow₀ (by norm_num))
      have h' : 0 ≤ ⌊side n Y i⌋ := Int.floor_nonneg.mpr (by linarith)
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      have ht := Int.floor_le (side n Y i)
      unfold side at *
      linarith
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hw]

attribute [local instance] field_nf

/-- The primitive subfields `E` of `ℂ` of degree `n` with `√|D_E| 2 ^ n < B ^ (n - 1)`. -/
def smallFields (n : ℕ) (B : ℝ≥0) : Set NF :=
  {E | Module.finrank ℚ E.val = n ∧ primitiveField E.val ∧
    NNReal.sqrt ‖NumberField.discr E.val‖₊ * 2 ^ n < B ^ (n - 1)}

private lemma profile_generator {B : ℝ≥0} (hb : 1 ≤ B) {E : NF} (hE : E ∈ smallFields n B) :
    ∃ q ∈ profiles n (2 * B), ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯ := by
  classical
  obtain ⟨hd, hp, hv⟩ := hE
  obtain ⟨x, hx, hgen, hx'⟩ := hunter hp hb (by rwa [hd])
  have hn : (minpoly ℤ x).natDegree = n := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, (minpoly.monic hx).natDegree_map] at hgen
    exact hgen.trans hd
  refine ⟨minpoly ℤ x, ⟨hn.le, ?_⟩, (x : ℂ), ?_, ?_⟩
  · intro i
    have hc : ∀ z ∈ ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots, ‖z‖ ≤ 2 * (B : ℝ) := by
      intro z hz
      rw [← Multiset.mem_toFinset] at hz
      obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly E.val ℂ x).symm.subset hz
      exact hx' φ
    have hh := coeff_le_of_roots_le i.val (minpoly.monic (Algebra.IsSeparable.isIntegral ℚ x))
      (IsAlgClosed.splits _) hc
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, (minpoly.monic hx).natDegree_map, hn,
      Polynomial.map_map, coeff_map, eq_intCast, Complex.norm_intCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow n i.val)
      (by positivity))
  · exact mem_rootSet.mpr ⟨minpoly.ne_zero hx,
      (aeval_algebraMap_eq_zero_iff ℂ x _).mpr (minpoly.aeval ℤ x)⟩
  · have he := congrArg (IntermediateField.lift (F := E.val)) hgen
    rw [IntermediateField.lift_adjoin, Set.image_singleton, IntermediateField.lift_top] at he
    exact he.symm

/-- For finite `S`, if `(T i).ncard ≤ B` in an ordered semiring for every `i ∈ S`, then
`S.ncard * B` bounds the `ncard` of the union over `S`. -/
private lemma ncard_biUnion_bound {ι α A : Type} [s : Semiring A] [o : PartialOrder A]
    [ord : IsOrderedRing A] {S : Set ι} (hS : S.Finite) (T : ι → Set α) {B : A}
    (h : ∀ i ∈ S, ((T i).ncard : A) ≤ B) : ((⋃ i ∈ S, T i).ncard : A) ≤ S.ncard * B := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  have hu : (⋃ i ∈ S, T i) = ⋃ i ∈ hS.toFinset, T i := by simp
  rw [hu]
  refine (Nat.mono_cast (hS.toFinset.set_ncard_biUnion_le T)).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i (hS.mem_toFinset.mp hi)

/-- If `Q` is a finite set of integer polynomials of degree at most `n` and each `E ∈ U` is `ℚ⟮z⟯`
for some `q ∈ Q` and `z ∈ q.rootSet ℂ`, then `U` is finite with at most `|Q| n` elements. -/
lemma field_pool_count {Q : Set ℤ[X]} (hf : Q.Finite) (hdeg : ∀ q ∈ Q, q.natDegree ≤ n)
    {U : Set NF} (hU : ∀ E ∈ U, ∃ q ∈ Q, ∃ z ∈ q.rootSet ℂ, E.val = ℚ⟮z⟯) :
    U.Finite ∧ U.ncard ≤ Q.ncard * n := by
  classical
  let T := ⋃ q ∈ Q, q.rootSet ℂ
  have ht : T.Finite := hf.biUnion fun _ _ ↦ Set.toFinite _
  have hc : T.ncard ≤ Q.ncard * n :=
    ncard_biUnion_bound hf (fun q ↦ q.rootSet ℂ) (B := n) fun q hq ↦
      (q.ncard_rootSet_le ℂ).trans (hdeg q hq)
  let f : ℂ → IntermediateField ℚ ℂ := fun z ↦ ℚ⟮z⟯
  have hs : Set.MapsTo (fun E : NF ↦ E.val) U (f '' T) := by
    intro E hE
    obtain ⟨q, hq, z, hz, he⟩ := hU E hE
    exact ⟨z, Set.mem_iUnion₂.mpr ⟨q, hq, hz⟩, he.symm⟩
  exact ⟨(ht.image f).of_injOn hs Subtype.val_injective.injOn,
    (Set.ncard_le_ncard_of_injOn _ hs Subtype.val_injective.injOn (ht.image f)).trans
      ((Set.ncard_image_le ht).trans hc)⟩

/-- For `B ≥ 1`, `smallFields n B` is finite with at most `n` times as many elements as `profiles n
(2 B)`. -/
lemma fields_generated (n : ℕ) {B : ℝ≥0} (hb : 1 ≤ B) :
    (smallFields n B).Finite ∧
    (smallFields n B).ncard ≤ (profiles n (2 * B)).ncard * n := by
  exact field_pool_count (profile_data n (2 * B)).1 (fun _ hq ↦ hq.1)
    fun _ hE ↦ profile_generator hb hE

/-- The polynomials of `fromField E n H` for the fields `E` of `smallFields n B`. -/
def light (n H : ℕ) (B : ℝ≥0) := ⋃ E ∈ smallFields n B, fromField E.val n H

private lemma light_bound (n : ℕ) (hH : 1 ≤ H) {B : ℝ≥0} (hb : 1 ≤ B)
    {k : ℕ} {A : ℝ} (ha : 1 ≤ A) (hat : (n + 1 : ℝ) * H ≤ A ^ k) :
    ((light n H B).ncard : ℝ) ≤ ((3 * (2 : ℝ) ^ n) ^ (n + 1) * (2 * (B : ℝ)) ^ (weight n) * n) *
      (((k : ℝ) + 1) ^ n * (30 * ((2 * A) ^ n * ((n + 1 : ℝ) * H)))) := by
  obtain ⟨hf, hc⟩ := fields_generated n hb
  refine (ncard_biUnion_bound hf (fun E ↦ fromField E.val n H)
    (fun E he ↦ fromField_card E.val he.1 hH ha hat)).trans ?_
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (profiles_card n
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hb))) (Nat.cast_nonneg _)

/-- The number `H ^ (1 / (n - 1) + 1 / (100 n ^ 2))`. -/
def lightScale (n H : ℕ) : ℝ≥0 := (H : ℝ≥0) ^ ((1 / ((n : ℝ) - 1)) + 1 / (100 * n ^ 2) : ℝ)

/-- The number `(n + 1) H ^ (1 / (100 n))`. -/
def packScale (n H : ℕ) : ℝ := ((n : ℝ) + 1) * (H : ℝ) ^ ((↑(100 * n : ℕ) : ℝ)⁻¹)

private lemma weight_ineq (hn : 7 ≤ n) :
    ((1 / ((n : ℝ) - 1)) + 1 / (100 * n ^ 2)) * (weight n : ℝ) +
      ((↑(100 * n : ℕ) : ℝ)⁻¹) * n + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : (weight n : ℝ) * 2 = (n + 1 : ℝ) * n := by
    have hw' : weight n * 2 = (n + 1) * n := by
      simpa [weight, Nat.choose_two_right, Finset.sum_range_id] using
        Finset.sum_range_id_mul_two (n + 1)
    exact_mod_cast hw'
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : (1 / ((n : ℝ) - 1)) * (weight n : ℝ) + 1 / 4 ≤ (n : ℝ) - 2 := by
    have hpos : 0 < (n : ℝ) - 1 := by linarith
    rw [← le_sub_iff_add_le, one_div, inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have h₂ : 1 / (100 * (n : ℝ) ^ 2) * (weight n : ℝ) ≤ 1 / 100 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have h₃ : (100 * (n : ℝ))⁻¹ * n = 1 / 100 := by field_simp
  rw [add_mul, h₃]
  linarith

private lemma light_isBigO (hn : 7 ≤ n) :
    (fun H ↦ ((light n H (lightScale n H)).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  let C := ((3 * (2 : ℝ) ^ n) ^ (n + 1) * 2 ^ (weight n) * n) *
      (((↑(100 * n : ℕ) : ℝ) + 1) ^ n * (30 * ((2 * (n + 1 : ℝ)) ^ n * (n + 1))))
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ (n : ℝ) - 1 := by linarith
  have hb : 1 ≤ lightScale n H := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, lightScale, NNReal.coe_rpow, NNReal.coe_natCast]
    exact Real.one_le_rpow hH' (by positivity)
  have ha : 1 ≤ packScale n H := one_le_mul_of_one_le_of_one_le (by simp)
    (Real.one_le_rpow hH' (by positivity))
  have hat : (n + 1 : ℝ) * H ≤ packScale n H ^ (100 * n) := by
    rw [packScale, mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by omega)) (by positivity)
  refine (light_bound n hH hb ha hat).trans ?_
  let d :=
    ((1 / ((n : ℝ) - 1)) + 1 / (100 * n ^ 2)) * (weight n : ℝ) + ((↑(100 * n : ℕ) : ℝ)⁻¹) * n + 1
  calc
    _ = C * (H : ℝ) ^ d := by
      unfold C d lightScale packScale
      rw [NNReal.coe_rpow, NNReal.coe_natCast]
      conv_rhs =>
        rw [Real.rpow_add (by positivity : 0 < (H : ℝ)),
          Real.rpow_add (by positivity : 0 < (H : ℝ)), Real.rpow_one,
          Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast (by positivity)]
      simp only [mul_pow]
      ring
    _ ≤ C * (H : ℝ) ^ ((n - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH' (weight_ineq hn)) (by unfold C; positivity)
    _ = _ := by rw [Real.rpow_natCast]

end Hunter

/-- For `n ≥ 7`, the polynomials of `rest n H N k D` outside `light n H (lightScale n H)`, and `rest
n H N k D` itself for smaller `n`. -/
def tailSet (n H N k D : ℕ) :=
  if 7 ≤ n then rest n H N k D \ light n H (lightScale n H) else rest n H N k D

attribute [local instance] field_nf

/-- If `n ≥ 7`, `p ∈ tailSet n H N k D` and `p ∈ fromField E n H` for a field `E` of degree `n`,
then `lightScale n H ^ (n - 1) ≤ √|D_E| 2 ^ n`. -/
theorem large_discr_of_tail (hn : 7 ≤ n) {N k D : ℕ} (hp : p ∈ tailSet n H N k D)
    {E : NF} (hd : Module.finrank ℚ E.val = n) (he : p ∈ fromField E.val n H) :
    (lightScale n H) ^ (n - 1) ≤ NNReal.sqrt ‖NumberField.discr E.val‖₊ * 2 ^ n := by
  rw [tailSet, ite_eq_left hn] at hp
  by_contra! h
  apply hp.2
  exact Set.mem_iUnion₂.mpr ⟨E, ⟨hd, primitiveField_of_fromField hp.1.1.2.1 he hd, h⟩, he⟩

/-- For `n ≥ 3`, if `tailSet n H N k D` has `O(H ^ (n - 1))` elements, then `E n H` is `O(H ^ (n -
1))`. -/
theorem of_tail (n : ℕ) (hn : 3 ≤ n) (N k D : ℕ)
    (htail : (fun H ↦ ((tailSet n H N k D).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ))) :
    (fun H ↦ (E n H : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  apply of_remainder n hn N k D
  by_cases hn' : 7 ≤ n
  · refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_norm_le ?_)
      (htail.add (light_isBigO hn'))
    intro H
    have hf : (light n H (lightScale n H)).Finite := by
      refine (box_finite n H).subset fun p hp ↦ ?_
      obtain ⟨E, _, hE⟩ := Set.mem_iUnion₂.mp hp
      exact hE.1.1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), tailSet, ite_eq_left hn', ← Nat.cast_add]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard_sdiff_add_ncard _ _ hf)
  · simpa only [tailSet, ite_eq_right hn'] using htail

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
