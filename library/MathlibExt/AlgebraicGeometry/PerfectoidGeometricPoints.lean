/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.ValuationSubring
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.RingTheory.Valuation.CommonExtension
import MathlibExt.RingTheory.Valuation.CompleteExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Quotient

/-!
# Geometric points of affine perfectoids

Every point of an affine perfectoid is the image of the closed point of a complete algebraically
closed valued field. Points of two affine perfectoids with the same image in a third one lift to a
common point of an affine perfectoid over both.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

open MathlibExt.RingTheory.CompleteHuberPairModels CategoryTheory

variable {p : ℕ} [Fact p.Prime]

/-- `m` is the closed point of a pair whose ring is a field and whose plus ring is the valuation
ring of `m`. -/
@[expose] public def IsClosedPoint (M : Affine p) (m : Space p M) : Prop :=
  IsField M.ring ∧ (∀ a, m.1.relation.vle a 0 ↔ a = 0) ∧ ∀ a, m.1.relation.vle a 1 ↔ a ∈ M.plus

/-- The plus ring of a pair with a closed point is a valuation ring of its field. -/
public theorem IsClosedPoint.mem_or_inv_mem {M : Affine p} {m : Space p M} (h : IsClosedPoint M m)
    (a : M.ring) : letI := h.1.toField; a ∈ M.plus ∨ a⁻¹ ∈ M.plus := by
  let _ := h.1.toField
  let _ := m.1.relation
  refine (m.1.relation.vle_total a 1).imp (h.2.2 a).1 fun ha ↦ (h.2.2 _).1 ?_
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact m.1.relation.not_vle_one_zero ha
  exact (ValuativeRel.inv_vle_one ha0).2 ha

open Filter AffineAdicSpectra
open scoped Topology

variable {K : Type} [Field K] {A B : Affine p}

/-- A pair has a closed point if each element lies in the plus ring or has an inverse there. -/
public theorem exists_isClosedPoint (M : Affine p)
    (hv : ∀ a : M.ring, a ∈ M.plus ∨ ∃ b ∈ M.plus, a * b = 1) :
    ∃ m : Space p M, IsClosedPoint M m := by
  have hf : IsField M.ring := by
    have : Nontrivial M.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
    refine ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
    by_contra h
    refine hx (M.eq_zero_of_forall_pow M.parameter_nilpotent fun n ↦ (hv _).resolve_right ?_)
    rintro ⟨b, _, hb⟩
    exact h ⟨↑(M.parameter ^ n)⁻¹ * b, by rw [← mul_assoc, mul_comm x, hb]⟩
  let _ := hf.toField
  let V : ValuationSubring M.ring := .ofSubring M.plus fun a ↦ (hv a).imp_right fun ⟨b, hb, h⟩ ↦
    inv_eq_of_mul_eq_one_right h ▸ hb
  let v := ValuativeRel.ofValuation V.valuation
  have hle (a b : M.ring) : v.vle a b ↔ V.valuation a ≤ V.valuation b := Iff.rfl
  have h₁ (a : M.ring) : v.vle a 1 ↔ a ∈ M.plus := by
    rw [hle, map_one]
    exact V.valuation_le_one_iff a
  obtain ⟨m, hm⟩ := M.toHuberPair.exists_space_eq v (fun a ha ↦ (h₁ a).2 ha) (s := M.parameter)
    (fun h ↦ M.inv_notMem_plus M.parameter_nilpotent ((h₁ _).1 (by
      simpa using v.mul_vle_mul_left h (↑M.parameter⁻¹ : M.ring))))
    fun a ha ↦ ⟨Units.mk0 a fun h ↦ ha (by rw [h]),
      (v.vle_total a a).elim id id⟩
  refine ⟨m, hf, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hm]
    exact (hle a 0).trans (by rw [map_zero, le_zero_iff, V.valuation.zero_iff])
  · rw [hm]
    exact h₁ a

-- A perfect field of characteristic `p` with a valuation ring `V` and a nonzero element `t` of
-- value less than one is the ring of an affine perfectoid with plus ring `V`, parameter `t` and a
-- closed point, if the inverse powers of `t` bound the field and every nested sequence of balls
-- `a m + t ^ m V` has a common point.
/-- If nested `t`-adic balls of `V` meet, the perfect field `K` is the ring of a field pair. -/
public theorem exists_field_pair (V : ValuationSubring K) (t : K) (hne : t ≠ 0)
    (hs : V.valuation t < 1) (hbd : ∀ x : K, ∃ n : ℕ, t ^ n * x ∈ V)
    (hl : ∀ a : ℕ → K, (∀ m n : ℕ, m ≤ n → t⁻¹ ^ m * (a n - a m) ∈ V) →
      ∃ y : K, ∀ m : ℕ, t⁻¹ ^ m * (y - a m) ∈ V) [CharP K p] [PerfectRing K p] :
    ∃ (M : Affine p) (e : K ≃+* M.ring) (m : Space p M), IsClosedPoint M m ∧
      (∀ x, e x ∈ M.plus ↔ x ∈ V) ∧ (M.parameter : M.ring) = e t := by
  let L : TateSubring K := ⟨V.toSubring, Units.mk0 t hne, (V.valuation_le_one_iff t).1 hs.le, hbd,
    inferInstanceAs (IsIntegrallyClosedIn V K)⟩
  have hi : (↑L.unit⁻¹ : K) ∉ L.plus := fun h ↦ by
    have := (V.valuation_le_one_iff _).2 (show t⁻¹ ∈ V from h)
    rw [map_inv₀, inv_le_one₀ (V.valuation.pos_iff.2 hne)] at this
    exact hs.not_ge this
  let M : Affine p := L.perfectoid hi p
  have hu (m : ℕ) : (↑(L.unit ^ m)⁻¹ : K) = t⁻¹ ^ m := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  have : Nontrivial L.completion.ring :=
    CharP.nontrivial_of_char_ne_one (R := M.ring) (Fact.out : p.Prime).ne_one
  let e : K ≃+* M.ring := RingEquiv.ofBijective (L.toCompletion : K →+* M.ring)
    ⟨RingHom.injective (L.toCompletion : K →+* M.ring), L.surjective_toCompletion fun a ha ↦ by
      obtain ⟨y, hy⟩ := hl a fun m n h ↦ hu m ▸ ha m n h
      exact ⟨y, fun m ↦ (hu m).symm ▸ hy m⟩⟩
  have he (x : K) : e x ∈ M.plus ↔ x ∈ V := L.toCompletion_mem_plus
  obtain ⟨m, hm⟩ := exists_isClosedPoint M fun a ↦ by
    obtain ⟨x, rfl⟩ := e.surjective a
    by_cases hx : x ∈ V
    · exact .inl ((he x).2 hx)
    · refine .inr ⟨e x⁻¹, (he _).2 ((V.mem_or_inv_mem x).resolve_left hx), ?_⟩
      rw [← map_mul, mul_inv_cancel₀ (fun h ↦ hx (by rw [h]; exact V.zero_mem)), map_one]
  exact ⟨M, e, m, hm, he, L.parameter_completion⟩

/-- For a valuation ring `V` of a field and `b ≠ 0`, the value of `a` is at most that of `b` if and
only if `a / b` is in `V`. -/
private lemma valuation_le_iff_div_mem {V : ValuationSubring K} {a b : K} (hb : b ≠ 0) :
    V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (V.valuation.pos_iff.2 hb)]

private def Realizes (x : Space p A) (V : ValuationSubring K) (i : A.ring →+* K) : Prop :=
  ∀ a b : A.ring, x.1.relation.vle a b ↔ V.valuation (i a) ≤ V.valuation (i b)

private lemma Realizes.plus {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) (a : A.ring) (ha : a ∈ A.plus) : i a ∈ V := by
  have e := (h _ _).mp (x.2.2 a ha)
  rwa [map_one, map_one, V.valuation_le_one_iff] at e

/-- Let the point `x` of `A` be the pullback along the ring map `i : A.ring → K` of the valuation of
a valuation ring `V` of the field `K`. Then `i a = 0` if and only if `a ≤ 0` in the relation of
`x`. -/
private lemma Realizes.eq_zero_iff {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {a : A.ring} : i a = 0 ↔ x.1.relation.vle a 0 := by
  rw [h, map_zero, map_zero, le_zero_iff, V.valuation.zero_iff]

private lemma Realizes.small {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {u : A.ringˣ} (hu : IsTopologicallyNilpotent (u : A.ring)) :
    V.valuation (i u) < 1 := by
  have hv := A.toHuberPair.not_one_vle hu x
  rw [h, map_one, map_one] at hv
  exact lt_of_not_ge hv

variable {L : Type} [Field L]

private lemma Realizes.specialize {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {u : A.ringˣ} (hu : IsTopologicallyNilpotent (u : A.ring))
    {R : Subring K} {W : ValuationSubring L} {f : R →+* L}
    (hR : ∀ a : K, a ∈ R ↔ ∃ n : ℕ, i u ^ n * a ∈ V)
    (hf : ∀ a : R, f a ∈ W ↔ (a : K) ∈ V) :
    ∃ hi : ∀ a, i a ∈ R, Realizes x W (f.comp (i.codRestrict R hi)) := by
  have hi (a : A.ring) : i a ∈ R := by
    obtain ⟨n, hn⟩ := (A.toHuberPair.eventually_pow_mul_mem hu a).exists
    exact (hR _).mpr ⟨n, by rw [← map_pow, ← map_mul]; exact h.plus _ hn⟩
  let j := i.codRestrict R hi
  have hind (b : A.ring) (hb : i b ≠ 0) :
      ∃ c : R, (c : K) = (i b)⁻¹ ∧ f (j b) ≠ 0 ∧ f c = (f (j b))⁻¹ := by
    obtain ⟨n, hn⟩ := hu.exists_pow_mem_of_mem_nhds ((x.2.1 b).mem_nhds (mt h.eq_zero_iff.2 hb))
    have hc : (i b)⁻¹ ∈ R := (hR _).2 ⟨n, by
      rw [← map_pow, ← div_eq_mul_inv, ← valuation_le_iff_div_mem hb, ← h]
      exact (x.1.relation.vle_total _ _).resolve_right hn⟩
    have he : f (j b) * f ⟨_, hc⟩ = 1 := by
      rw [← map_mul, ← map_one f]
      exact congrArg f (Subtype.ext (mul_inv_cancel₀ hb))
    exact ⟨⟨_, hc⟩, rfl, left_ne_zero_of_mul_eq_one he, (inv_eq_of_mul_eq_one_right he).symm⟩
  refine ⟨hi, fun a b ↦ ?_⟩
  rw [h, RingHom.comp_apply, RingHom.comp_apply]
  by_cases hb : i b = 0
  · have hz (c : A.ring) (hc : i c = 0) : f (j c) = 0 := by
      rw [show j c = 0 from Subtype.ext hc, map_zero]
    rw [hb, hz b hb, map_zero, map_zero, le_zero_iff, le_zero_iff, V.valuation.zero_iff,
      W.valuation.zero_iff]
    exact ⟨hz a, fun ha ↦ by_contra fun h ↦ (hind a h).choose_spec.2.1 ha⟩
  · obtain ⟨c, hc, hb', hc'⟩ := hind b hb
    rw [valuation_le_iff_div_mem hb, valuation_le_iff_div_mem hb', div_eq_mul_inv, div_eq_mul_inv,
      ← hc', ← map_mul, hf, ← hc]
    rfl

/-- Every point `x` of `A` is the pullback along a ring map `i : A.ring → K` to a field of the
valuation of a valuation ring `V` of `K` with this property. If `x` is also the pullback along a
ring map `j : A.ring → L` to a field of the valuation of a valuation ring `W` of `L`, then `j`
factors as `a ∘ i` for a ring map `a : K → L` with `a⁻¹ W = V`. -/
private lemma exists_realization (x : Space p A) :
    ∃ (K : Type) (_ : Field K) (V : ValuationSubring K) (i : A.ring →+* K), Realizes x V i ∧
      ∀ {L : Type} [Field L] {W : ValuationSubring L} {j : A.ring →+* L}, Realizes x W j →
        ∃ a : K →+* L, a.comp i = j ∧ W.comap a = V := by
  let _ := x.1.relation
  let v := ValuativeRel.valuation A.ring
  let R := A.ring ⧸ v.supp
  let K := FractionRing R
  let w := v.onQuot le_rfl
  have hs : nonZeroDivisors R ≤ w.supp.primeCompl := fun a ha h ↦
    nonZeroDivisors.ne_zero ha (v.supp_quot_supp.le h)
  let ω := w.extendToLocalization hs K
  let i : A.ring →+* K := (algebraMap R K).comp (Ideal.Quotient.mk v.supp)
  have hω (a : A.ring) : ω (i a) = v a :=
    w.extendToLocalization_apply_map_apply hs K (Ideal.Quotient.mk v.supp a)
  have hi : Realizes x ω.valuationSubring i := fun a b ↦ by
    rw [← ω.isEquiv_valuation_valuationSubring, hω, hω]
    exact v.vle_iff_le
  refine ⟨K, inferInstance, ω.valuationSubring, i, hi, fun {L _ W j} hj ↦ ?_⟩
  have hk : RingHom.ker j = v.supp := by
    ext z
    rw [RingHom.mem_ker, hj.eq_zero_iff, v.vle_iff_le, map_zero, le_zero_iff, v.mem_supp_iff]
  have hj' : Function.Injective (Ideal.Quotient.lift v.supp j fun _ h ↦ hk.ge h) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ hk.le
  let a : K →+* L := IsFractionRing.lift hj'
  have ha (z : A.ring) : a (i z) = j z := IsFractionRing.lift_algebraMap hj' _
  refine ⟨a, RingHom.ext ha, ValuationSubring.ext _ _ fun z ↦ ?_⟩
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective R z
  have ht' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) ht
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  change i t ≠ 0 at ht'
  change a (i s / i t) ∈ W ↔ i s / i t ∈ ω.valuationSubring
  rw [map_div₀, ← valuation_le_iff_div_mem ((map_ne_zero a).2 ht'), ha, ha, ← hj, hi,
    valuation_le_iff_div_mem ht']

private lemma Realizes.extend {x : Space p A} {V : ValuationSubring K} {i : A.ring →+* K}
    (h : Realizes x V i) {W : ValuationSubring L} {j : K →+* L} (hj : W.comap j = V) :
    Realizes x W (j.comp i) := by
  subst hj
  have he : (W.comap j).valuation.IsEquiv (W.valuation.comap j) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} ↦
      ((W.comap j).valuation_le_one_iff a).trans (W.valuation_le_one_iff _).symm
  exact fun a b ↦ (h a b).trans (he _ _)

/-- Let `V` be a valuation ring of a field `K`, let the point `x` of `A` be the pullback along the
ring map `i : A.ring → K` of the valuation of `V`, and let `u` be a topologically nilpotent unit of
`A`. Then there are a pair `M` with closed point `m`, in which monic polynomials of nonzero degree
have roots, and a function `g : K → M.ring` with this property. If a point `z` of `C` is the
pullback along a ring map `k : C.ring → K` of the valuation of `V`, and `k w = i u` for a
topologically nilpotent unit `w` of `C`, then `g ∘ k` is a map from `M` to `C` that sends `m` to
`z`. -/
private lemma Realizes.exists_map_closedPoint {x : Space p A} {V : ValuationSubring K}
    {i : A.ring →+* K} (hi : Realizes x V i) {u : A.ringˣ}
    (hu : IsTopologicallyNilpotent (u : A.ring)) :
    ∃ (M : Affine p) (m : Space p M) (g : K → M.ring), IsClosedPoint M m ∧
      (∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, q.eval a = 0) ∧
      ∀ {C : Affine p} {z : Space p C} {k : C.ring →+* K} {w : C.ringˣ}, Realizes z V k →
        IsTopologicallyNilpotent (w : C.ring) → k w = i u →
        ∃ c : M ⟶ C, spaceMap p c m = z ∧ ∀ s, c.hom s = g (k s) := by
  classical
  let ι := algebraMap K (AlgebraicClosure K)
  obtain ⟨V', hV⟩ := V.exists_comap_eq ι
  have hi' := hi.extend hV
  obtain ⟨R, L, _, _, W, f, t, ht, hne, hR, hf, hbd, hl⟩ :=
    V'.exists_complete_specialization (ι (i u)) ((V'.valuation_le_one_iff _).1 (hi'.small hu).le)
      (u.isUnit.map (ι.comp i)).ne_zero
  obtain ⟨hiR, hiW⟩ := hi'.specialize hu hR hf
  have hs : W.valuation (f t) < 1 := (Subtype.ext ht : t = ⟨ι (i u), hiR u⟩) ▸ hiW.small hu
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (f.comp ((ι.comp i).codRestrict R hiR)), CharP.cast_eq_zero, map_zero])
  obtain ⟨M, e, m, hm, he, het⟩ := exists_field_pair (p := p) W (f t) hne hs hbd hl
  let _ := hm.1.toField
  have hle (a b : L) : m.1.relation.vle (e a) (e b) ↔ W.valuation a ≤ W.valuation b := by
    let _ := m.1.relation
    by_cases hb : b = 0
    · rw [hb, map_zero, map_zero, hm.2.1, le_zero_iff, W.valuation.zero_iff]
      exact map_eq_zero_iff e e.injective
    · rw [valuation_le_iff_div_mem hb, ← he, ← hm.2.2, map_div₀]
      exact (ValuativeRel.div_vle_one_iff ((map_ne_zero_iff e e.injective).2 hb)).symm
  have := IsAlgClosed.of_ringEquiv L M.ring e
  refine ⟨M, m, fun a ↦ if h : ι a ∈ R then e (f ⟨ι a, h⟩) else 0, hm, fun q _ hq ↦
    IsAlgClosed.exists_root q fun h ↦ hq (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h.le),
    fun {C z k w} hk hw hkw ↦ ?_⟩
  obtain ⟨hkR, hkW⟩ := (hk.extend hV).specialize hw (by rwa [RingHom.comp_apply, hkw]) hf
  let c := e.toRingHom.comp (f.comp ((ι.comp k).codRestrict R hkR))
  have hc (s : C.ring) (hs : s ∈ C.plus) : c s ∈ M.plus := (he _).2 (hkW.plus s hs)
  have hcw : c w = M.parameter := het ▸ congrArg (e ∘ f) (Subtype.ext (ht ▸ congrArg ι hkw))
  exact ⟨⟨c, HuberPair.continuous_of_map_plus (Q := M.toHuberPair) _ hc w
    (hcw ▸ M.parameter_nilpotent), hc⟩, Subtype.ext (Spectrum.ext (ValuativeRel.ext (funext fun s ↦
      funext fun r ↦ propext ((hle _ _).trans (hkW s r).symm)))),
    fun s ↦ (dite_eq_left (t := fun h ↦ e (f ⟨ι (k s), h⟩)) (hkR s)).symm⟩

/-- Every point is the image of the closed point of an algebraically closed field pair. -/
public theorem exists_geometricPoint (P : Affine p) (x : Space p P) :
    ∃ (M : Affine p) (f : M ⟶ P) (m : Space p M), IsClosedPoint M m ∧ spaceMap p f m = x ∧
      ∀ q : Polynomial M.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, q.eval a = 0 := by
  obtain ⟨K, _, V, i, hi, _⟩ := exists_realization x
  obtain ⟨M, m, _, hm, hq, h⟩ := hi.exists_map_closedPoint P.parameter_nilpotent
  obtain ⟨f, hf, _⟩ := h hi P.parameter_nilpotent rfl
  exact ⟨M, f, m, hm, hf, hq⟩

private lemma Realizes.common_extension {P : Affine p} {x : Space p P}
    {V : ValuationSubring K} {W : ValuationSubring L} {i : P.ring →+* K} {j : P.ring →+* L}
    (hi : Realizes x V i) (hj : Realizes x W j) :
    ∃ (E : Type) (_ : Field E) (a : K →+* E) (b : L →+* E) (Ω : ValuationSubring E),
      a.comp i = b.comp j ∧ Ω.comap a = V ∧ Ω.comap b = W := by
  obtain ⟨F, _, _, _, _, hF⟩ := exists_realization x
  obtain ⟨a, rfl, ha⟩ := hF hi
  obtain ⟨b, rfl, hb⟩ := hF hj
  let := a.toAlgebra
  let := b.toAlgebra
  obtain ⟨E, hE, l, r, Ω, hlr, hl, hr⟩ :=
    ValuationSubring.exists_common_extension (K := F) V W (ha.trans hb.symm)
  exact ⟨E, hE, l, r, Ω, congrArg (RingHom.comp · _) hlr, hl, hr⟩

/-- Two points with the same image in `P` come from one point of an affine perfectoid cone. -/
public theorem amalgamate_point {P A B : Affine p} (f : A ⟶ P) (g : B ⟶ P)
    (x : Space p A) (y : Space p B) (h : spaceMap p f x = spaceMap p g y) :
    ∃ (T : Affine p) (a : T ⟶ A) (b : T ⟶ B) (z : Space p T),
      a ≫ f = b ≫ g ∧ spaceMap p a z = x ∧ spaceMap p b z = y := by
  obtain ⟨K, _, V, i, hi, _⟩ := exists_realization x
  obtain ⟨L, _, W, j, hj, _⟩ := exists_realization y
  have hi' : Realizes (spaceMap p f x) V (i.comp f.hom) := fun _ _ ↦ hi _ _
  have hj' : Realizes (spaceMap p f x) W (j.comp g.hom) := by
    rw [h]
    exact fun _ _ ↦ hj _ _
  obtain ⟨E, _, a, b, Ω, he, ha, hb⟩ := hi'.common_extension hj'
  have hu : IsTopologicallyNilpotent (Units.map f.hom.toMonoidHom P.parameter : A.ring) :=
    P.parameter_nilpotent.map f.continuous
  have hi := hi.extend ha
  obtain ⟨T, z, _, _, _, hT⟩ := hi.exists_map_closedPoint hu
  obtain ⟨l, hx, hl⟩ := hT hi hu rfl
  obtain ⟨r, hy, hr⟩ := hT (hj.extend hb) (w := Units.map g.hom.toMonoidHom P.parameter)
    (P.parameter_nilpotent.map g.continuous) (DFunLike.congr_fun he.symm (P.parameter : P.ring))
  refine ⟨T, l, r, z, RingMap.ext _ _ (RingHom.ext fun s ↦ ?_), hx, hy⟩
  exact (hl _).trans ((congrArg _ (DFunLike.congr_fun he s)).trans (hr _).symm)

end MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
