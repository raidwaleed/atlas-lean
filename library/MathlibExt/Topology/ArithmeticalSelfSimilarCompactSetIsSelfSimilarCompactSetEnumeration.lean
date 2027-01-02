/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSet
import Mathlib.Algebra.Ring.Action.Pointwise.Set
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Order.IsNormal
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers

/-!
# Order type of a self-similar compact set

For a self-similar compact set with positive natural-number module, the theorem
`isSelfSimilarCompactSet_enumeration` constructs a strictly decreasing enumeration on
`Set.Iic (ω ^ ω)`. Compactness identifies the derived sets of an ordinal enumeration;
self-similarity forces its final index to be `ω ^ ω`, with final value zero and a positive
first value bounding the set.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Ordinal Set Order Topology
open scoped Pointwise

/-- A closed embedding `f` maps the `n`-th derived set of any set `s` onto the `n`-th derived set
of `f '' s`, for every `n`. -/
private theorem image_iterate_derivedSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) (s : Set X) (n : ℕ) :
    f '' derivedSet^[n] s = derivedSet^[n] (f '' s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    refine (hf.continuous.image_derivedSet hf.injective).antisymm fun y hy => ?_
    obtain ⟨x, rfl⟩ := hf.isClosed_range.closure_subset_iff.mpr (image_subset_range f _)
      (derivedSet_subset_closure _ hy)
    refine ⟨x, ?_, rfl⟩
    simp only [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hy ⊢
    rwa [← image_singleton, ← image_sdiff hf.injective, hf.closure_image_eq,
      hf.injective.mem_set_image] at hy

/-- If the restriction of `f` to the ordinal interval `Iic a` is a closed embedding, then for every
`n` the map `f` carries the `n`-th derived set of `Iic a` onto that of `f '' Iic a`. -/
private theorem image_iterate_derivedSet_Iic {Y : Type*} [TopologicalSpace Y] {a : Ordinal.{0}}
    {f : Ordinal.{0} → Y} (hf : Topology.IsClosedEmbedding ((Iic a).domRestrict f)) (n : ℕ) :
    f '' derivedSet^[n] (Iic a) = derivedSet^[n] (f '' Iic a) := by
  have hval := image_iterate_derivedSet (isClosed_Iic (a := a)).isClosedEmbedding_subtypeVal univ n
  rw [image_univ, Subtype.range_coe] at hval
  rw [← range_domRestrict f (Iic a), ← image_univ, ← image_iterate_derivedSet hf, ← hval,
    image_image]
  rfl

private noncomputable def enumerationOrderIso {K : Set ℝ}
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) : Iic a ≃o Kᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun b => ⟨f b, hfK ▸ mem_image_of_mem f b.property⟩)
    (fun b c hbc => hf b.property c.property hbc)
    (by
      intro y
      have hy : (OrderDual.ofDual y).val ∈ f '' Iic a :=
        hfK.symm ▸ (OrderDual.ofDual y).property
      obtain ⟨b, hb, hby⟩ := hy
      exact ⟨⟨b, hb⟩, Subtype.ext hby⟩)

/-- Strictly decreasing real-valued maps `f` on `Iic a` and `g` on `Iic b` with the same image `K`
have the same final index `a = b` and agree on `Iic a`. -/
private theorem enumeration_unique {K : Set ℝ} {a b : Ordinal.{0}}
    {f g : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a)) (hfK : f '' Iic a = K)
    (hg : StrictAntiOn g (Iic b)) (hgK : g '' Iic b = K) : a = b ∧ EqOn f g (Iic a) := by
  have ht : typeLT (Iic a) = typeLT (Iic b) :=
    ((enumerationOrderIso hf hfK).trans (enumerationOrderIso hg hgK).symm).ordinalType_congr
  have hIic (c : Ordinal.{0}) : Iic c = Iio (succ c) := by ext x; simp
  rw [hIic a, hIic b, type_lt_Iio, type_lt_Iio] at ht
  obtain rfl := succ_injective (lift_inj.mp ht)
  exact ⟨rfl, fun c hc => congrArg (fun e : Iic a ≃o Kᵒᵈ => (OrderDual.ofDual (e ⟨c, hc⟩)).val)
    (Subsingleton.elim (enumerationOrderIso hf hfK) (enumerationOrderIso hg hgK))⟩

/-- A strictly decreasing real-valued map `f` on `Iic a` whose image is a compact set `K` restricts
to a closed embedding of `Iic a`. -/
private theorem isClosedEmbedding_enumeration {K : Set ℝ} (hK : IsCompact K)
    {a : Ordinal.{0}} {f : Ordinal.{0} → ℝ} (hf : StrictAntiOn f (Iic a))
    (hfK : f '' Iic a = K) : Topology.IsClosedEmbedding ((Iic a).domRestrict f) := by
  let e := enumerationOrderIso hf hfK
  have he : Continuous e.symm := OrderTopology.continuous_iff.mpr fun b => by
    simp only [OrderIso.preimage_Ioi, OrderIso.preimage_Iio, isOpen_Ioi, isOpen_Iio, and_self]
  have : CompactSpace Kᵒᵈ := isCompact_iff_compactSpace.mp hK
  exact hK.isClosed.isClosedEmbedding_subtypeVal.comp
    (Continuous.homeoOfEquivCompactToT2 (f := e.symm.toEquiv) he).symm.isClosedEmbedding

/-- For every `n`, the reindexing `c ↦ ω ^ n * (1 + c)` of the ordinals is strictly increasing. -/
private theorem index_strictMono (n : ℕ) :
    StrictMono fun c : Ordinal.{0} => ω ^ (n : Ordinal) * (1 + c) :=
  (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono.comp add_right_strictMono

private theorem derived_ordinal_interval {a : Ordinal.{0}} (ha : a ∈ derivedSet (Iic a)) :
    ∃ b : Ordinal.{0}, a = ω * (1 + b) ∧
      derivedSet (Iic a) = (fun c => ω * (1 + c)) '' Iic b := by
  have hmono : StrictMono fun c : Ordinal.{0} => ω * (1 + c) := by
    simpa only [Nat.cast_one, opow_one] using index_strictMono 1
  have hindex {c : Ordinal.{0}} (hc : c ∈ derivedSet (Iic a)) : ∃ d, ω * (1 + d) = c := by
    have hlim := (mem_derivedSet.mp hc).isSuccLimit
    obtain ⟨d, rfl⟩ := isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
    have hd : 1 ≤ d := one_le_iff_ne_zero.mpr (by rintro rfl; simp at hlim)
    exact ⟨d - 1, by rw [Ordinal.add_sub_cancel_of_le hd]⟩
  obtain ⟨b, rfl⟩ := hindex ha
  refine ⟨b, rfl, Subset.antisymm (fun c hc => ?_) ?_⟩
  · obtain ⟨d, rfl⟩ := hindex hc
    exact ⟨d, hmono.le_iff_le.mp ((isClosed_iff_derivedSet_subset _).mp isClosed_Iic hc), rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    have hlim : IsSuccLimit (ω * (1 + c)) :=
      isSuccLimit_mul_left isSuccLimit_omega0 (zero_lt_one.trans_le le_self_add)
    refine mem_derivedSet.mpr (SuccOrder.accPt_principal.mpr ⟨hlim.not_isMin, fun e he => ?_⟩)
    obtain ⟨d, hd⟩ := hlim.lt_iff_nonempty_Ioo.mp he
    exact ⟨d, hd.2.le.trans (hmono.monotone hc), hd⟩

/-- For every ordinal `a`, the iterated derived sets of `Iic a` are decreasing. -/
private theorem antitone_iterate_derivedSet_Iic (a : Ordinal.{0}) :
    Antitone fun n => derivedSet^[n] (Iic a) :=
  Monotone.antitone_iterate_of_map_le (fun _ _ => derivedSet_mono _ _)
    ((isClosed_iff_derivedSet_subset _).mp isClosed_Iic)

/-- If `n ≥ 1` and `a` lies in the `n`-th derived set of `Iic a`, then `a = ω ^ n * (1 + b)` for
some `b`, and that derived set is the image of `Iic b` under `c ↦ ω ^ n * (1 + c)`. -/
private theorem iterate_derived_ordinal_interval {a : Ordinal.{0}} {n : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ derivedSet^[n] (Iic a)) :
    ∃ b : Ordinal.{0}, a = ω ^ (n : Ordinal) * (1 + b) ∧
      derivedSet^[n] (Iic a) = (fun c => ω ^ (n : Ordinal) * (1 + c)) '' Iic b := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa only [Nat.cast_one, opow_one, Function.iterate_one] using derived_ordinal_interval ha
  | succ m hm ih =>
    obtain ⟨b, hab, hb⟩ := ih (antitone_iterate_derivedSet_Iic a m.le_succ ha)
    have : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp (Icc_bot (a := b) ▸ isCompact_Icc)
    have hinj := (index_strictMono m).injective
    have hcont : Continuous fun c : Ordinal.{0} => ω ^ (m : Ordinal) * (1 + c) :=
      ((isNormal_mul_right (opow_pos _ omega0_pos)).comp (isNormal_add_right 1)).continuous
    have himage := image_iterate_derivedSet_Iic (a := b)
      (hcont.continuousOn.domRestrict.isClosedEmbedding hinj.injOn.injective) 1
    rw [Function.iterate_succ_apply', hb, ← Function.iterate_one derivedSet, ← himage] at ha ⊢
    obtain ⟨c, hbc, hc⟩ := derived_ordinal_interval (hinj.mem_set_image.mp (hab ▸ ha))
    have hindex (d : Ordinal.{0}) :
        ω ^ (m : Ordinal) * (1 + ω * (1 + d)) = ω ^ ((m + 1 : ℕ) : Ordinal) * (1 + d) := by
      have hω : ω ≤ ω * (1 + d) := le_mul_left _ (zero_lt_one.trans_le le_self_add)
      rw [one_add_of_omega0_le hω, Nat.cast_add, Nat.cast_one, opow_add_one, mul_assoc]
    refine ⟨c, by rw [hab, hbc, hindex], ?_⟩
    rw [Function.iterate_one, hc, image_image]
    simp only [hindex]

private theorem ordinal_enumeration {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hK : IsSelfSimilarCompactSet K μ ρ) :
    ∃ a : Ordinal.{0}, ∃ f : Ordinal.{0} → ℝ,
      StrictAntiOn f (Iic a) ∧ f '' Iic a = K ∧ f a = 0 ∧ K ⊆ Icc 0 (f 0) := by
  classical
  have hzero : (0 : ℝ) ∈ K := by
    rw [isSelfSimilarCompactSet_eq_union_layers hK]
    exact Or.inl (mem_singleton 0)
  let z : Kᵒᵈ := ⟨0, hzero⟩
  let : WellFoundedLT Kᵒᵈ := hK.2.2.2.2.1
  let a := typein (α := Kᵒᵈ) (· < ·) z
  let f : Ordinal.{0} → ℝ := fun b =>
    if hb : b < typeLT Kᵒᵈ then (enum (· < ·) ⟨b, hb⟩ : Kᵒᵈ).val else 0
  have ha : a < typeLT Kᵒᵈ := typein_lt_type (· < ·) z
  have hvalue (b : Ordinal.{0}) (hb : b < typeLT Kᵒᵈ) :
      f b = (enum (· < ·) ⟨b, hb⟩ : Kᵒᵈ).val := dite_eq_left hb
  have hanti : StrictAntiOn f (Iic a) := by
    intro b hb c hc hbc
    rw [hvalue b (hb.trans_lt ha), hvalue c (hc.trans_lt ha)]
    exact (enum_lt_enum (r := (· < ·))
      (o₁ := ⟨b, hb.trans_lt ha⟩) (o₂ := ⟨c, hc.trans_lt ha⟩)).mpr hbc
  have himage : f '' Iic a = K := by
    apply Subset.antisymm
    · rintro x ⟨b, hb, rfl⟩
      rw [hvalue b (hb.trans_lt ha)]
      exact (enum (· < ·) ⟨b, hb.trans_lt ha⟩ : Kᵒᵈ).property
    · intro x hx
      let y : Kᵒᵈ := ⟨x, hx⟩
      refine ⟨typein (α := Kᵒᵈ) (· < ·) y, ?_, ?_⟩
      · exact (typein_le_typein (α := Kᵒᵈ) (· < ·) (a := y) (b := z)).mpr
          (not_lt.mpr (hK.2.2.2.1 hx))
      · rw [hvalue _ (typein_lt_type (· < ·) y), enum_typein]
  refine ⟨a, f, hanti, himage, ?_, ?_⟩
  · rw [hvalue a ha, enum_typein]
  · intro x hx
    refine ⟨hK.2.2.2.1 hx, ?_⟩
    obtain ⟨b, hb, rfl⟩ := himage.symm ▸ hx
    exact hanti.antitoneOn (by change 0 ≤ a; exact zero_le) hb zero_le

/-- **Order type of a self-similar compact set.** Let $K$ be a self-similar compact set of module
$\mu \ge 1$ and ratio $\rho$. Then there is a strictly decreasing map $\alpha \mapsto K[\alpha]$
from the ordinals $\alpha \le \omega^\omega$ onto $K$ (so $K$ has order type $\omega^\omega + 1$
under the reverse order) with $K[\omega^\omega] = 0$, $K[0] > 0$ and $K \subseteq [0, K[0]]$.

The hypothesis $\mu \ge 1$ is the paper's convention that $\mu$ is a natural number; for
$\mu = 0$ the set $\{0\}$ would satisfy the definition.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Proposition 1. -/
public theorem isSelfSimilarCompactSet_enumeration {K : Set ℝ} {μ : ℕ} {ρ : ℝ}
    (hμ : 0 < μ) (hK : IsSelfSimilarCompactSet K μ ρ) :
    ∃ f : Ordinal.{0} → ℝ, StrictAntiOn f (Set.Iic (ω ^ ω)) ∧ f '' Set.Iic (ω ^ ω) = K ∧
      f (ω ^ ω) = 0 ∧ 0 < f 0 ∧ K ⊆ Set.Icc 0 (f 0) := by
  obtain ⟨a, f, hf, hfK, hfa, hbound⟩ := ordinal_enumeration hK
  have hρ : 0 < ρ := zero_lt_one.trans hK.1
  have himage := image_iterate_derivedSet_Iic (isClosedEmbedding_enumeration hK.2.2.1 hf hfK) μ
  have hsub : derivedSet^[μ] (Iic a) ⊆ Iic a := antitone_iterate_derivedSet_Iic a μ.zero_le
  have ha : a ∈ derivedSet^[μ] (Iic a) := by
    rw [← hf.injOn.mem_image_iff hsub self_mem_Iic, himage, hfK, hfa,
      ← zero_mem_smul_set_iff hρ.ne', hK.smul_derivedSet_iterate, ← hfa, ← hfK]
    exact mem_image_of_mem f self_mem_Iic
  obtain ⟨b, hab, hb⟩ := iterate_derived_ordinal_interval hμ ha
  let g : Ordinal.{0} → ℝ := fun c => ρ * f (ω ^ (μ : Ordinal) * (1 + c))
  have hganti : StrictAntiOn g (Iic b) := fun c hc d hd hcd =>
    mul_lt_mul_of_pos_left (hf (hsub (hb ▸ mem_image_of_mem _ hc))
      (hsub (hb ▸ mem_image_of_mem _ hd)) (index_strictMono μ hcd)) hρ
  have hgimage : g '' Iic b = K := by
    rw [← hK.smul_derivedSet_iterate, ← hfK, ← himage, hb, ← image_smul, image_image, image_image]
    rfl
  obtain ⟨rfl, hfg⟩ := enumeration_unique hf hfK hganti hgimage
  have hωμ : ω ≤ ω ^ (μ : Ordinal.{0}) := left_le_opow _ (mod_cast hμ)
  have hωa : ω ≤ a := by
    rw [hab]
    exact hωμ.trans (le_mul_left _ (zero_lt_one.trans_le le_self_add))
  have htop : ω ^ ω ≤ a := by
    rw [one_add_of_omega0_le hωa] at hab
    exact (opow_le_opow_left ω hωμ).trans ((eq_zero_or_opow_omega0_le_of_mul_eq_right
      hab.symm).resolve_left (omega0_pos.trans_le hωa).ne')
  have hindex_top : ω ^ (μ : Ordinal.{0}) * (1 + ω ^ ω) = ω ^ ω := by
    rw [one_add_of_omega0_le (left_le_opow _ omega0_pos), ← opow_add, natCast_add_omega0]
  have hfzero : f (ω ^ ω) = 0 := by
    have heq : f (ω ^ ω) = ρ * f (ω ^ (μ : Ordinal) * (1 + ω ^ ω)) := hfg htop
    rw [hindex_top] at heq
    exact (mul_left_eq_self₀.mp heq.symm).resolve_left hK.1.ne'
  obtain rfl : a = ω ^ ω := hf.injOn self_mem_Iic htop (hfa.trans hfzero.symm)
  exact ⟨f, hf, hfK, hfa, hfa ▸ hf (mem_Iic.mpr zero_le) self_mem_Iic (opow_pos _ omega0_pos),
    hbound⟩

end

end MetaMathlibExt
