/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.VertexHyperbolic
public import Mathlib.GroupTheory.Commensurable
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Group

/-!
# Finite subgroups and commensurators of infinite quasiconvex subgroups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup Subgroup.Commensurable
open scoped Pointwise

variable {G : Type*} [Group G]

/- A hyperbolic group has finitely many conjugacy classes of finite subgroups. -/
theorem finite_subgroup_representatives (hG : Group.IsHyperbolic G) :
    ∃ S : Set (Subgroup G), S.Finite ∧ (∀ H ∈ S, Finite H) ∧
      ∀ H : Subgroup G, Finite H → ∃ p : G, MulAut.conj p • H ∈ S := by
  obtain ⟨ι, hι, P, δ, hd⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  let U := {g | P.wordLength g ≤ 2 * c + 1}
  have hu : U.Finite := ball_finite P _
  refine ⟨{H | (H : Set G) ⊆ U}, hu.powerset.preimage (SetLike.coe_injective.injOn),
    fun H hH => (hu.subset hH).to_subtype, ?_⟩
  intro H hH
  obtain ⟨p, hp⟩ := finite_subgroup_conjugate P hd hc H
  refine ⟨p⁻¹, ?_⟩
  intro g hg
  obtain ⟨a, ha, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hg
  change P.wordLength (MulAut.conj p⁻¹ a) ≤ _
  rw [MulAut.conj_apply, inv_inv, mul_assoc]
  exact hp ⟨a, ha⟩

/- A subgroup lies in its commensurator. -/
lemma le_commensurator (K : Subgroup G) : K ≤ commensurator K := by
  intro g hg
  rw [commensurator_mem_iff, conj_smul_eq_self_of_mem hg]

private lemma finite_cosets (K : Subgroup G) (f : G) (hf : f ∈ commensurator K) :
    (Set.range fun a : K => (QuotientGroup.mk (a.val * f) : G ⧸ K)).Finite := by
  let J := (MulAut.conj f • K).subgroupOf K
  have : J.FiniteIndex := isFiniteRelIndex_iff_finiteIndex.mp
    ((commensurator_mem_iff K f).mp hf).1
  let q (a : K) : G ⧸ K := QuotientGroup.mk (a.val * f)
  refine (Set.finite_range fun i : K ⧸ J => q i.out).subset ?_
  rintro _ ⟨a, rfl⟩
  let i : K ⧸ J := QuotientGroup.mk a
  refine ⟨i, QuotientGroup.eq.mpr ?_⟩
  have hi : (QuotientGroup.mk i.out : K ⧸ J) = QuotientGroup.mk a := Quotient.out_eq i
  have hh := QuotientGroup.eq.mp hi
  change i.out.val⁻¹ * a.val ∈ MulAut.conj f • K at hh
  rw [mem_pointwise_smul_iff_inv_smul_mem] at hh
  change f⁻¹ * (i.out.val⁻¹ * a.val) * f ∈ K at hh
  simpa only [mul_inv_rev, mul_assoc] using hh

private lemma relIndex_of_window (K : Subgroup G) (F : Set G) (hF : F.Finite)
    (hw : ∀ h ∈ commensurator K, ∃ a b : K, a.val⁻¹ * (h * b.val) ∈ F) :
    K.IsFiniteRelIndex (commensurator K) := by
  let E := commensurator K
  let J := K.subgroupOf E
  let q : G → G ⧸ K := QuotientGroup.mk
  have hr : (Set.range fun g : E => q g.val).Finite := by
    have hf := (hF.inter_of_left (E : Set G)).biUnion (fun f hf => finite_cosets K f hf.2)
    apply hf.subset
    rintro _ ⟨h, rfl⟩
    obtain ⟨a, b, hab⟩ := hw h.val h.property
    have hm : a.val⁻¹ * (h.val * b.val) ∈ E :=
      E.mul_mem (E.inv_mem (le_commensurator K a.property))
        (E.mul_mem h.property (le_commensurator K b.property))
    refine Set.mem_iUnion₂.mpr ⟨_, ⟨hab, hm⟩, a, ?_⟩
    dsimp only [q]
    rw [mul_inv_cancel_left]
    exact (QuotientGroup.eq.mpr (show h.val⁻¹ * (h.val * b.val) ∈ K by
      rw [inv_mul_cancel_left]; exact b.property)).symm
  let ρ (i : E ⧸ J) := q i.out.val
  have hf : (Set.range ρ).Finite := hr.subset (by rintro _ ⟨i, rfl⟩; exact ⟨i.out, rfl⟩)
  have hi : Function.Injective ρ := by
    intro i j hij
    change (QuotientGroup.mk i.out.val : G ⧸ K) = QuotientGroup.mk j.out.val at hij
    have hh := QuotientGroup.eq.mp hij
    have h : (QuotientGroup.mk i.out : E ⧸ J) = QuotientGroup.mk j.out :=
      QuotientGroup.eq.mpr hh
    exact (Quotient.out_eq i).symm.trans (h.trans (Quotient.out_eq j))
  have : Finite (Set.range ρ) := hf.to_subtype
  have : Finite (E ⧸ J) := Finite.of_injective (Set.rangeFactorization ρ)
    (fun i j h => hi (congrArg Subtype.val h))
  exact isFiniteRelIndex_iff_finiteIndex.mpr finiteIndex_of_finite_quotient

private lemma infinite_of_finite_index [Infinite G] (J : Subgroup G) [J.FiniteIndex] :
    Infinite J := by
  apply not_finite_iff_infinite.mp
  intro h
  have hz : Nat.card G = 0 := Nat.card_eq_zero_of_infinite
  rw [← J.card_mul_index] at hz
  exact mul_ne_zero Nat.card_pos.ne' J.index_ne_zero hz

section Geometry

variable {ι : Type*} (P : Group.Generators G ι)
    {δ : ℝ} (hd : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {c : ℕ} (hc : 2 * δ ≤ c)

include hd hc

private lemma middle_excess (x y z w p : G) (hp : wd P x p + wd P p y = wd P x y)
    (hz : wd P x z ≤ wd P x p) (hw : wd P y w ≤ wd P p y) :
    wd P z p + wd P p w ≤ wd P z w + 3 * c := by
  have h₁ := four_point P hd hc x z y p
  have h₂ := four_point P hd hc x p y w
  have h₃ := four_point P hd hc x y w z
  have h₄ := wd_triangle P x z y
  have h₅ := wd_triangle P x w y
  rw [wd_comm P y p] at h₁
  rw [wd_comm P y z, wd_comm P w z] at h₃
  rw [wd_comm P w y] at h₅
  omega

/- For a hyperbolic word metric of finitely many generators, infinite quasiconvex subgroups have
finite relative index in their commensurators. -/
theorem segment_commensurator [Finite ι] (K : Subgroup G) [Infinite K] {B : ℕ}
    (hb : SegmentBound P K B) : K.IsFiniteRelIndex (commensurator K) := by
  apply relIndex_of_window K _ (ball_finite P (2 * B + 4 * c))
  intro g hg
  let J := (MulAut.conj g • K).subgroupOf K
  have : J.FiniteIndex := isFiniteRelIndex_iff_finiteIndex.mp
    ((commensurator_mem_iff K g).mp hg).1
  have := infinite_of_finite_index J
  obtain ⟨t, ht⟩ : ∃ t : J, 2 * wd P 1 g < wd P 1 t.val.val := by
    by_contra! h
    have hi : Function.Injective fun t : J => t.val.val :=
      K.subtype_injective.comp J.subtype_injective
    refine Set.infinite_range_of_injective hi ((ball_finite P (2 * wd P 1 g)).subset ?_)
    rintro _ ⟨t, rfl⟩
    simpa [wd] using h t
  let x : K := t.val
  have htx : 2 * wd P 1 g < wd P 1 x.val := ht
  have hm : x.val ∈ MulAut.conj g • K := t.property
  rw [mem_pointwise_smul_iff_inv_smul_mem] at hm
  let z : K := ⟨g⁻¹ * x.val * g, hm⟩
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 x.val
  let p := σ (wd P 1 g)
  have hl : wd P 1 p = wd P 1 g := by
    simpa only [h0, Nat.sub_zero] using hσ 0 (wd P 1 g) (Nat.zero_le _) (by omega)
  have hr : wd P p x.val = wd P 1 x.val - wd P 1 g := by
    simpa only [h1] using hσ (wd P 1 g) (wd P 1 x.val) (by omega) le_rfl
  obtain ⟨a, ha⟩ := hb x p (by omega)
  have he := middle_excess P hd hc 1 x.val g (x.val * g) p (by omega) hl.ge
    (by rw [show wd P x.val (x.val * g) = wd P 1 g by simp [wd]]; omega)
  have hgz : g * z.val = x.val * g := by change g * (g⁻¹ * x.val * g) = _; group
  obtain ⟨b, hb'⟩ := near_of_excess P hd hc (E := 3 * c) hb z (g⁻¹ * p) (by
    rw [← wd_mul_left P g 1, ← wd_mul_left P g (g⁻¹ * p), ← wd_mul_left P g 1 z.val,
      mul_one, mul_inv_cancel_left, hgz]
    exact he)
  rw [← wd_mul_left P g, mul_inv_cancel_left] at hb'
  refine ⟨a, b, (wd_triangle P a.val p (g * b.val)).trans ?_⟩
  rw [wd_comm P a.val p]
  omega

end Geometry

/- An infinite subgroup of a virtually cyclic group has finite index. -/
theorem finiteIndex_of_infinite_virtuallyCyclic [Group.IsVirtuallyCyclic G]
    (J : Subgroup G) [Infinite J] : J.FiniteIndex := by
  obtain ⟨K, hk, hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  obtain ⟨a, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hk
  have := infinite_of_finite_index ((zpowers a).subgroupOf J)
  obtain ⟨x, hx⟩ := exists_ne (1 : (zpowers a).subgroupOf J)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (show x.val.val ∈ zpowers a from x.property)
  have hn : m ≠ 0 := by
    rintro rfl
    exact hx (Subtype.ext (Subtype.ext (by simpa using hm.symm)))
  have : (zpowers (a ^ m)).IsFiniteRelIndex (zpowers a) := by
    rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_zpowers_zpow, Int.gcd]
    exact (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hn)).ne'
  have hle : zpowers (a ^ m) ≤ J := zpowers_le.mpr (hm.symm ▸ x.val.property)
  exact isFiniteRelIndex_top_iff.mp ((isFiniteRelIndex_of_le_left _ hle).trans
    (isFiniteRelIndex_top_iff.mpr hi))

private lemma relIndex_of_infinite_inf (H K : Subgroup G) [Group.IsVirtuallyCyclic K]
    [Infinite (H ⊓ K : Subgroup G)] : H.IsFiniteRelIndex K := by
  have : Infinite (H.subgroupOf K) := Infinite.of_injective
    (fun x : (H ⊓ K : Subgroup G) => (⟨⟨x.val, x.property.2⟩, x.property.1⟩ : H.subgroupOf K))
    (fun _ _ h => Subtype.ext (congrArg (fun z : H.subgroupOf K => z.val.val) h))
  exact isFiniteRelIndex_iff_finiteIndex.mpr (finiteIndex_of_infinite_virtuallyCyclic _)

/- Two virtually cyclic subgroups with infinite intersection are commensurable. -/
theorem commensurable_of_infinite_inf (H K : Subgroup G) [Group.IsVirtuallyCyclic H]
    [Group.IsVirtuallyCyclic K] [h : Infinite (H ⊓ K : Subgroup G)] : H.Commensurable K := by
  have : Infinite (K ⊓ H : Subgroup G) := by rw [inf_comm]; exact h
  exact ⟨relIndex_of_infinite_inf H K, relIndex_of_infinite_inf K H⟩

/- The elementary subgroup associated to the cyclic group generated by `g`. -/
def elementarySubgroup (g : G) : Subgroup G := commensurator (zpowers g)

/- An element lies in its elementary subgroup. -/
theorem mem_elementarySubgroup (g : G) : g ∈ elementarySubgroup g :=
  le_commensurator _ (mem_zpowers g)

/- In a hyperbolic group, an infinite cyclic subgroup has finite index in its elementary subgroup.
-/
theorem elementarySubgroup_finiteIndex (hG : Group.IsHyperbolic G) {g : G}
    (hg : ¬ IsOfFinOrder g) : (zpowers g).IsFiniteRelIndex (elementarySubgroup g) := by
  have := infinite_zpowers.mpr hg
  obtain ⟨ι, hι, P, δ, hd⟩ := hG
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * δ ≤ c := exists_nat_ge _
  obtain ⟨B, hb⟩ := virtuallyCyclic_segment P hd hc (zpowers g)
  exact segment_commensurator P hd hc (zpowers g) hb

/- In a hyperbolic group, the elementary subgroup of an infinite-order element is virtually cyclic.
-/
theorem elementarySubgroup_virtuallyCyclic (hG : Group.IsHyperbolic G) {g : G}
    (hg : ¬ IsOfFinOrder g) : Group.IsVirtuallyCyclic (elementarySubgroup g) := by
  have he : zpowers g ≤ elementarySubgroup g := le_commensurator _
  exact ⟨(zpowers g).subgroupOf (elementarySubgroup g),
    isCyclic_of_injective (subgroupOfEquivOfLe he).toMonoidHom (subgroupOfEquivOfLe he).injective,
    isFiniteRelIndex_iff_finiteIndex.mp (elementarySubgroup_finiteIndex hG hg)⟩

/- In a hyperbolic group, the elementary subgroup of an infinite-order element is its own
commensurator. -/
theorem elementarySubgroup_self (hG : Group.IsHyperbolic G) {g : G} (hg : ¬ IsOfFinOrder g) :
    commensurator (elementarySubgroup g) = elementarySubgroup g := by
  have h : (elementarySubgroup g).Commensurable (zpowers g) :=
    ⟨isFiniteRelIndex_of_le_left _ (le_commensurator _), elementarySubgroup_finiteIndex hG hg⟩
  exact h.eq

/- An infinite intersection with a cyclic group forces elementary containment. -/
private theorem le_elementarySubgroup {g : G} (K : Subgroup G) [Group.IsVirtuallyCyclic K]
    [Infinite (K ⊓ zpowers g : Subgroup G)] : K ≤ elementarySubgroup g := by
  unfold elementarySubgroup
  rw [← (commensurable_of_infinite_inf K (zpowers g)).eq]
  exact le_commensurator _

/- In a hyperbolic group, the elementary subgroup of an infinite-order element is the largest
virtually cyclic subgroup containing this element. -/
theorem elementarySubgroup_maximal (hG : Group.IsHyperbolic G) {g : G} (hg : ¬ IsOfFinOrder g) :
    IsGreatest {K : Subgroup G | g ∈ K ∧ Group.IsVirtuallyCyclic K} (elementarySubgroup g) := by
  refine ⟨⟨mem_elementarySubgroup g, elementarySubgroup_virtuallyCyclic hG hg⟩, ?_⟩
  rintro K ⟨hK, hvc⟩
  have : Infinite (K ⊓ zpowers g : Subgroup G) := by
    rw [inf_of_le_right (zpowers_le.mpr hK)]
    exact infinite_zpowers.mpr hg
  exact le_elementarySubgroup K

/- An infinite virtually cyclic group has a normal cyclic subgroup of finite index. -/
theorem normal_cyclic_generator (G : Type*) [Group G] [Infinite G] [Group.IsVirtuallyCyclic G] :
    ∃ a : G, (zpowers a).FiniteIndex ∧ (zpowers a).Normal ∧ ¬ IsOfFinOrder a ∧
      ∀ h : G, MulAut.conj h a = a ∨ MulAut.conj h a = a⁻¹ := by
  obtain ⟨K, hk, hi, hn⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨a, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hk
  have := infinite_of_finite_index (zpowers a)
  have ha : ¬ IsOfFinOrder a := by
    intro h
    have hz : Nat.card (zpowers a) = 0 := Nat.card_eq_zero_of_infinite
    rw [Nat.card_zpowers] at hz
    exact h.orderOf_pos.ne' hz
  refine ⟨a, hi, hn, ha, fun h => ?_⟩
  have he := Normal.map_conj_eq (zpowers a) h
  rw [MonoidHom.map_zpowers] at he
  change zpowers (MulAut.conj h a) = zpowers a at he
  exact ((zpowers_eq_zpowers_iff ha).mp he.symm).imp Eq.symm Eq.symm

/- Some common positive power of each element is preserved up to inversion. -/
private theorem virtuallyCyclic_power [Infinite G] [Group.IsVirtuallyCyclic G] :
    ∃ n : ℕ, 0 < n ∧ ∀ g h : G,
      MulAut.conj h (g ^ n) = g ^ n ∨ MulAut.conj h (g ^ n) = (g ^ n)⁻¹ := by
  obtain ⟨a, hi, hn, -, he⟩ := normal_cyclic_generator G
  refine ⟨(zpowers a).index, (zpowers a).index_pos, fun g h => ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp ((zpowers a).pow_index_mem g)
  rw [← hk, map_zpow]
  rcases he h with e | e
  · left; rw [e]
  · right; rw [e, inv_zpow]

/- In a hyperbolic group, the elementary subgroup of an infinite-order element consists of the
elements which preserve or invert some positive power of it under conjugation. -/
theorem mem_elementarySubgroup_iff (hG : Group.IsHyperbolic G) {g : G} (hg : ¬ IsOfFinOrder g)
    (h : G) : h ∈ elementarySubgroup g ↔ ∃ n : ℕ, 0 < n ∧
      (h * g ^ n * h⁻¹ = g ^ n ∨ h * g ^ n * h⁻¹ = (g ^ n)⁻¹) := by
  constructor
  · intro hh
    have : Group.IsVirtuallyCyclic (elementarySubgroup g) :=
      elementarySubgroup_virtuallyCyclic hG hg
    have := infinite_zpowers.mpr hg
    have he : zpowers g ≤ elementarySubgroup g := le_commensurator _
    have : Infinite (elementarySubgroup g) :=
      Infinite.of_injective (inclusion he) (inclusion_injective he)
    obtain ⟨n, hn, hpow⟩ := virtuallyCyclic_power (G := elementarySubgroup g)
    refine ⟨n, hn, ?_⟩
    rcases hpow ⟨g, mem_elementarySubgroup g⟩ ⟨h, hh⟩ with e | e
    · left; simpa [MulAut.conj_apply] using congrArg Subtype.val e
    · right; simpa [MulAut.conj_apply] using congrArg Subtype.val e
  rintro ⟨n, hn, hpow⟩
  have hle : zpowers (g ^ n) ≤ zpowers g := zpowers_le.mpr (pow_mem (mem_zpowers g) n)
  have : Infinite (zpowers (g ^ n) ⊓ zpowers g : Subgroup G) := by
    rw [inf_of_le_left hle]
    exact infinite_zpowers.mpr (fun e => hg (e.of_pow hn.ne'))
  unfold elementarySubgroup
  rw [← (commensurable_of_infinite_inf (zpowers (g ^ n)) (zpowers g)).eq,
    commensurator_mem_iff]
  have he : MulAut.conj h • zpowers (g ^ n) = zpowers (g ^ n) := by
    change (zpowers (g ^ n)).map (MulAut.conj h).toMonoidHom = _
    rw [MonoidHom.map_zpowers]
    change zpowers (h * g ^ n * h⁻¹) = _
    rcases hpow with e | e <;> simp [e]
  rw [he]

section Line

open MulAction

variable {X : Type*} [MulAction G X] {T : SimpleGraph X}

/- An invariant line with an action containing a nontrivial translation. -/
structure PeriodicLine (G : Type*) [Group G] {X : Type*} [MulAction G X] (T : SimpleGraph X) where
  /- The integer coordinate on the line. -/
  point : ℤ → X
  /- Distinct coordinates give distinct vertices. -/
  injective : Function.Injective point
  /- Consecutive coordinates give an edge. -/
  adjacent : ∀ i, T.Adj (point i) (point (i + 1))
  /- Every element translates the coordinates or reverses their order. -/
  action : ∀ g : G, (∃ b, ∀ i, g • point i = point (b + i)) ∨
    ∃ b, ∀ i, g • point i = point (b - i)
  /- One element acts by a positive translation. -/
  shift : ∃ (g : G) (n : ℤ), 0 < n ∧ ∀ i, g • point i = point (n + i)

namespace PeriodicLine

variable (L : PeriodicLine G T)

/- Finitely many consecutive edges represent all forward edge orbits. -/
theorem edge_representatives : ∃ S : Set ℤ, S.Finite ∧ ∀ i, ∃ j ∈ S, ∃ g : G,
    g • L.point j = L.point i ∧ g • L.point (j + 1) = L.point (i + 1) := by
  obtain ⟨g, n, hn, hg⟩ := L.shift
  refine ⟨Set.Ico 0 n, Set.finite_Ico _ _, fun i => ?_⟩
  refine ⟨i % n, ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, g ^ (i / n), ?_, ?_⟩
  · rw [zpow_smul_line hg, mul_comm, add_comm, Int.emod_add_mul_ediv]
  · rw [zpow_smul_line hg, ← add_assoc, mul_comm, add_comm (n * _), Int.emod_add_mul_ediv]

/- For a virtually cyclic group, stabilizers on its periodic line are finite. -/
private theorem finite_stabilizer [Group.IsVirtuallyCyclic G] (i : ℤ) :
    Finite (stabilizer G (L.point i)) := by
  by_contra h
  have : Infinite (stabilizer G (L.point i)) := not_finite_iff_infinite.mp h
  have := finiteIndex_of_infinite_virtuallyCyclic (stabilizer G (L.point i))
  let K := (stabilizer G (L.point i)).normalCore
  obtain ⟨g, n, hn, hg⟩ := L.shift
  have hfix := mem_stabilizer_iff.mp (normalCore_le _ (K.pow_index_mem g))
  have hm := zpow_smul_line hg (K.index : ℤ) i
  rw [zpow_natCast, hfix] at hm
  have he := L.injective hm
  have hpos : 0 < (K.index : ℤ) * n := mul_pos (by exact_mod_cast K.index_pos) hn
  omega

/- A virtually cyclic action on a periodic line has finite kernel on the line. -/
theorem finite_kernel [Group.IsVirtuallyCyclic G] :
    Finite (⨅ i : ℤ, stabilizer G (L.point i) : Subgroup G) := by
  have := L.finite_stabilizer 0
  exact Finite.of_injective (inclusion (iInf_le (fun i => stabilizer G (L.point i)) 0))
    (inclusion_injective _)

end PeriodicLine

end Line

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
