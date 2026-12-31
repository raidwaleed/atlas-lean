/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.FaithfulSoluble
import MathlibExt.GroupTheory.Endotrivial.SylowTransport

/-!
# Fixed subgroups of coprime operators: centralizers, fusion, factorizations and indices

Let `M` consist of the elements fixed by a set of automorphisms of a finite group, each of order
coprime to the order of the group. If the centralizer in the whole group of a subgroup `U` of `M` is
contained in `M`, then so is its normalizer; if `U` is also a `p`-group, then `M` contains a Sylow
`p`-subgroup of the whole group. If an automorphism of order coprime to the order of the group fixes
a `p`-subgroup `R` elementwise, and `R` normalizes a `p`-subgroup `P` mapped to itself by the
automorphism, which fixes every element of `P` commuting with `R`, then it fixes `P` elementwise.
This is Thompson's lemma on the action of a product of a `p`-group and a `p'`-group.

For a finite soluble group acting coprimely, every conjugation between subsets of the fixed subgroup
is realized, elementwise, by a fixed element. If a simple group is the product of a proper stable
subgroup and a subgroup `K`, only the operators acting trivially fix every point of `K`. For a
soluble coprime action with fixed subgroup `M`, the index of `M ⊓ U` in a stable subgroup `U`
divides the index of `M ⊓ V` in a stable subgroup `V` containing it; and if no prime divides all
three of the indices of two stable subgroups and of `M`, every double coset of the two has a fixed
representative.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

section CentralizerControl

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

/- In a finite group, a nontrivial `p`-subgroup is not its own commutator with a `p`-subgroup
normalizing it. -/
private theorem commutator_ne_self [Finite G] {p : ℕ} [Fact p.Prime] {P R : Subgroup G}
    (hP : IsPGroup p P)
    (hR : IsPGroup p R) (hn : R ≤ normalizer (P : Set G)) (hb : P ≠ ⊥) : ⁅P, R⁆ ≠ P := by
  intro h
  set T : Subgroup G := P ⊔ R
  have hT : IsPGroup p T := by
    rw [show T = R ⊔ P from sup_comm _ _]
    exact hR.to_sup_of_normal_right' hP hn
  have := hT.isNilpotent
  obtain ⟨n, hn'⟩ := (isNilpotent_iff_lowerCentralSeries T).mp this
  have key : ∀ k : ℕ, P ≤ T.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact le_sup_left
    | succ k ih =>
      rw [lowerCentralSeries_succ]
      exact h.ge.trans (commutator_mono ih le_sup_right)
  exact hb (le_bot_iff.mp ((key n).trans hn'.le))

/-- Thompson's lemma for one automorphism `α` of a finite group, with the order of `α` coprime to
that of the group. If `α` fixes pointwise a `p`-subgroup `R` normalizing an `α`-invariant
`p`-subgroup `P`, and fixes every element of `P` commuting with `R`, then it fixes `P`
elementwise. -/
theorem fixes_of_fixes_centralizer [Finite G] {p : ℕ} [Fact p.Prime] (α : MulAut G)
    (co : Nat.Coprime (orderOf α) (Nat.card G)) {R P : Subgroup G} (hR : IsPGroup p R)
    (hRα : ∀ r ∈ R, α r = r) (hP : IsPGroup p P) (hPα : ∀ x ∈ P, α x ∈ P)
    (hn : R ≤ normalizer (P : Set G)) (hC : ∀ x ∈ P, (∀ r ∈ R, Commute r x) → α x = x) :
    ∀ x ∈ P, α x = x := by
  induction h : Nat.card P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
  intro x hx
  rcases eq_or_ne P ⊥ with rfl | hb
  · rw [mem_bot.mp hx, map_one]
  have hle : ⁅P, R⁆ ≤ P := le_normalizer_iff_commutator_le_left.mp hn
  have hlt : Nat.card (⁅P, R⁆ : Subgroup G) < n :=
    (card_lt_of_lt (lt_of_le_of_ne hle (commutator_ne_self hP hR hn hb))).trans_eq h
  have hcomm : ∀ y ∈ ⁅P, R⁆, α y = y := by
    refine ih _ hlt (hP.to_le hle) (fun y hy => ?_) (normalizer_commutator_ge_right P R)
      (fun y hy => hC y (hle hy)) rfl
    have hmap : (⁅P, R⁆ : Subgroup G).map α.toMonoidHom ≤ ⁅P, R⁆ := by
      rw [map_commutator]
      refine commutator_mono ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩; exact hPα z hz
      · rintro _ ⟨z, hz, rfl⟩; exact (hRα z hz).symm ▸ hz
    exact hmap ⟨y, hy, rfl⟩
  refine apply_eq_self_of_fixed_diff α co (hC _ (P.mul_mem (P.inv_mem hx) (hPα x hx)) ?_)
  intro r hr
  have h1 := hcomm _ (commutator_mem_commutator hx hr)
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hRα r hr] at h1
  have h2 : α x * r * (α x)⁻¹ = x * r * x⁻¹ := mul_right_cancel h1
  change r * (x⁻¹ * α x) = x⁻¹ * α x * r
  calc r * (x⁻¹ * α x) = x⁻¹ * (x * r * x⁻¹) * α x := by group
    _ = x⁻¹ * α x * r := by rw [← h2]; group

/-- Let `M` be the fixed subgroup of a set `B` of automorphisms of a group `G`, each of order
coprime to `|G|`. If `M` contains the centralizer in `G` of a subgroup `U` of `M`, then it contains
the normalizer of `U` in `G`. -/
theorem normalizer_le_of_centralizer_le {B : Set (MulAut G)}
    (co : ∀ α ∈ B, Nat.Coprime (orderOf α) (Nat.card G)) {M U : Subgroup G}
    (hM : ∀ x, x ∈ M ↔ ∀ α ∈ B, α x = x) (hU : U ≤ M) (hC : centralizer (U : Set G) ≤ M) :
    normalizer (U : Set G) ≤ M := by
  intro x hx
  refine (hM x).mpr fun α hα => ?_
  refine apply_eq_self_of_fixed_diff α (co α hα) ((hM _).mp (hC ?_) α hα)
  refine mem_centralizer_iff.mpr fun u hu => ?_
  have h1 : α (x * u * x⁻¹) = x * u * x⁻¹ :=
    (hM _).mp (hU ((mem_normalizer_iff.mp hx u).mp hu)) α hα
  rw [map_mul, map_mul, map_inv, (hM u).mp (hU hu) α hα] at h1
  calc u * (x⁻¹ * α x) = x⁻¹ * (x * u * x⁻¹) * α x := by group
    _ = x⁻¹ * α x * u := by rw [← h1]; group

/-- Let `M` be the fixed subgroup of a set `B` of automorphisms of a finite group `G`, each of order
coprime to `|G|`, and let `R` be a `p`-subgroup of `M`. If `M` contains the centralizer of `R` in
`G`, then it contains a Sylow `p`-subgroup of `G` that contains `R`. -/
theorem exists_sylow_le_of_centralizer_le [Finite G] {p : ℕ} [Fact p.Prime] {B : Set (MulAut G)}
    (co : ∀ α ∈ B, Nat.Coprime (orderOf α) (Nat.card G)) {M R : Subgroup G}
    (hM : ∀ x, x ∈ M ↔ ∀ α ∈ B, α x = x) (hR : IsPGroup p R) (hRM : R ≤ M)
    (hC : centralizer (R : Set G) ≤ M) : ∃ P : Sylow p G, R ≤ P ∧ (P : Subgroup G) ≤ M := by
  -- a maximal `p`-subgroup `Q` of `M` that contains `R`
  obtain ⟨Q, ⟨hQ, hRQ, hQM⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun Q : Subgroup G => IsPGroup p Q ∧ R ≤ Q ∧ Q ≤ M) ⟨R, hR, le_rfl, hRM⟩
  have hNQ : normalizer (Q : Set G) ≤ M :=
    normalizer_le_of_centralizer_le co hM hQM ((centralizer_le hRQ).trans hC)
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  -- if `Q` were smaller than `P`, its normalizer in `P` would be larger than `Q`
  have hPQ : (P : Subgroup G) ≤ Q := by
    by_contra hne
    have hlt := Endotrivial.normalizer_growth P.isPGroup.isNilpotent
      (lt_of_le_of_ne hP fun h => hne h.ge)
    exact hlt.not_ge (hmax ⟨P.isPGroup.to_le inf_le_left, hRQ.trans hlt.le,
      inf_le_right.trans hNQ⟩ hlt.le)
  exact ⟨P, hRQ.trans hP, hPQ.trans hQM⟩

/-- Let `M` be the fixed subgroup of a set `B` of automorphisms of a group `G`, each of order
coprime to `|G|`. If `M` contains the centralizer in `G` of an element `x`, then it contains every
nilpotent subgroup to which `x` belongs. -/
theorem le_of_isNilpotent_of_centralizer_le {B : Set (MulAut G)}
    (co : ∀ α ∈ B, Nat.Coprime (orderOf α) (Nat.card G)) {M K : Subgroup G}
    (hM : ∀ x, x ∈ M ↔ ∀ α ∈ B, α x = x) [Group.IsNilpotent K] {x : G} (hx : x ∈ K)
    (hC : centralizer {x} ≤ M) : K ≤ M := by
  have hxM : x ∈ M := hC (mem_centralizer_singleton_iff.mpr rfl)
  have hN : normalizer ((M ⊓ K : Subgroup G) : Set G) ≤ M := by
    refine normalizer_le_of_centralizer_le co hM inf_le_left (le_trans ?_ hC)
    exact centralizer_le (Set.singleton_subset_iff.mpr ⟨hxM, hx⟩)
  by_contra hne
  have hlt := Endotrivial.normalizer_growth (inferInstance : Group.IsNilpotent K)
    (lt_of_le_of_ne inf_le_right fun h => hne (h ▸ inf_le_left))
  exact hlt.not_ge (le_inf (inf_le_right.trans hN) inf_le_left)

end CentralizerControl

section StrongFusion

open Subgroup

variable {A G : Type} [Group A] [Group G] [Finite A] [Finite G]

omit [Finite G] in
/-- For a coprime action of a finite soluble group: if `g` conjugates a set `D` of fixed elements to
fixed elements, then a fixed element conjugates every element of `D` in the same way. -/
theorem exists_fixed_conj_eq_on [Group.IsSolvable A] (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (D : Set G) (g : G)
    (hD : ∀ x ∈ D, ∀ a, f a x = x) (hg : ∀ x ∈ D, ∀ a, f a (g * x * g⁻¹) = g * x * g⁻¹) :
    ∃ c : G, (∀ a, f a c = c) ∧ ∀ x ∈ D, c * x * c⁻¹ = g * x * g⁻¹ := by
  let _ : MulAction A (D → G) := MulAction.compHom (D → G) f
  let _ : MulAction G (D → G) := MulAction.compHom (D → G) (MulAut.conj : G →* MulAut G)
  obtain ⟨c, hc, hf⟩ := exists_fixed_smul_eq f co
    (fun a h u => funext fun x => by
      change f a (h * u x * h⁻¹) = f a h * f a (u x) * (f a h)⁻¹
      rw [map_mul, map_mul, map_inv])
    (fun x : D => (x : G)) (fun x : D => g * x * g⁻¹) ⟨g, rfl⟩
    (fun a => funext fun x => hD x x.2 a) (fun a => funext fun x => hg x x.2 a)
  exact ⟨c, hf, fun x hx => congrFun hc ⟨x, hx⟩⟩

omit [Finite A] [Finite G] in
/-- For a coprime action, if the centralizer of `x` in the whole group consists of fixed elements
and `g * x * g⁻¹` is fixed, then `g` is fixed. -/
theorem mem_fixedGroup_of_conj_mem (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) {x : G}
    (hx : centralizer {x} ≤ fixedGroup f ⊤) {g : G} (hg : g * x * g⁻¹ ∈ fixedGroup f ⊤) :
    g ∈ fixedGroup f ⊤ := by
  have hxM : x ∈ fixedGroup f ⊤ := hx (mem_centralizer_singleton_iff.mpr rfl)
  intro a ha
  apply apply_eq_self_of_fixed_diff (f a)
    (co.coprime_dvd_left ((orderOf_map_dvd f a).trans (orderOf_dvd_natCard a)))
  have h : g⁻¹ * f a g ∈ centralizer {x} := by
    have he := hg a ha
    rw [map_mul, map_mul, map_inv, hxM a ha] at he
    apply mem_centralizer_singleton_iff.mpr
    calc
      _ = g⁻¹ * (f a g * x * (f a g)⁻¹) * f a g := by group
      _ = _ := by rw [he]; group
  exact hx h a ha

end StrongFusion

section Factorization

open Subgroup

variable {A G : Type} [Group A] [Group G] [Finite A] [Finite G]

omit [Finite A] [Finite G] in
/-- If a simple group is the product of a proper stable subgroup `H` and a subgroup `K`, then only
the operators acting trivially fix every point of `K`. -/
theorem faithfulOn_of_mul_eq_univ [IsSimpleGroup G] (f : A →* MulAut G) (H K : Subgroup G)
    (hh : H ≠ ⊤) (ht : Stable f H) (hHK : ∀ x : G, ∃ k ∈ K, k⁻¹ * x ∈ H) : FaithfulOn f K := by
  have hle : differences f (kernelOn f K) ⊤ ≤ H := by
    rw [differences, closure_le]
    rintro _ ⟨x, -, a, ha, rfl⟩
    obtain ⟨k, hk, h⟩ := hHK x
    have he := H.mul_mem (H.inv_mem h) (ht.mem a h)
    simpa [map_mul, map_inv, ha k hk, mul_assoc] using he
  have hn : (differences f (kernelOn f K) ⊤).Normal :=
    normalizer_eq_top_iff.mp (top_le_iff.mp le_normalizer_differences)
  have hbot := hn.eq_bot_or_eq_top.resolve_right fun h => hh (top_le_iff.mp (h.ge.trans hle))
  exact fun a ha => MulEquiv.ext fun x =>
    le_fixedGroup_of_differences_eq_bot hbot (mem_top x) a ha

open MulAction
open scoped Pointwise

omit [Finite G] in
private theorem orbit_mk_card (L K : Subgroup G) (x : G) :
    Nat.card (orbit L (QuotientGroup.mk x : G ⧸ K)) = (MulAut.conj x • K).relIndex L := by
  have he : (QuotientGroup.mk x : G ⧸ K) = x • (QuotientGroup.mk 1 : G ⧸ K) := by
    change (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk (x * 1)
    rw [mul_one]
  rw [Nat.card_congr (orbitEquivQuotientStabilizer L _), he]
  change (stabilizer G (x • (QuotientGroup.mk 1 : G ⧸ K))).relIndex L = _
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  rfl

omit [Finite G] in
/-- The orbit of the trivial coset of `H` under a subgroup `K` has `H.relIndex K` elements. -/
theorem card_orbit_mk_one (H K : Subgroup G) :
    Nat.card (MulAction.orbit K (QuotientGroup.mk (1 : G) : G ⧸ H)) = H.relIndex K := by
  simpa only [map_one, one_smul] using orbit_mk_card K H (1 : G)

/-- In a finite group, if the relative index of `H` in `K` is the index of `H`, then every element
is the product of an element of `K` and one of `H`. -/
theorem exists_mem_of_relIndex_eq {H K : Subgroup G} (h : H.relIndex K = H.index) (x : G) :
    ∃ k ∈ K, k⁻¹ * x ∈ H := by
  have horb : Nat.card (MulAction.orbit K (QuotientGroup.mk (1 : G) : G ⧸ H)) = Nat.card (G ⧸ H) :=
    (card_orbit_mk_one H K).trans h
  have hs := ((Nat.bijective_iff_injective_and_card
    (Subtype.val : MulAction.orbit K (QuotientGroup.mk (1 : G) : G ⧸ H) → G ⧸ H)).mpr
      ⟨Subtype.val_injective, horb⟩).surjective
  obtain ⟨⟨z, hz⟩, e⟩ := hs (QuotientGroup.mk x)
  obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hz
  change QuotientGroup.mk ((k : G) * 1) = (QuotientGroup.mk x : G ⧸ H) at e
  exact ⟨k, k.2, by simpa using QuotientGroup.eq.mp e⟩

/-- In a finite group, if the indices of two subgroups `H` and `K` are coprime, then every element
is the product of an element of `K` and one of `H`. -/
theorem exists_mem_of_coprime_index {H K : Subgroup G}
    (hc : Nat.Coprime H.index K.index) (x : G) : ∃ k ∈ K, k⁻¹ * x ∈ H := by
  refine exists_mem_of_relIndex_eq ?_ x
  have h := hc.mul_dvd_of_dvd_of_dvd (index_dvd_of_le (H := H ⊓ K) inf_le_left)
    (index_dvd_of_le inf_le_right)
  have he := le_antisymm index_inf_le (Nat.le_of_dvd index_pos h)
  rw [index_inf] at he
  exact Nat.eq_of_mul_eq_mul_right index_pos he

end Factorization

section FixedIndex

open Subgroup
open scoped Pointwise

variable {A G : Type} [Group A] [Group G] [Finite A] [Finite G] [Group.IsSolvable A]
  {f : A →* MulAut G} {H K : Subgroup G} {p : ℕ} [Fact p.Prime]

/-- For a coprime action of a finite soluble group on a finite group, the index in the fixed group
of its intersection with a stable Sylow `p`-subgroup is not divisible by `p`. -/
theorem stable_sylow_fixed (co : Nat.Coprime (Nat.card A) (Nat.card G)) (P : Sylow p G)
    (hP : Stable f P.toSubgroup) : ¬ p ∣ P.toSubgroup.relIndex (fixedGroup f ⊤) := by
  let M := fixedGroup f ⊤
  let T : Sylow p M := Classical.choice inferInstance
  have hs : Stable f (T.toSubgroup.map M.subtype) := stable_of_le_fixedGroup (map_subtype_le _)
  obtain ⟨R, hR, ht⟩ := exists_le_stable_sylow co hs (T.isPGroup.map M.subtype)
  obtain ⟨g, hg, hf⟩ := exists_fixed_smul_sylow_eq f co R P ht hP
  let z : M := ⟨g, fun a _ => hf a⟩
  have hle : (z • T).toSubgroup ≤ P.toSubgroup.subgroupOf M := by
    rw [← hg, Sylow.smul_def, Sylow.smul_def]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨(y : G), hR ⟨y, hy, rfl⟩, rfl⟩
  exact fun h => (z • T).not_dvd_index (h.trans (index_dvd_of_le hle))

/-- For a coprime action of a finite soluble group on a finite group, the index of the fixed points
in a stable subgroup divides their index in the whole group. -/
theorem fixed_relIndex_dvd (co : Nat.Coprime (Nat.card A) (Nat.card G)) (hH : Stable f H) :
    (fixedGroup f ⊤).relIndex H ∣ (fixedGroup f ⊤).index := by
  let M := fixedGroup f ⊤
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, hP⟩ := exists_stable_sylow (subAct f H hH)
    (co.coprime_dvd_right H.card_subgroup_dvd_card) q
  let R := P.toSubgroup.map H.subtype
  have hr : R ≤ H := map_subtype_le _
  have hst : Stable f R := Stable.map_subtype hP
  have hi : R.relIndex H = P.toSubgroup.index := by
    rw [relIndex, ← comap_subtype, comap_map_eq_self_of_injective H.subtype_injective]
  have h1 : q ^ k ∣ M.relIndex R := by
    apply ((hq.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k).dvd_of_dvd_mul_right
    rw [← hi, ← inf_of_le_left hr, inf_relIndex_right, relIndex_inf_mul_relIndex,
      inf_comm M, ← relIndex_inf_mul_relIndex]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨Q, hrq, ht⟩ := exists_le_stable_sylow co hst (P.isPGroup.map H.subtype)
  have h2 : M.relIndex R ∣ M.relIndex Q.toSubgroup := by
    obtain ⟨a, ha⟩ := (P.isPGroup.map H.subtype).index (M.subgroupOf R)
    obtain ⟨b, hb⟩ := Q.isPGroup.index (M.subgroupOf Q.toSubgroup)
    change M.relIndex R = q ^ a at ha
    change M.relIndex Q.toSubgroup = q ^ b at hb
    have hle : M.relIndex R ≤ M.relIndex Q.toSubgroup :=
      relIndex_le_of_le_right hrq (Nat.card_pos (α := Q.toSubgroup ⧸ M.subgroupOf Q.toSubgroup)).ne'
    rw [ha, hb, Nat.pow_le_pow_iff_right hq.one_lt] at hle
    rwa [ha, hb, Nat.pow_dvd_pow_iff_le_right hq.one_lt]
  apply ((hq.coprime_iff_not_dvd.mpr (stable_sylow_fixed co Q ht)).pow_left k).dvd_of_dvd_mul_left
  change q ^ k ∣ Q.toSubgroup.relIndex M * M.index
  rw [← index_inf, inf_comm, index_inf]
  exact dvd_mul_of_dvd_left (h1.trans h2) _

/-- For a coprime action of a finite soluble group on a finite group, the index of the fixed points
in a stable subgroup divides their index in any larger stable subgroup. -/
theorem fixed_relIndex_mono (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hH : Stable f H) (hK : Stable f K) (h : H ≤ K) :
    (fixedGroup f ⊤).relIndex H ∣ (fixedGroup f ⊤).relIndex K := by
  have hs : Stable (subAct f K hK) (H.subgroupOf K) := by
    apply Stable.of_mem
    intro a x hx
    exact hH.mem a hx
  have he : fixedGroup (subAct f K hK) ⊤ = (fixedGroup f ⊤).subgroupOf K := by
    ext x
    exact ⟨fun hx a ha => congrArg Subtype.val (hx a ha),
      fun hx a ha => Subtype.ext (show (f a x : G) = x from hx a ha)⟩
  have hd := fixed_relIndex_dvd (co.coprime_dvd_right K.card_subgroup_dvd_card) hs
  rw [he, relIndex_subgroupOf h] at hd
  exact hd

open MulAction

private theorem sum_orbits {X L : Type} [Group L] [MulAction L X] [Finite X]
    [Fintype (orbitRel.Quotient L X)] (S : Set X) :
    ∑ q : orbitRel.Quotient L X, Nat.card ↥(q.orbit ∩ S) = Nat.card S := by
  classical
  let _ := Fintype.ofFinite X
  let f : X → orbitRel.Quotient L X := fun x => Quotient.mk'' x
  have he (q : orbitRel.Quotient L X) :
      Nat.card ↥(q.orbit ∩ S) = (S.toFinset.filter fun x => f x = q).card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1
    ext x
    simp only [Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter, f,
      orbitRel.Quotient.mem_orbit, and_comm]
  simp_rw [he]
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x)),
    Set.toFinset_card, Nat.card_eq_fintype_card]

private theorem all_orbits {X L : Type} [Group L] [MulAction L X] [Finite X]
    (S : Set X) (hS : S.Nonempty)
    (hle : ∀ x ∈ S, Nat.card X * Nat.card ↥(orbit L x ∩ S) ≤ Nat.card S * Nat.card (orbit L x)) :
    ∀ x : X, (orbit L x ∩ S).Nonempty ∧
      Nat.card X * Nat.card ↥(orbit L x ∩ S) = Nat.card S * Nat.card (orbit L x) := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient L X)
  have hs : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨hS.to_subtype, inferInstance⟩
  have hb (q : orbitRel.Quotient L X) :
      Nat.card X * Nat.card ↥(q.orbit ∩ S) ≤ Nat.card S * Nat.card (q.orbit) := by
    rcases (q.orbit ∩ S).eq_empty_or_nonempty with he | ⟨x, hx, hxs⟩
    · simp [he]
    rw [← orbitRel.Quotient.mem_orbit.mp hx, orbitRel.Quotient.orbit_mk]
    exact hle x hxs
  have ha : ∑ q : orbitRel.Quotient L X, Nat.card q.orbit = Nat.card X := by
    simpa using sum_orbits (L := L) (Set.univ : Set X)
  have ht : ∑ q : orbitRel.Quotient L X, Nat.card X * Nat.card ↥(q.orbit ∩ S) =
      ∑ q : orbitRel.Quotient L X, Nat.card S * Nat.card q.orbit := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_orbits, ha, mul_comm]
  intro x
  have he : Nat.card X * Nat.card ↥(orbit L x ∩ S) = Nat.card S * Nat.card (orbit L x) :=
    (Finset.sum_eq_sum_iff_of_le (fun q _ => hb q)).mp ht (Quotient.mk'' x) (Finset.mem_univ _)
  refine ⟨?_, he⟩
  have : Nonempty (orbit L x) := ⟨⟨x, mem_orbit_self x⟩⟩
  have hpos : 0 < Nat.card X * Nat.card ↥(orbit L x ∩ S) := by
    rw [he]; exact Nat.mul_pos hs Nat.card_pos
  exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left hpos)).1

omit [Finite G] in
private theorem orbit_one_iff (M K : Subgroup G) (z : G ⧸ K) :
    z ∈ orbit M (QuotientGroup.mk 1 : G ⧸ K) ↔ ∃ x ∈ M, z = QuotientGroup.mk x := by
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, congrArg QuotientGroup.mk (mul_one (x : G))⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, congrArg QuotientGroup.mk (mul_one x)⟩

omit [Finite G] in
private theorem orbit_inter_fixed (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hH : Stable f H) (hK : Stable f K) {x : G} (hx : x ∈ fixedGroup f ⊤) :
    orbit H (QuotientGroup.mk x : G ⧸ K) ∩ orbit (fixedGroup f ⊤) (QuotientGroup.mk 1 : G ⧸ K) =
      orbit (fixedGroup f ⊤ ⊓ H : Subgroup G) (QuotientGroup.mk x : G ⧸ K) := by
  let _ := MulAction.compHom G f
  let _ : QuotientAction A K := ⟨fun a {g y} h => by
    change (f a g)⁻¹ * f a y ∈ K
    rw [← map_inv, ← map_mul]
    exact hK.mem a h⟩
  have hs (a : A) (u : H) (z : G ⧸ K) : a • (u • z) = subAct f H hH a u • (a • z) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact congrArg QuotientGroup.mk (map_mul (f a) u.val g)
  ext z
  rw [Set.mem_inter_iff, mem_orbit_iff, orbit_one_iff, mem_orbit_iff]
  constructor
  · rintro ⟨hor, y, hy, rfl⟩
    obtain ⟨u, hu, hf⟩ := exists_fixed_smul_eq (subAct f H hH)
      (co.coprime_dvd_right H.card_subgroup_dvd_card) hs _ _ hor
      (fun a => congrArg QuotientGroup.mk (hx a (mem_top a)))
      (fun a => congrArg QuotientGroup.mk (hy a (mem_top a)))
    exact ⟨⟨u, fun a _ => congrArg Subtype.val (hf a), u.property⟩, hu⟩
  · rintro ⟨⟨u, hu, hu'⟩, rfl⟩
    exact ⟨⟨⟨u, hu'⟩, rfl⟩, u * x, (fixedGroup f ⊤).mul_mem hu hx, rfl⟩

private theorem numeric_bound {a u v w m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u ∣ a) (hv' : v ∣ a) (hw : w ∣ u) (hw' : w ∣ v)
    (hm : a ∣ u * m) (hn : a ∣ v * n) (hc : Nat.Coprime (Nat.gcd m n) a) :
    w * a ≤ u * v := by
  obtain ⟨x, hx⟩ := hu'
  obtain ⟨y, hy⟩ := hv'
  have hxm := Nat.dvd_of_mul_dvd_mul_left hu (hx ▸ hm : u * x ∣ u * m)
  have hyn := Nat.dvd_of_mul_dvd_mul_left hv (hy ▸ hn : v * y ∣ v * n)
  have hxy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hxm)
      ((Nat.gcd_dvd_right _ _).trans hyn))
      ((Nat.gcd_dvd_left _ _).trans (dvd_of_mul_left_eq u hx.symm))
  obtain ⟨j, hj⟩ := hw'
  have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hw hu
  have hxj : x ∣ j := by
    apply hxy.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hwpos
    rw [← mul_assoc, ← hj, ← hy, hx]
    obtain ⟨s, hs⟩ := hw
    rw [hs, mul_right_comm]
    exact dvd_mul_right _ _
  rw [hx, hj, mul_left_comm w u]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_mul_pos_left
    (show 0 < w * j from hj ▸ hv)) hxj))

private theorem scale_bound {a u v w m n r s : ℕ} (hw : 0 < w) (hv : 0 < v) (hm : 0 < m)
    (hs : 0 < s) (hn : v * n = m * a) (hr : w * r = s * u) (h : w * a ≤ u * v) :
    n * s ≤ m * r ∧ (n * s = m * r → w * a = u * v) := by
  have he : (w * v) * (n * s) = (m * s) * (w * a) := by
    calc
      _ = w * (v * n) * s := by ac_rfl
      _ = _ := by rw [hn]; ac_rfl
  have he' : (w * v) * (m * r) = (m * s) * (u * v) := by
    calc
      _ = m * (w * r) * v := by ac_rfl
      _ = _ := by rw [hr]; ac_rfl
  constructor
  · apply le_of_mul_le_mul_left _ (Nat.mul_pos hw hv)
    rw [he, he']
    exact Nat.mul_le_mul_left _ h
  · intro e
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hs)
    rw [← he, ← he', e]

private theorem fixed_orbit_bound (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hH : Stable f H) (hK : Stable f K)
    (hgcd : Nat.Coprime (Nat.gcd H.index K.index) (fixedGroup f ⊤).index)
    {x : G} (hx : x ∈ fixedGroup f ⊤) :
    let M := fixedGroup f ⊤
    let T := MulAut.conj x • K
    K.index * T.relIndex (M ⊓ H) ≤ K.relIndex M * T.relIndex H ∧
    (K.index * T.relIndex (M ⊓ H) = K.relIndex M * T.relIndex H →
      M.relIndex (H ⊓ T) * M.index = M.relIndex H * M.relIndex K) := by
  intro M T
  have hT : Stable f T := by
    apply Stable.of_mem
    rintro a _ ⟨z, hz, rfl⟩
    refine ⟨f a z, hK.mem a hz, ?_⟩
    change MulAut.conj x (f a z) = f a (MulAut.conj x z)
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, hx a (mem_top a)]
  have hHT : Stable f (H ⊓ T) := hH.inf hT
  have he : M.relIndex T = M.relIndex K := by
    have hh : MulAut.conj x • M = M :=
      mem_normalizer_iff_map_conj_eq.mp (le_normalizer hx)
    exact (congrArg (fun U : Subgroup G => U.relIndex T) hh.symm).trans
      (relIndex_pointwise_smul (MulAut.conj x) M K)
  have hi (U : Subgroup G) : M.relIndex U * U.index = U.relIndex M * M.index := by
    rw [← index_inf, inf_comm, index_inf]
  have hp (U V : Subgroup G) : 0 < U.relIndex V := (U.subgroupOf V).index_pos
  have hb : M.relIndex (H ⊓ T) * M.index ≤ M.relIndex H * M.relIndex K := by
    apply numeric_bound (hp M H) (hp M K) (fixed_relIndex_dvd co hH) (fixed_relIndex_dvd co hK)
      (fixed_relIndex_mono co hHT hH inf_le_left) _ _ _ hgcd
    · rw [← he]; exact fixed_relIndex_mono co hHT hT inf_le_right
    · rw [hi]; exact dvd_mul_left _ _
    · rw [hi]; exact dvd_mul_left _ _
  have hr : M.relIndex (H ⊓ T) * T.relIndex H = T.relIndex (M ⊓ H) * M.relIndex H := by
    rw [inf_comm H T, relIndex_inf_mul_relIndex, relIndex_inf_mul_relIndex, inf_comm M T]
  exact scale_bound (hp M (H ⊓ T)) (hp M K) (hp K M) (hp T (M ⊓ H)) (hi K) hr hb

/-- For a coprime action of a finite soluble group on a finite group, let `H` and `K` be stable
subgroups, and let the fixed-point index of a subgroup be the index in it of its fixed points. If no
prime divides all three of the indices of `H`, `K` and the fixed subgroup, then every double coset
of `H` and `K` has a fixed representative, and for every fixed `x` the fixed-point index of
`H ⊓ x K x⁻¹` times the index of the fixed subgroup is the product of the fixed-point indices of `H`
and `K`. -/
theorem fixed_triple_product (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hH : Stable f H) (hK : Stable f K)
    (hgcd : Nat.Coprime (Nat.gcd H.index K.index) (fixedGroup f ⊤).index) :
    (∀ g : G, ∃ h ∈ H, ∃ x ∈ fixedGroup f ⊤, ∃ k ∈ K, g = h * x * k) ∧
    ∀ x ∈ fixedGroup f ⊤,
      (fixedGroup f ⊤).relIndex (H ⊓ (MulAut.conj x • K)) * (fixedGroup f ⊤).index =
        (fixedGroup f ⊤).relIndex H * (fixedGroup f ⊤).relIndex K := by
  let M := fixedGroup f ⊤
  let S := orbit M (QuotientGroup.mk 1 : G ⧸ K)
  have hS : S.Nonempty := ⟨_, mem_orbit_self _⟩
  have he := all_orbits (L := H) S hS (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (orbit_one_iff M K z).mp hz
    unfold S M
    rw [orbit_inter_fixed co hH hK hx, orbit_mk_card, orbit_mk_card H,
      card_orbit_mk_one]
    exact (fixed_orbit_bound co hH hK hgcd hx).1)
  constructor
  · intro g
    obtain ⟨z, hz, hzs⟩ := (he (QuotientGroup.mk g)).1
    obtain ⟨x, hx, rfl⟩ := (orbit_one_iff M K z).mp hzs
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp (orbit_eq_iff.mp (orbit_eq_iff.mpr hz).symm)
    change (QuotientGroup.mk (h.val * x) : G ⧸ K) = QuotientGroup.mk g at hh
    exact ⟨h, h.2, x, hx, _, QuotientGroup.eq.mp hh, (mul_inv_cancel_left _ _).symm⟩
  · intro x hx
    have h := (he (QuotientGroup.mk x)).2
    unfold S M at h
    rw [orbit_inter_fixed co hH hK hx, orbit_mk_card, orbit_mk_card H,
      card_orbit_mk_one] at h
    exact (fixed_orbit_bound co hH hK hgcd hx).2 h

end FixedIndex

end MathlibExt.GroupTheory.CoprimeAction
