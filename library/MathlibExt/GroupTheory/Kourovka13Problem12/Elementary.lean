/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Basic
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Subgroups with finite commutator sets in hyperbolic groups

Hyperbolic groups have finitely many conjugacy classes of finite subgroups by O. V. Bogopolski and
V. N. Gerasimov, *Finite subgroups of hyperbolic groups*, Algebra i Logika 34 (1995).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup
open scoped commutatorElement

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)
  {δ : ℝ} (hδ : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
  {c : ℕ} (hc : 2 * δ ≤ c)

include hδ hc

/- If the word metric is `δ`-hyperbolic and `2 * δ ≤ c`, every finite subgroup is conjugate into
the word ball of radius `2 * c + 1`. -/
theorem finite_subgroup_conjugate (H : Subgroup G) [Finite H] :
    ∃ p, ∀ g : H, wd P p (g.val * p) ≤ 2 * c + 1 := by
  classical
  let _ := Fintype.ofFinite H
  let R (p : G) := Finset.univ.sup fun h : H => wd P p h
  have hR (p : G) (h : H) : wd P p h ≤ R p :=
    Finset.le_sup (f := fun h : H => wd P p h) (Finset.mem_univ h)
  have hex : ∃ n, ∃ p, R p = n := ⟨_, 1, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin (q : G) : R p ≤ R q := hp.le.trans (Nat.find_min' hex ⟨q, rfl⟩)
  have hsmall (g : H) : wd P p (g.val * p) ≤ 2 * c + 1 := by
    let L := wd P p (g.val * p)
    obtain ⟨σ, hs, ht, hσ⟩ := exists_geodesic P p (g.val * p)
    let m := σ (L / 2)
    have ha : wd P p m = L / 2 := by
      simpa only [hs, Nat.sub_zero] using hσ 0 (L / 2) (Nat.zero_le _) (Nat.div_le_self _ _)
    have hb : wd P m (g.val * p) = L - L / 2 := by
      simpa only [L, ht] using hσ (L / 2) L (Nat.div_le_self _ _) le_rfl
    have hmiddle (h : H) : wd P m h + L / 2 ≤ R p + c := by
      have hx := hR p h
      have hy : wd P (g.val * p) h ≤ R p := by
        rw [← wd_mul_left P g.val⁻¹, inv_mul_cancel_left]
        exact hR p (g⁻¹ * h)
      have hf := four_point P hδ hc (h : G) p m (g.val * p)
      rw [wd_comm P (h : G) _, wd_comm P (h : G) _, wd_comm P (h : G) _] at hf
      have hd : wd P p (g.val * p) = L := rfl
      omega
    have hub : R m ≤ R p + c - L / 2 := Finset.sup_le fun h _ => by
      have := hmiddle h
      omega
    have hm := hmin m
    have := hmiddle 1
    change L ≤ _
    omega
  exact ⟨p, hsmall⟩

/- For finitely many generators with a `δ`-hyperbolic word metric and `2 * δ ≤ c`, a finite
subgroup has at most as many elements as the word ball of radius `2 * c + 1`. -/
theorem finite_subgroup_bound [Finite ι] (H : Subgroup G) [Finite H] :
    Nat.card H ≤ Nat.card {g : G | P.wordLength g ≤ 2 * c + 1} := by
  obtain ⟨p, hsmall⟩ := finite_subgroup_conjugate P hδ hc H
  have : Finite {g : G | P.wordLength g ≤ 2 * c + 1} := (ball_finite P _).to_subtype
  exact Nat.card_le_card_of_injective (fun g : H =>
    (⟨p⁻¹ * (g.val * p), hsmall g⟩ : {g : G | P.wordLength g ≤ 2 * c + 1}))
    (fun g h e => Subtype.ext (mul_right_cancel (mul_left_cancel (congrArg Subtype.val e))))

/- An infinite subgroup with finitely many commutators of a hyperbolic group has an element of
infinite order. -/
private theorem infinite_order_of_finite_commutators [Finite ι] (H : Subgroup G)
    [Finite (commutatorSet H)] [Infinite H] : ∃ a : H, ¬ IsOfFinOrder a := by
  by_contra! ht
  let N := Nat.card {g : G | P.wordLength g ≤ 2 * c + 1} + 1
  let e := Infinite.natEmbedding H
  let f (i : Fin N) := e i.val
  let K := closure (Set.range f)
  have : Group.FG K := by
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨_, rfl, Set.finite_range f⟩
  have : Finite (commutatorSet K) := by
    apply Finite.of_injective (fun g : commutatorSet K =>
      (⟨K.subtype g.val, by
        obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp g.property
        exact mem_commutatorSet_iff.mpr ⟨K.subtype a, K.subtype b,
          by rw [← map_commutatorElement, hab]⟩⟩ : commutatorSet H))
    intro a b h
    have e' := congrArg (fun x : commutatorSet H => x.val) h
    exact Subtype.ext (K.subtype_injective e')
  have htor : IsMulTorsion H := ht
  let _ : CommGroup (center K) := { (inferInstance : Group (center K)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x.val) }
  have : Finite (center K) := CommGroup.finite_of_fg_isMulTorsion (center K)
    ((htor.subgroup K).subgroup (center K))
  have : Finite K := Nat.finite_of_card_ne_zero (by
    rw [← card_mul_index (center K)]
    exact mul_ne_zero Nat.card_pos.ne' (center K).index_ne_zero)
  let J := K.map H.subtype
  have : Finite J := (Set.finite_range (fun k : K => (k.val : G))).subset
    (by rintro _ ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩) |>.to_subtype
  let j : Fin N → J := fun i => ⟨f i, f i, subset_closure ⟨i, rfl⟩, rfl⟩
  have hle := Nat.card_le_card_of_injective j (fun a b he =>
    Fin.val_injective (e.injective (Subtype.ext (congrArg (fun t : J => t.val) he))))
  rw [Nat.card_fin] at hle
  exact Nat.not_succ_le_self _ (hle.trans (finite_subgroup_bound P hδ hc J))

/- For finitely many generators with a hyperbolic word metric, translation by a power `w` of `a`
has displacement at least `|w| - B` on any segment joining `1` to `w`, where `B` is independent of
the exponent. -/
theorem power_segment_displacement [Finite ι] (a : G) :
    ∃ B : ℕ, ∀ (n : ℕ) (p : G), wd P 1 p + wd P p (a ^ n) = P.wordLength (a ^ n) →
      P.wordLength (a ^ n) ≤ wd P p (a ^ n * p) + B := by
  let f (p : G) := p⁻¹ * (a * p)
  let S := {p : G | P.wordLength (f p) ≤ P.wordLength a + c}
  have hf : (f '' S).Finite := (ball_finite P _).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  obtain ⟨T, _, hT, he⟩ := hf.exists_subset_finite_image_eq (Set.Subset.refl _)
  obtain ⟨R, hR⟩ := (hT.image P.wordLength).bddAbove
  refine ⟨2 * R, ?_⟩
  intro n p hp
  have hsmall : p ∈ S := by
    have hstep : wd P (a ^ n) (a * a ^ n) = P.wordLength a := by
      rw [← pow_succ', pow_succ, wd, inv_mul_cancel_left]
    have hl := wd_triangle P 1 a (a * p)
    have hr := wd_triangle P (a ^ n) (a * a ^ n) (a * p)
    rw [wd_mul_left, hstep, wd_comm P (a ^ n) p] at hr
    rw [show wd P 1 a = P.wordLength a by simp [wd],
      show wd P a (a * p) = wd P 1 p by simp [wd]] at hl
    have h := four_point P hδ hc 1 p (a ^ n) (a * p)
    rw [show wd P 1 (a ^ n) = P.wordLength (a ^ n) by simp [wd]] at h
    change wd P p (a * p) ≤ _
    omega
  have hf' : f p ∈ f '' T := he.symm ▸ (Set.mem_image_of_mem f hsmall)
  obtain ⟨q, hq, heq⟩ := hf'
  have hq' : P.wordLength q ≤ R := hR (Set.mem_image_of_mem _ hq)
  have hk : MulAut.conj q⁻¹ a = MulAut.conj p⁻¹ a := by
    simpa [f, MulAut.conj_apply, mul_assoc] using heq
  have he' : MulAut.conj q⁻¹ (a ^ n) = MulAut.conj p⁻¹ (a ^ n) := by rw [map_pow, map_pow, hk]
  simp only [MulAut.conj_apply, inv_inv] at he'
  have hid : a ^ n = q * (p⁻¹ * (a ^ n * p)) * q⁻¹ := by
    rw [← mul_assoc p⁻¹, ← he']
    group
  have h₁ := P.wordLength_mul_le (q * (p⁻¹ * (a ^ n * p))) q⁻¹
  have h₂ := P.wordLength_mul_le q (p⁻¹ * (a ^ n * p))
  rw [← hid, P.wordLength_inv] at h₁
  unfold wd
  omega

/- Let the word metric be `δ`-hyperbolic with `2 * δ ≤ c`. If `w` is long enough and moves the
points on its geodesics almost by its length, each `x` lies within `P.wordLength w + wd P x (w * x)`
of a power of `w`. -/
theorem near_orbit_of_displacement {w x : G} {B : ℕ}
    (hB : ∀ p : G, wd P 1 p + wd P p w = P.wordLength w →
      P.wordLength w ≤ wd P p (w * p) + B)
    (hD : 4 * B + 6 * c + 2 < P.wordLength w) :
    ∃ k : ℤ, wd P (w ^ k) x ≤ P.wordLength w + wd P x (w * x) := by
  classical
  let D := P.wordLength w
  have hD' : 4 * B + 6 * c + 2 < D := hD
  obtain ⟨σ, h0, h1, hσ⟩ := exists_geodesic P 1 w
  rw [show wd P 1 w = D by simp [D, wd]] at h1 hσ
  have hleft (i : ℕ) (hi : i ≤ D) : wd P 1 (σ i) = i := by
    simpa only [h0, Nat.sub_zero] using hσ 0 i (Nat.zero_le _) hi
  have hright (i : ℕ) (hi : i ≤ D) : wd P (σ i) w = D - i := by
    simpa only [h1] using hσ i D hi le_rfl
  let A : Set G := {g | ∃ k : ℤ, ∃ i ≤ D, g = w ^ k * σ i}
  have hm (q : G) (hq : q ∈ A) (j : ℤ) : w ^ j * q ∈ A := by
    obtain ⟨k, i, hi, rfl⟩ := hq
    exact ⟨j + k, i, hi, by rw [zpow_add, mul_assoc]⟩
  have hex : ∃ r, ∃ p ∈ A, wd P x p = r :=
    ⟨_, 1, ⟨0, 0, Nat.zero_le _, by simp [h0]⟩, rfl⟩
  obtain ⟨_, ⟨k, i, hi, rfl⟩, hmin⟩ := Nat.find_spec hex
  let p := w ^ k * σ i
  have hx (z : G) (hz : z ∈ A) : wd P x p ≤ wd P x z :=
    hmin.le.trans (Nat.find_min' hex ⟨z, hz, rfl⟩)
  have hw (z : G) (hz : z ∈ A) : wd P (w * x) (w * p) ≤ wd P (w * x) z := by
    rw [wd_mul_left, ← wd_mul_left P w⁻¹ (w * x), inv_mul_cancel_left]
    simpa using hx _ (hm z hz (-1))
  have eq : w * p = w ^ k * (w * σ i) := by
    dsimp [p]
    rw [← mul_assoc, (Commute.self_zpow w k).eq, mul_assoc]
  have lower : D ≤ wd P p (w * p) + B := by
    rw [eq, show p = _ from rfl, wd_mul_left]
    apply hB
    rw [hleft i hi, hright i hi, Nat.add_sub_of_le hi]
  have path (j : ℕ) (hj : j ≤ D) :
      ∃ z ∈ A, wd P p z ≤ j ∧ wd P z (w * p) ≤ D - j := by
    rw [eq]
    by_cases hij : i + j ≤ D
    · refine ⟨w ^ k * σ (i + j), ⟨k, _, hij, rfl⟩, ?_, ?_⟩
      · unfold p
        rw [wd_mul_left, hσ i (i + j) (by omega) hij]; omega
      · rw [wd_mul_left]
        have h := wd_triangle P (σ (i + j)) w (w * σ i)
        rw [hright _ hij, show wd P w (w * σ i) = i by simpa [wd] using hleft i hi] at h
        omega
    · let l := i + j - D
      have hl : l ≤ i := by unfold l; omega
      refine ⟨w ^ k * (w * σ l), ⟨k + 1, l, hl.trans hi, by rw [zpow_add, zpow_one, mul_assoc]⟩,
        ?_, ?_⟩
      · unfold p
        rw [wd_mul_left]
        have h := wd_triangle P (σ i) w (w * σ l)
        rw [hright i hi, show wd P w (w * σ l) = l by simpa [wd] using hleft l (hl.trans hi)] at h
        unfold l at *
        omega
      · rw [wd_mul_left, wd_mul_left, hσ l i hl hi]; unfold l; omega
  have proj (a b y z : G) (h : wd P y a ≤ wd P y z) (hab : D ≤ wd P a b + B)
      (ha : wd P a z ≤ B + c + 1) (hb : wd P z b ≤ D - (B + c + 1)) :
      wd P y a + D ≤ wd P y b + 2 * B + 2 * c + 1 := by
    have H := four_point P hδ hc y a z b
    omega
  obtain ⟨z, hz, ha, hb⟩ := path (B + c + 1) (by omega)
  obtain ⟨t, ht, ht₁, ht₂⟩ := path (D - (B + c + 1)) (by omega)
  have H₁ := proj p (w * p) x z (hx z hz) lower ha hb
  have H₂ := proj (w * p) p (w * x) t (hw t ht)
    (by rwa [wd_comm]) (by rw [wd_comm]; omega) (by rwa [wd_comm])
  have upper : wd P p (w * p) ≤ D := (wd_triangle P p z _).trans (by omega)
  have H := four_point P hδ hc p x (w * x) (w * p)
  rw [wd_mul_left, wd_comm P p x] at H
  rw [wd_mul_left, wd_comm P (w * x) p] at H₂
  have near : wd P x p ≤ wd P x (w * x) := by omega
  have distp : wd P (w ^ k) p = i := by simpa [p, wd] using hleft i hi
  refine ⟨k, (wd_triangle P _ p _).trans ?_⟩
  rw [distp, wd_comm P p x]
  exact Nat.add_le_add hi near

/- A subgroup of a word-hyperbolic group with only finitely many different commutators
is virtually cyclic. -/
theorem virtuallyCyclic_of_finite_commutators [Finite ι] (H : Subgroup G)
    [Finite (commutatorSet H)] : Group.IsVirtuallyCyclic H := by
  rcases finite_or_infinite H with h | h
  · infer_instance
  obtain ⟨a, ha⟩ := infinite_order_of_finite_commutators P hδ hc H
  obtain ⟨B, hB⟩ := power_segment_displacement P hδ hc (a : G)
  have hinj : Function.Injective (fun n : ℕ => (a.val ^ n)) := by
    intro n m he
    apply (injective_pow_iff_not_isOfFinOrder.mpr ha)
    exact Subtype.ext (by simpa using he)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 * B + 6 * c + 2 < P.wordLength (a.val ^ n) := by
    by_contra! h'
    exact Set.infinite_range_of_injective hinj ((ball_finite P _).subset
      (by rintro _ ⟨m, rfl⟩; exact h' m))
  let w := a ^ n
  have hw : (w : G) = a.val ^ n := by simp [w]
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun d : commutatorSet H => P.wordLength (d.val : G))).bddAbove
  have hdist (x : H) : wd P x (w.val * x.val) ≤ C + P.wordLength w.val := by
    have h₁ : P.wordLength (↑⁅x⁻¹, w⁆ : G) ≤ C :=
      hC ⟨⟨_, mem_commutatorSet_iff.mpr ⟨x⁻¹, w, rfl⟩⟩, rfl⟩
    have hx : (x : G)⁻¹ * (w.val * x.val) = (↑⁅x⁻¹, w⁆ : G) * w.val := by
      simp [commutatorElement_def, mul_assoc]
    rw [wd, hx]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right h₁ _)
  let S : Set H := {x | P.wordLength (x : G) ≤ P.wordLength w.val + (C + P.wordLength w.val)}
  have hS : S.Finite := (ball_finite P _).preimage H.subtype_injective.injOn
  let q : H → H ⧸ zpowers w := QuotientGroup.mk
  have hs : ∀ y : H ⧸ zpowers w, ∃ x : S, q x = y := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, hk⟩ := near_orbit_of_displacement P hδ hc (x := (x⁻¹ : H).val) (hB n) hn
    rw [← hw] at hk
    refine ⟨⟨x * w ^ k, ?_⟩, ?_⟩
    · change P.wordLength ↑(x * w ^ k) ≤ _
      rw [← P.wordLength_inv, ← coe_inv, mul_inv_rev, coe_mul, coe_inv, coe_zpow]
      exact hk.trans (Nat.add_le_add_left (hdist x⁻¹) _)
    · apply QuotientGroup.eq.mpr
      change (x * w ^ k)⁻¹ * x ∈ zpowers w
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem (zpow_mem (mem_zpowers w) k)
  have : Finite S := hS.to_subtype
  have : Finite (H ⧸ zpowers w) := Finite.of_surjective (fun x : S => q x) hs
  exact ⟨zpowers w, inferInstance, finiteIndex_of_finite_quotient⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
