/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Dynamics.SharkovskyOrder

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharkovsky forcing for continuous interval maps

On a finite orbit choose consecutive points `a < b` with `f b ≤ a < b ≤ f a`.
Between them lies a preimage `v` of `b`. For periods greater than two, the square sends `v`
strictly to the left. The last fixed point of the square before `v` has least period two.

For an odd orbit, two arguments use this crossing:

* To force a larger odd period `n`, consider the leftmost point in the band before `v`
  fixed by an odd iterate of order at most `n`. If its least period were `k < n`, the
  iterate of order `k + 2` would cross the diagonal farther to the left (`oddBand`).
* The even iterates of `v` reach `b`, escaping past the first fixed point of the square
  to the right of `v`. This gives two covering intervals for the square (`escapeArc`).
  An orbit visiting the left interval exactly once has the prescribed least period for
  the square; every odd iterate is on the opposite side (`towerLeast`).

Finally, halve two even periods in the Sharkovsky order and apply induction to the square.
If an odd period of the square lifts without doubling, use odd-to-even forcing for `f`
itself to obtain the required doubled period.
-/

public section

namespace WantedExt.Dynamics.SharkovskyForcingWanted

open Set Function

section Crossings

variable {α β : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α] [LinearOrder β] [TopologicalSpace β]
  [OrderClosedTopology β]

/-- At the first crossing on a compact interval the initial strict inequality still holds
at every earlier point. -/
private theorem firstCross {F G : α → β} (hF : Continuous F) (hG : Continuous G) {a b : α}
    (hab : a ≤ b) (ha : G a < F a) (hb : F b ≤ G b) :
    ∃ c ∈ Ioc a b, F c = G c ∧ ∀ x ∈ Ico a c, G x < F x := by
  have hclosed := isClosed_le hF hG
  obtain ⟨c, hc, hleast⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    ⟨b, right_mem_Icc.mpr hab, hb⟩
  obtain ⟨hca, hcb⟩ := hc.1
  obtain ⟨t, ht, heq⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.mpr hca)
    (left_mem_Icc.mpr hca) hF.continuousOn hG.continuousOn hc.2 ha.le
  have hct : c ≤ t := hleast ⟨⟨ht.1, ht.2.trans hcb⟩, heq.le⟩
  have hac : a < c := lt_of_le_of_ne hca (fun he => ha.not_ge (he ▸ hc.2))
  exact ⟨c, ⟨hac, hcb⟩, ht.2.antisymm hct ▸ heq,
    fun x hx => lt_of_not_ge fun hle => hx.2.not_ge (hleast ⟨⟨hx.1, hx.2.le.trans hcb⟩, hle⟩)⟩

/-- The corresponding last crossing, with the final strict inequality on its right. -/
private theorem lastCross {F G : α → β} (hF : Continuous F) (hG : Continuous G) {a b : α}
    (hab : a ≤ b) (ha : G a ≤ F a) (hb : F b < G b) :
    ∃ c ∈ Ico a b, F c = G c ∧ ∀ x ∈ Ioc c b, F x < G x := by
  obtain ⟨c, hc, he, hright⟩ := firstCross (α := αᵒᵈ) (β := βᵒᵈ) (F := F) (G := G)
    (a := b) (b := a) hF hG hab hb ha
  exact ⟨c, ⟨hc.2, hc.1⟩, he, fun x hx => hright x ⟨hx.2, hx.1⟩⟩

end Crossings

/-- The finite orbit, with its least-period and invariance properties. -/
private theorem orbitFinset {α : Type*} {f : α → α} {x : α} {m : ℕ}
    (hm : 0 < m) (hx : minimalPeriod f x = m) : ∃ P : Finset α, P.Nonempty ∧
    (∀ p ∈ P, minimalPeriod f p = m) ∧ ∀ p ∈ P, ∀ k, f^[k] p ∈ P := by
  classical
  set P := (Finset.range m).image (fun k => f^[k] x)
  have horbit : ∀ i, f^[i] x ∈ P := by
    intro i
    apply Finset.mem_image.mpr
    refine ⟨i % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    rw [← hx, iterate_mod_minimalPeriod_eq]
  refine ⟨P, ⟨_, horbit 0⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hperiodic := minimalPeriod_pos_iff_mem_periodicPts.mp (hx ▸ hm)
    exact (minimalPeriod_apply_iterate hperiodic i).trans hx
  · intro p hp k
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [← iterate_add_apply]
    exact horbit _

/-- Consecutive orbit points which cross in opposite directions, and a lower orbit bound. -/
private theorem crossingPair {α : Type*} [LinearOrder α] {f : α → α} {x : α} {m : ℕ}
    (hm : 1 < m) (hx : minimalPeriod f x = m) :
    ∃ l a b, a < b ∧ b ≤ f a ∧ f b ≤ a ∧ l ≤ a ∧ l ≤ f^[2] l ∧
      (∀ k, l ≤ f^[k] b) ∧ minimalPeriod f b = m := by
  classical
  obtain ⟨P, hP, hper, hmap⟩ := orbitFinset (by omega : 0 < m) hx
  have hmove (p) (hp : p ∈ P) : f p ≠ p := by
    intro he
    have h1 : minimalPeriod f p = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr he
    rw [hper p hp] at h1
    omega
  set l := P.min' hP
  have hl : l ∈ P := P.min'_mem hP
  have hleast (p) (hp : p ∈ P) : l ≤ p := P.min'_le p hp
  have hstep (p) (hp : p ∈ P) : f p ∈ P := hmap p hp 1
  set U := P.filter (fun p => p < f p)
  have hlu : l ∈ U := Finset.mem_filter.mpr
    ⟨hl, (hleast _ (hstep l hl)).lt_of_ne (hmove l hl).symm⟩
  set a := U.max' ⟨l, hlu⟩
  obtain ⟨ha, har⟩ := Finset.mem_filter.mp (U.max'_mem ⟨l, hlu⟩)
  set V := P.filter (fun p => a < p)
  have hav : f a ∈ V := Finset.mem_filter.mpr ⟨hstep a ha, har⟩
  set b := V.min' ⟨f a, hav⟩
  obtain ⟨hb, hab⟩ := Finset.mem_filter.mp (V.min'_mem ⟨f a, hav⟩)
  refine ⟨l, a, b, hab, V.min'_le _ hav, ?_, hleast _ ha, hleast _ (hmap l hl 2),
    fun k => hleast _ (hmap b hb k), hper b hb⟩
  by_contra! hgt
  have hbf : b ≤ f b := V.min'_le _ (Finset.mem_filter.mpr ⟨hstep _ hb, hgt⟩)
  exact hab.not_ge (U.le_max' _ (Finset.mem_filter.mpr ⟨hb, hbf.lt_of_ne (hmove b hb).symm⟩))

section Interval

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α] {f : α → α}

private theorem periodOne (hf : Continuous f) {m : ℕ} (hm : 1 < m)
    {x : α} (hx : minimalPeriod f x = m) : ∃ p, minimalPeriod f p = 1 := by
  obtain ⟨_, a, b, hab, hfa, hfb, _⟩ := crossingPair hm hx
  obtain ⟨p, _, hp⟩ := exists_mem_Icc_isFixedPt hf.continuousOn hab.le
    (hab.le.trans hfa) (hfb.trans hab.le)
  exact ⟨p, minimalPeriod_eq_one_iff_isFixedPt.mpr hp⟩

/-- A crossing point `v` with `f² v < v`, and the first fixed point `z` of the square
on its right. The point `f v` lies on the original orbit, beyond `z`. -/
private theorem crossingSquare (hf : Continuous f) {m : ℕ} (hm : 2 < m)
    {x : α} (hx : minimalPeriod f x = m) :
    ∃ l v z b, l ≤ v ∧ v < z ∧ z < b ∧ f v = b ∧ f^[2] v < v ∧ f^[2] z = z ∧
      z ≤ f z ∧ (∀ t ∈ Ico v z, f^[2] t < t) ∧ l ≤ f^[2] l ∧
      (∀ k, l ≤ f^[k] b) ∧ minimalPeriod f b = m := by
  obtain ⟨l, a, b, hab, hfa, hfb, hla, hll, hlb, hmb⟩ := crossingPair (by omega) hx
  obtain ⟨v, hv, hvb⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show b ∈ Icc (f b) (f a) from ⟨hfb.trans hab.le, hfa⟩)
  have hvlt : v < b := hv.2.lt_of_ne (fun he => hab.not_ge ((he ▸ hvb) ▸ hfb))
  have hgv : f^[2] v < v := by
    change f (f v) < v
    rw [hvb]
    refine (hfb.trans hv.1).lt_of_ne ?_
    intro he
    have hpb : IsPeriodicPt f 2 b := by change f (f b) = b; rw [he, hvb]
    have hd := hpb.minimalPeriod_dvd
    rw [hmb] at hd
    exact hm.not_ge (Nat.le_of_dvd (by decide) hd)
  obtain ⟨c, hc, hfc, hleft⟩ := firstCross hf continuous_id hvlt.le (hvb ▸ hvlt) (hfb.trans hab.le)
  change f c = c at hfc
  have hcb : c < b := hc.2.lt_of_ne (fun he => hab.not_ge ((he ▸ hfc) ▸ hfb))
  have hgc : f^[2] c = c := (show IsFixedPt f c from hfc).iterate 2
  obtain ⟨z, hz, hez, hbefore⟩ := firstCross continuous_id (hf.iterate 2) hc.1.le hgv hgc.ge
  refine ⟨l, v, z, b, hla.trans hv.1, hz.1, hz.2.trans_lt hcb, hvb, hgv, hez.symm,
    ?_, hbefore, hll, hlb, hmb⟩
  rcases hz.2.lt_or_eq with hlt | rfl
  · exact (hleft z ⟨hz.1.le, hlt⟩).le
  · exact hfc.ge

omit [DenselyOrdered α] in
/-- A connected set mapped by the square strictly below `z` cannot contain a preimage of
`z` if `f z ≥ z`. Thus all its first images stay on the same side. -/
private theorem mapAbove (hf : Continuous f) {J : Set α} (hJ : IsPreconnected J)
    {v z : α} (hv : v ∈ J) (hfv : z < f v) (hz : z ≤ f z) (hg : ∀ t ∈ J, f^[2] t < z)
    {t : α} (ht : t ∈ J) : z < f t := by
  by_contra! hle
  obtain ⟨s, hs, he⟩ := hJ.intermediate_value ht hv hf.continuousOn ⟨hle, hfv.le⟩
  have hbad : f (f s) < z := hg s hs
  rw [he] at hbad
  exact hz.not_gt hbad

/-- The last fixed point of the square before `v` is not fixed by `f`: the whole band
maps to the other side of `z`. -/
private theorem lastTwo (hf : Continuous f) {l v z : α} (hlv : l ≤ v) (hvz : v < z)
    (hfv : z < f v) (hfz : z ≤ f z) (hl : l ≤ f^[2] l) (hv : f^[2] v < v) :
    ∃ y ∈ Ico l v, f^[2] y = y ∧ (∀ t ∈ Icc y v, z < f t) ∧
      ∀ t ∈ Ioc y v, f^[2] t < t := by
  obtain ⟨y, hy, hey, hfall⟩ := lastCross (hf.iterate 2) continuous_id hlv hl hv
  refine ⟨y, hy, hey, ?_, hfall⟩
  intro t ht
  apply mapAbove hf isPreconnected_Icc (right_mem_Icc.mpr hy.2.le) hfv hfz _ ht
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hlt
  · exact hey.trans_lt (hs.2.trans_lt hvz)
  · exact (hfall s ⟨hlt, hs.2⟩).trans_le (hs.2.trans hvz.le)

private theorem periodTwo (hf : Continuous f) {m : ℕ} (hm : 1 < m)
    {x : α} (hx : minimalPeriod f x = m) : ∃ p, minimalPeriod f p = 2 := by
  rcases (show 2 ≤ m by omega).eq_or_lt with he | hgt
  · exact ⟨x, hx.trans he.symm⟩
  obtain ⟨l, v, z, b, hlv, hvz, hzb, hvb, hgv, _, hfz, _, hll, _⟩ := crossingSquare hf hgt hx
  obtain ⟨y, hy, he, hfy, _⟩ := lastTwo hf hlv hvz (hvb ▸ hzb) hfz hll hgv
  have hd := (show IsPeriodicPt f 2 y from he).minimalPeriod_dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · have hlt := hy.2.trans (hvz.trans (hfy y (left_mem_Icc.mpr hy.2.le)))
    exact (hlt.ne' (minimalPeriod_eq_one_iff_isFixedPt.mp h)).elim
  · exact ⟨y, h⟩

private theorem oddAtTwo {X : Type*} {F : X → X} {y : X} (hy : F^[2] y = y)
    {k : ℕ} (hk : Odd k) : F^[k] y = F y := by
  obtain ⟨r, rfl⟩ := hk
  change F^[(2 * r).succ] y = F y
  rw [iterate_succ_apply', iterate_mul]
  exact congrArg F ((show IsFixedPt (F^[2]) y from hy).iterate r)

/-- In the band `(y,v]` the square moves every point to the left. Choose the leftmost
point fixed by any odd iterate up to `n`. If its least period were smaller, the iterate
two steps later would cross the diagonal still farther to the left. -/
private theorem oddBand (hf : Continuous f) {y v : α} (hyv : y < v) (hfy : y < f y)
    (hgy : f^[2] y = y) (hfall : ∀ t ∈ Ioc y v, f^[2] t < t) {n k : ℕ}
    (hn : Odd n) (hk : Odd k) (hkn : k ≤ n) (hv : f^[k] v ≤ v) :
    ∃ p, minimalPeriod f p = n := by
  classical
  set K := (Finset.range (n + 1)).filter (fun i => Odd i)
  have hmem (i : ℕ) : i ∈ K ↔ i ≤ n ∧ Odd i := by simp [K]
  set S := ⋃ i ∈ K, {t : α | f^[i] t = t}
  have hS : IsClosed S :=
    isClosed_biUnion_finset fun i _ => isClosed_eq (hf.iterate i) continuous_id
  have hstart : y < f^[k] y := (oddAtTwo hgy hk).symm ▸ hfy
  obtain ⟨s, hs, hes, _⟩ := firstCross (hf.iterate k) continuous_id hyv.le hstart hv
  obtain ⟨p, hp, hleast⟩ := (isCompact_Icc.inter_right hS).exists_isLeast
    ⟨s, ⟨hs.1.le, hs.2⟩, mem_iUnion₂.mpr ⟨k, (hmem k).mpr ⟨hkn, hk⟩, hes⟩⟩
  obtain ⟨i, hi, hip⟩ := mem_iUnion₂.mp hp.2
  obtain ⟨hin, hoi⟩ := (hmem i).mp hi
  have hper : IsPeriodicPt f i p := hip
  have hd := hoi.of_dvd_nat hper.minimalPeriod_dvd
  have himod := Nat.odd_iff.mp hoi
  have hdn := (hper.minimalPeriod_le (by omega)).trans hin
  refine ⟨p, hdn.eq_of_not_lt fun hlt => ?_⟩
  have hyp : y < p := hp.1.1.lt_of_ne fun he => hfy.ne' ((oddAtTwo hgy hoi).symm.trans (he ▸ hper))
  set j := minimalPeriod f p + 2
  have hdmod := Nat.odd_iff.mp hd
  have hnmod := Nat.odd_iff.mp hn
  have hoj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjn : j ≤ n := by dsimp [j]; omega
  have hjp : f^[j] p < p := by
    rw [show j = 2 + minimalPeriod f p by dsimp [j]; omega, iterate_add_apply,
      iterate_minimalPeriod]
    exact hfall p ⟨hyp, hp.1.2⟩
  obtain ⟨t, ht, het, _⟩ := firstCross (hf.iterate j) continuous_id hyp.le
    (show y < f^[j] y by rw [oddAtTwo hgy hoj]; exact hfy) hjp.le
  have hpt := hleast (show t ∈ Icc y v ∩ S from
    ⟨⟨ht.1.le, ht.2.trans hp.1.2⟩, mem_iUnion₂.mpr ⟨j, (hmem j).mpr ⟨hjn, hoj⟩, het⟩⟩)
  exact hjp.ne ((ht.2.antisymm hpt) ▸ het)

private theorem oddForcesOdd (hf : Continuous f) {m n : ℕ} (hm : 1 < m)
    (hom : Odd m) (hon : Odd n) (hmn : m < n) {x : α} (hx : minimalPeriod f x = m) :
    ∃ p, minimalPeriod f p = n := by
  have hmod := Nat.odd_iff.mp hom
  have hnmod := Nat.odd_iff.mp hon
  obtain ⟨l, v, z, b, hlv, hvz, hzb, hvb, hgv, _, hfz, _, hll, _, hmb⟩ :=
    crossingSquare hf (by omega) hx
  obtain ⟨y, hy, he, hfy, hfall⟩ := lastTwo hf hlv hvz (hvb ▸ hzb) hfz hll hgv
  apply oddBand hf hy.2 (hy.2.trans (hvz.trans (hfy y (left_mem_Icc.mpr hy.2.le)))) he hfall hon
    (k := m + 2) (Nat.odd_iff.mpr (by omega)) (by omega)
  have hpb : f^[m] b = b := hmb ▸ iterate_minimalPeriod (f := f) (x := b)
  rw [iterate_succ_apply, hvb, iterate_succ_apply', hpb]
  exact hvb ▸ hgv.le

/-- An orbit of `g` escapes from below the fixed level `z`. Its last preimage of `z`
before `v` and the subsequent return below this preimage give two covering intervals. -/
private theorem escapeArc {g : α → α} (hg : Continuous g) {l v z : α} (hvz : v < z)
    (hfall : ∀ x ∈ Ico v z, g x < x) (hfloor : ∀ k, l ≤ g^[k] v)
    (hesc : ∃ k, z ≤ g^[k] v) :
    ∃ d u, d < v ∧ u ∈ Ioo d z ∧ g d = z ∧ g u ≤ d ∧ ∀ x ∈ Ioo d z, g x < z := by
  obtain ⟨k, hk⟩ := hesc
  have hhit : ∃ t ∈ Icc l v, z ≤ g t := by
    by_contra! hmiss
    have hstay (i : ℕ) : g^[i] v < z := by
      induction i with
      | zero => exact hvz
      | succ i ih =>
        rw [iterate_succ_apply']
        rcases le_total (g^[i] v) v with hle | hle
        · exact hmiss _ ⟨hfloor i, hle⟩
        · exact (hfall _ ⟨hle, ih⟩).trans ih
    exact hk.not_gt (hstay k)
  obtain ⟨t, ht, hgt⟩ := hhit
  obtain ⟨d, hd, hed, hright⟩ := lastCross hg (continuous_const (y := z)) ht.2 hgt
    ((hfall v ⟨le_rfl, hvz⟩).trans hvz)
  have hbelow (s) (hs : s ∈ Ioo d z) : g s < z := by
    rcases le_total s v with hle | hle
    · exact hright s ⟨hs.1, hle⟩
    · exact (hfall s ⟨hle, hs.2⟩).trans hs.2
  have hex : ∃ u ∈ Ioo d z, g u ≤ d := by
    by_contra! hstay
    have hmap : MapsTo g (Ioo d z) (Ioo d z) := fun s hs => ⟨hstay s hs, hbelow s hs⟩
    exact hk.not_gt ((hmap.iterate k) ⟨hd.2, hvz⟩).2
  obtain ⟨u, hu, hgu⟩ := hex
  exact ⟨d, u, hd.2, hu, hed, hgu, hbelow⟩

private theorem squareEscape {X : Type*} {F : X → X} {v b : X} (hvb : F v = b)
    {m : ℕ} (hom : Odd m) (hmb : minimalPeriod F b = m) : ∃ k, (F^[2])^[k] v = b := by
  obtain ⟨r, hr⟩ := hom
  refine ⟨r + 1, ?_⟩
  rw [← iterate_mul, show 2 * (r + 1) = m.succ by omega, iterate_succ_apply, hvb, ← hmb,
    iterate_minimalPeriod]

/-- Pull back the right covering branch `j` times. Intermediate images stay on the
right of the turning point `u`, while the left endpoint finally maps to `d`. -/
private theorem rightTower {g : α → α} (hg : Continuous g) {d u z : α}
    (hdu : d < u) (huz : u < z) (hgu : g u ≤ d) (hgz : g z = z)
    (hsub : ∀ x ∈ Ioo d z, g x < z) (j : ℕ) :
    ∃ t ∈ Ico d z, g^[j] t = d ∧ ∀ s ∈ Ico t z, ∀ i < j, g^[i] s ∈ Ico u z := by
  induction j with
  | zero => exact ⟨d, ⟨le_rfl, hdu.trans huz⟩, rfl, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ j ih =>
    obtain ⟨t, ht, het, hstay⟩ := ih
    obtain ⟨w, hw, hew, hgt⟩ := lastCross (continuous_const (y := t)) hg huz.le
      (hgu.trans ht.1) (show t < g z by rw [hgz]; exact ht.2)
    refine ⟨w, ⟨hdu.le.trans hw.1, hw.2⟩, ?_, ?_⟩
    · rw [iterate_succ_apply, ← hew, het]
    · intro s hs i hi
      cases i with
      | zero => exact ⟨hw.1.trans hs.1, hs.2⟩
      | succ i =>
        rw [iterate_succ_apply]
        apply hstay _ ⟨?_, hsub s ⟨hdu.trans_le (hw.1.trans hs.1), hs.2⟩⟩ i (by omega)
        rcases hs.1.eq_or_lt with rfl | hws
        · exact hew.le
        · exact (hgt s ⟨hws, hs.2.le⟩).le

/-- Close the tower with a single visit strictly to the left of `u`. -/
private theorem towerOrbit {g : α → α} (hg : Continuous g) {d u z : α}
    (hdu : d < u) (huz : u < z) (hgd : g d = z) (hgu : g u ≤ d) (hgz : g z = z)
    (hsub : ∀ x ∈ Ioo d z, g x < z) (j : ℕ) :
    ∃ p ∈ Ioo d u, g^[j + 1] p = p ∧ ∀ i, 0 < i → i < j + 1 → g^[i] p ∈ Ico u z := by
  obtain ⟨t, ht, hend, hstay⟩ := rightTower hg hdu huz hgu hgz hsub j
  obtain ⟨w, hw, hew, hleft⟩ := firstCross hg (continuous_const (y := t)) hdu.le
    (show t < g d by rw [hgd]; exact ht.2) (hgu.trans ht.1)
  have hwd : g^[j + 1] w = d := by rw [iterate_succ_apply, hew, hend]
  have hdz : g^[j + 1] d = z := by
    rw [iterate_succ_apply, hgd]
    exact (show IsFixedPt g z from hgz).iterate j
  obtain ⟨p, hp, hep, _⟩ := firstCross (hg.iterate (j + 1)) continuous_id hw.1.le
    (hdz.symm ▸ hdu.trans huz) (hwd.symm ▸ hw.1.le)
  have hpw : p < w := hp.2.lt_of_ne fun he => hw.1.ne (hwd.symm.trans (he ▸ hep))
  refine ⟨p, ⟨hp.1, hpw.trans_le hw.2⟩, hep, ?_⟩
  intro i hi hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [iterate_succ_apply]
  exact hstay _ ⟨(hleft p ⟨hp.1.le, hpw⟩).le, hsub p ⟨hp.1, hpw.trans (hw.2.trans_lt huz)⟩⟩
    k (by omega)

omit [DenselyOrdered α] [OrderTopology α] [TopologicalSpace α] in
private theorem towerLeast {d u z p : α} {j : ℕ} (hdu : d < u) (huz : u < z) (hp : p ∈ Ioo d u)
    (hper : (f^[2])^[j + 1] p = p)
    (hstay : ∀ i, 0 < i → i < j + 1 → (f^[2])^[i] p ∈ Ico u z)
    (habove : ∀ t ∈ Ioo d z, z < f t) : minimalPeriod f p = 2 * (j + 1) := by
  have hclose : IsPeriodicPt f (2 * (j + 1)) p := by
    change f^[2 * (j + 1)] p = p
    rwa [iterate_mul]
  have hpos := hclose.minimalPeriod_pos (by omega)
  refine (hclose.minimalPeriod_le (by omega)).eq_of_not_lt fun hlt => ?_
  set k := minimalPeriod f p
  have hk : f^[k] p = p := iterate_minimalPeriod
  change 0 < k at hpos
  change k < 2 * (j + 1) at hlt
  by_cases heven : k % 2 = 0
  · rw [show k = 2 * (k / 2) by omega, iterate_mul] at hk
    exact hp.2.not_ge (hk ▸ (hstay (k / 2) (by omega) (by omega)).1)
  · have hmid : (f^[2])^[k / 2] p ∈ Ioo d z := by
      by_cases hz : k / 2 = 0
      · rw [hz, iterate_zero_apply]
        exact ⟨hp.1, hp.2.trans huz⟩
      · obtain ⟨hlo, hhi⟩ := hstay (k / 2) (by omega) (by omega)
        exact ⟨hdu.trans_le hlo, hhi⟩
    have hgt := habove _ hmid
    rw [show k = (2 * (k / 2)).succ by omega, iterate_succ_apply', iterate_mul] at hk
    exact (hp.2.trans huz).asymm (hk ▸ hgt)

private theorem oddForcesEven (hf : Continuous f) {m : ℕ} (hm : 1 < m) (hom : Odd m)
    {x : α} (hx : minimalPeriod f x = m) (j : ℕ) : ∃ p, minimalPeriod f p = 2 * (j + 1) := by
  have hmod := Nat.odd_iff.mp hom
  obtain ⟨l, v, z, b, hlv, hvz, hzb, hvb, _, hgz, hfz, hfall, _, hlb, hmb⟩ :=
    crossingSquare hf (by omega) hx
  obtain ⟨k, hk⟩ := squareEscape hvb hom hmb
  have hfloor (i : ℕ) : l ≤ (f^[2])^[i] v := by
    cases i with
    | zero => exact hlv
    | succ i =>
      rw [← iterate_mul, show 2 * i.succ = (2 * i + 1).succ by omega, iterate_succ_apply, hvb]
      exact hlb _
  obtain ⟨d, u, hdv, hu, hed, hgu, hsub⟩ := escapeArc (hf.iterate 2) hvz hfall hfloor
    ⟨k, hk.symm ▸ hzb.le⟩
  obtain ⟨p, hp, hper, hstay⟩ := towerOrbit (hf.iterate 2) hu.1 hu.2 hed hgu hgz hsub j
  exact ⟨p, towerLeast hu.1 hu.2 hp hper hstay (fun _ ht => mapAbove hf isPreconnected_Ioo
    ⟨hdv, hvz⟩ (hvb ▸ hzb) hfz hsub ht)⟩

end Interval

open WantedExt.Dynamics.SharkovskyOrder

private theorem oddCoordinates (m : ℕ+) (hm : Odd (m : ℕ)) :
    twoExp m = 0 ∧ ordCompl[2] (m : ℕ) = (m : ℕ) := by
  have hrem := Nat.odd_iff.mp hm
  have hnd : ¬2 ∣ (m : ℕ) := by omega
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hnd,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hnd)⟩

private theorem doubleCoordinates {m s : ℕ+} (hs : (m : ℕ) = 2 * (s : ℕ)) :
    twoExp m = twoExp s + 1 ∧ ordCompl[2] (m : ℕ) = ordCompl[2] (s : ℕ) := by
  obtain ⟨k, hk⟩ := s
  dsimp [twoExp] at hs ⊢
  rw [hs, Nat.ordCompl_mul, Nat.factorization_mul (by decide) hk.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  simp [Nat.add_comm]

private theorem halveOrder {m n s t : ℕ+} (hs : (m : ℕ) = 2 * (s : ℕ))
    (ht : (n : ℕ) = 2 * (t : ℕ)) (h : sharkovskyGT m n) : sharkovskyGT s t := by
  obtain ⟨he, ho⟩ := doubleCoordinates hs
  obtain ⟨he', ho'⟩ := doubleCoordinates ht
  dsimp only [sharkovskyGT] at h ⊢
  simpa only [he, he', ho, ho', Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] using h

private theorem precedesNontrivial {m n : ℕ+} (h : sharkovskyGT m n) : 1 < (m : ℕ) := by
  by_contra hbad
  have hle : (m : ℕ) ≤ 1 := le_of_not_gt hbad
  have hpos : 0 < (m : ℕ) := m.2
  have he : (m : ℕ) = 1 := by omega
  obtain ⟨ha, hu⟩ := oddCoordinates m (he ▸ odd_one)
  dsimp only [sharkovskyGT] at h
  rw [ha, hu, he] at h
  omega

private theorem oddTarget {m n : ℕ+} (h : sharkovskyGT m n) (hn : Odd (n : ℕ))
    (hnt : 1 < (n : ℕ)) : Odd (m : ℕ) ∧ (m : ℕ) < n := by
  obtain ⟨hb, hv⟩ := oddCoordinates n hn
  dsimp only [sharkovskyGT] at h
  rw [hb, hv] at h
  have ha : twoExp m = 0 := by omega
  have he := (Nat.factorization_eq_zero_iff (m : ℕ) 2).mp ha
  have hnd := (he.resolve_left (not_not_intro Nat.prime_two)).resolve_right m.2.ne'
  have hom : Odd (m : ℕ) := Nat.odd_iff.mpr (by omega)
  obtain ⟨_, hu⟩ := oddCoordinates m hom
  exact ⟨hom, by omega⟩

private theorem squarePeriod {X : Type*} (F : X → X) (x : X) :
    minimalPeriod (F^[2]) x = if minimalPeriod F x % 2 = 0 then minimalPeriod F x / 2
      else minimalPeriod F x := by
  rw [minimalPeriod_iterate_eq_div_gcd (by decide), Nat.gcd_comm, Nat.gcd_rec 2]
  split_ifs with h
  · simp [h]
  · have hr : minimalPeriod F x % 2 = 1 := by omega
    simp [hr]

private theorem forceAt {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] (m : ℕ+) (f : α → α) (hf : Continuous f)
    {x : α} (hx : minimalPeriod f x = (m : ℕ)) (n : ℕ+) (h : sharkovskyGT m n) :
    ∃ p, minimalPeriod f p = (n : ℕ) := by
  have hm := precedesNontrivial h
  have hn : 0 < (n : ℕ) := n.2
  by_cases hn1 : (n : ℕ) = 1
  · rw [hn1]
    exact periodOne hf hm hx
  by_cases hn2 : (n : ℕ) = 2
  · rw [hn2]
    exact periodTwo hf hm hx
  by_cases hon : Odd (n : ℕ)
  · obtain ⟨hom, hmn⟩ := oddTarget h hon (by omega)
    exact oddForcesOdd hf hm hom hon hmn hx
  have hen : (n : ℕ) % 2 = 0 := by rw [Nat.odd_iff] at hon; omega
  set t : ℕ+ := ⟨(n : ℕ) / 2, by omega⟩
  have ht : (n : ℕ) = 2 * (t : ℕ) := by change _ = 2 * ((n : ℕ) / 2); omega
  have htp : 1 < (t : ℕ) := by omega
  have hrepr : (n : ℕ) = 2 * ((t : ℕ) - 1 + 1) := by omega
  by_cases hom : Odd (m : ℕ)
  · rw [hrepr]
    exact oddForcesEven hf hm hom hx _
  have hem : (m : ℕ) % 2 = 0 := by rw [Nat.odd_iff] at hom; omega
  set s : ℕ+ := ⟨(m : ℕ) / 2, by omega⟩
  have hs : (m : ℕ) = 2 * (s : ℕ) := by change _ = 2 * ((m : ℕ) / 2); omega
  have hxs : minimalPeriod (f^[2]) x = (s : ℕ) := by rw [squarePeriod, hx, ite_eq_left hem]; rfl
  obtain ⟨p, hp⟩ := forceAt s (f^[2]) (hf.iterate 2) hxs t (halveOrder hs ht h)
  rw [squarePeriod] at hp
  split_ifs at hp with hpar
  · exact ⟨p, by omega⟩
  · have hop : Odd (t : ℕ) := Nat.odd_iff.mpr (by omega)
    rw [hrepr]
    exact oddForcesEven hf htp hop hp _
termination_by (m : ℕ)
decreasing_by change (m : ℕ) / 2 < (m : ℕ); omega

/-- **Sharkovsky forcing theorem.** Let `I ⊆ ℝ` be a nondegenerate interval and let
`f : I → I` be continuous. If `f` has a point of minimal positive period `m`, then for every
positive integer `n` with `m ≻_S n`, `f` has a point of minimal period `n`.
Here `I.OrdConnected` expresses the interval condition, `I.Nontrivial` means that `I` contains
two distinct points, and `sharkovskyGT m n` means that `m` precedes `n` in the Sharkovsky order.

Sources: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself",
Ukrainskiĭ Mat. Zh. 16 (1964), no. 1, 61–71; English translation in International Journal of
Bifurcation and Chaos 5 (1995), 1263–1273, https://doi.org/10.1142/S0218127495000934;
K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", American
Mathematical Monthly 118 (2011), no. 3, 229–244, Theorem 1.1,
https://doi.org/10.4169/amer.math.monthly.118.03.229;
L. Alsedà, J. Llibre, and M. Misiurewicz, Combinatorial Dynamics and Entropy in Dimension One,
2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.1, https://doi.org/10.1142/4205. -/
theorem sharkovsky_forcing
    (I : Set ℝ) (hI : I.OrdConnected) (hI_nontrivial : I.Nontrivial)
    (f : I → I) (hf : Continuous f)
    (m : ℕ+) (hm : ∃ x : I, Function.minimalPeriod f x = (m : ℕ)) :
    ∀ (n : ℕ+), WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT m n →
      ∃ y : I, Function.minimalPeriod f y = (n : ℕ) := by
  classical
  let instInhabited : Inhabited I := ⟨hI_nontrivial.nonempty.to_subtype.some⟩
  obtain ⟨x, hx⟩ := hm
  exact fun n h => forceAt m f hf hx n h

end WantedExt.Dynamics.SharkovskyForcingWanted
