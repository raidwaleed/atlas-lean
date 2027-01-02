/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import MathlibExt.GroupTheory.TwoAutomorphismSquare.SylowTwo

/-!
# Central elementary abelian `2`-subgroups and rotations

For a Sylow `2`-subgroup `S` of a finite group, this file considers subgroups `E` of the centre of
`S` whose elements have order dividing `2`, and their subgroups of index `2`. An element rotates `E`
modulo a subgroup `Y` when conjugation by it sends `E` into itself, it centralizes `Y`, and it moves
every element of `E` outside `Y` modulo `Y`.

It shows: if `E` contains every involution of `S` and the normalizer of `S` acts trivially on `E`,
no element of `E` commutes with another conjugate of itself; if conjugation by an element of the
normalizer of `S` sends a subgroup of order `4` and exponent `2` of the centre of `S` into itself
and moves one of its elements, this element of the normalizer rotates the subgroup modulo the
trivial subgroup; and the return argument: let an elementary abelian `2`-subgroup `R` be the product
of a subgroup `E` of order `4` and a subgroup `K` meeting it trivially, with `g` centralizing `K`
and rotating `R` modulo `K`, and `n` centralizing in `R` exactly `E` with commutators in `E`; if no
nonidentity element of `E` is conjugate into `K`, some element conjugates an element of `E` to a
different one.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

open Subgroup

variable {L : Type} [Group L]

/-- `E` lies in the centre of `S`, and its elements have order dividing `2`. -/
structure CentralElementary (S E : Subgroup L) : Prop where
  le : E ≤ S
  comm : ∀ e ∈ E, ∀ s ∈ S, e * s = s * e
  sq : ∀ e ∈ E, e * e = 1

/-- Conjugation by `g` sends `E` into itself, `g` centralizes `Y`, and `g` moves every element of
`E` outside `Y` modulo `Y`. -/
def RotatesModulo (g : L) (E Y : Subgroup L) : Prop :=
  (∀ e ∈ E, g * e * g⁻¹ ∈ E) ∧ (∀ y ∈ Y, g * y = y * g) ∧
    ∀ e ∈ E, e ∉ Y → e⁻¹ * (g * e * g⁻¹) ∉ Y

/-- A subgroup of exponent `2` is commutative. -/
theorem comm_of_sq {R : Subgroup L} (hR : ∀ r ∈ R, r * r = 1) :
    ∀ r ∈ R, ∀ s ∈ R, r * s = s * r := fun r hr s hs =>
  congrArg Subtype.val (Commute.of_orderOf_dvd_two (G := R)
    (fun x => orderOf_dvd_of_pow_eq_one (Subtype.ext ((sq (x : L)).trans (hR x x.2))))
    ⟨r, hr⟩ ⟨s, hs⟩).eq

/-- A subgroup of index `2` of `E` contained in a subgroup not containing `E` is its intersection
with `E`. -/
theorem inf_eq_of_relIndex_two {E H H' : Subgroup L} (hHE : H ≤ E) (hH : H.relIndex E = 2)
    (hHH' : H ≤ H') (hE : ¬ E ≤ H') : E ⊓ H' = H := by
  have hle : H ≤ E ⊓ H' := le_inf hHE hHH'
  have h1 := relIndex_mul_relIndex H (E ⊓ H') E hle inf_le_left
  rw [hH] at h1
  have h2 : (E ⊓ H').relIndex E ≠ 1 := fun h =>
    hE ((relIndex_eq_one.mp h).trans inf_le_right)
  have h3 : (E ⊓ H').relIndex E ∣ 2 := Dvd.intro_left _ h1
  rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h4 | h4
  · exact absurd h4 h2
  · rw [h4] at h1
    have h5 : H.relIndex (E ⊓ H') = 1 := by omega
    exact le_antisymm (relIndex_eq_one.mp h5) hle

/-- A product of two elements of `R` lies in a subgroup of index `2` exactly when both or none of
them do. -/
theorem mul_mem_iff_of_relIndex_two {H R : Subgroup L} (h : H.relIndex R = 2) {a b : L}
    (ha : a ∈ R) (hb : b ∈ R) : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
  mul_mem_iff_of_index_two (H := H.subgroupOf R) h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

/-- If `g` rotates `R` modulo `H' ⊓ J'` and conjugation by `g` sends `E ≤ R` into itself, then `g`
rotates `E` modulo `H ⊓ J`, where `E ⊓ H' = H` and `E ⊓ J' = J`. -/
theorem RotatesModulo.restrict {g : L} {E R H J H' J' : Subgroup L}
    (hg : RotatesModulo g R (H' ⊓ J')) (hER : E ≤ R) (hgE : ∀ e ∈ E, g * e * g⁻¹ ∈ E)
    (hH : E ⊓ H' = H) (hJ : E ⊓ J' = J) : RotatesModulo g E (H ⊓ J) := by
  have hle : H ⊓ J ≤ H' ⊓ J' := by
    rw [← hH, ← hJ]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  refine ⟨hgE, fun y hy => hg.2.1 y (hle hy), fun e he heY h => ?_⟩
  have he' : e ∉ H' ⊓ J' := by
    intro h'
    apply heY
    rw [← hH, ← hJ]
    exact ⟨⟨he, h'.1⟩, ⟨he, h'.2⟩⟩
  exact hg.2.2 e (hER he) he' (hle h)

/-- The elements of order dividing `2` in the centre of a subgroup `S`. -/
def omegaCenter (S : Subgroup L) : Subgroup L where
  carrier := {x | x ∈ S ∧ (∀ s ∈ S, x * s = s * x) ∧ x * x = 1}
  one_mem' := ⟨S.one_mem, fun s _ => by rw [one_mul, mul_one], one_mul 1⟩
  mul_mem' := fun {x y} ⟨hx, hxc, hx2⟩ ⟨hy, hyc, hy2⟩ => ⟨S.mul_mem hx hy, fun s hs => by
      rw [mul_assoc, hyc s hs, ← mul_assoc, hxc s hs, mul_assoc], by
      rw [mul_assoc, ← mul_assoc y x y, hyc x hx, mul_assoc x y y, hy2, mul_one, hx2]⟩
  inv_mem' := fun {x} ⟨hx, hxc, hx2⟩ => by
    have h : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
    rw [h]
    exact ⟨hx, hxc, hx2⟩

/-- Membership in `omegaCenter S`. -/
theorem mem_omegaCenter {S : Subgroup L} {x : L} :
    x ∈ omegaCenter S ↔ x ∈ S ∧ (∀ s ∈ S, x * s = s * x) ∧ x * x = 1 := Iff.rfl

/-- `omegaCenter S` lies in the centre of `S`, and its elements have order dividing `2`. -/
theorem centralElementary_omegaCenter (S : Subgroup L) : CentralElementary S (omegaCenter S) :=
  ⟨fun _ hx => hx.1, fun _ hx => hx.2.1, fun _ hx => hx.2.2⟩

/-- Conjugation by an element of the normalizer of `S` preserves `omegaCenter S`. -/
theorem conj_mem_omegaCenter {S : Subgroup L} {g : L} (hg : g ∈ normalizer (S : Set L)) {x : L}
    (hx : x ∈ omegaCenter S) : g * x * g⁻¹ ∈ omegaCenter S := by
  rw [mem_normalizer_iff] at hg
  refine ⟨(hg x).mp hx.1, fun s hs => ?_, ?_⟩
  · have h1 : g⁻¹ * s * g ∈ S := by
      rw [hg]
      rwa [show g * (g⁻¹ * s * g) * g⁻¹ = s by group]
    calc g * x * g⁻¹ * s = g * (x * (g⁻¹ * s * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * s * g) * x) * g⁻¹ := by rw [hx.2.1 _ h1]
      _ = s * (g * x * g⁻¹) := by group
  · calc g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
      _ = 1 := by rw [hx.2.2]; group

variable [Finite L]

/-- In a finite group, a `p`-subgroup of a subgroup containing a Sylow `p`-subgroup `S` is conjugate
into `S` by an element of that subgroup. -/
theorem exists_conj_mem_sylow_of_le {p : ℕ} [Fact p.Prime] (S : Sylow p L) {K : Subgroup L}
    (hSK : S.toSubgroup ≤ K) {P : Subgroup L} (hP : IsPGroup p P) (hPK : P ≤ K) :
    ∃ c ∈ K, ∀ x ∈ P, c * x * c⁻¹ ∈ S.toSubgroup := by
  let S' : Sylow p K := S.subtype hSK
  obtain ⟨Q, hQ⟩ := (hP.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq K Q S'
  refine ⟨c, c.2, fun x hx => ?_⟩
  have h1 : (⟨x, hPK hx⟩ : K) ∈ Q.toSubgroup := hQ hx
  have h2 : c * (⟨x, hPK hx⟩ : K) * c⁻¹ ∈ S'.toSubgroup := by
    rw [← hc, Sylow.smul_def]
    exact ⟨_, h1, rfl⟩
  exact h2

/-- Let `S` be a Sylow `2`-subgroup of a finite group and `E` a subgroup centralizing `S` and
containing every involution of `S`, on which the normalizer of `S` acts trivially. Then an element
`e` of `E` with `e * e = 1` commutes with no conjugate of itself other than `e`. -/
theorem eq_of_commute_conj_of_omega (S : Sylow 2 L) {E : Subgroup L}
    (hEc : ∀ e ∈ E, ∀ s ∈ S.toSubgroup, e * s = s * e)
    (hinv : ∀ x ∈ S.toSubgroup, x * x = 1 → x ∈ E)
    (hN : ∀ g ∈ normalizer (S.toSubgroup : Set L), ∀ e ∈ E, g * e * g⁻¹ = e)
    {e : L} (he : e ∈ E) (he2 : e * e = 1) {g : L}
    (hg : (g * e * g⁻¹) * e = e * (g * e * g⁻¹)) : g * e * g⁻¹ = e := by
  set e' := g * e * g⁻¹ with he'
  have he'2 : e' * e' = 1 := by
    rw [he']
    calc g * e * g⁻¹ * (g * e * g⁻¹) = g * (e * e) * g⁻¹ := by group
      _ = 1 := by rw [he2]; group
  -- the cyclic subgroup generated by `e'` is a `2`-group in the centralizer of `e`
  let P : Subgroup L := zpowers e'
  have hP2 : IsPGroup 2 P :=
    TwoAutomorphismSquare.isPGroup_zpowers (k := 1) (by rw [pow_one, sq, he'2])
  have hPC : P ≤ centralizer {e} := zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hg)
  have hSC : S.toSubgroup ≤ centralizer {e} := fun s hs =>
    mem_centralizer_singleton_iff.mpr (hEc e he s hs).symm
  obtain ⟨c, hcC, hcS⟩ := exists_conj_mem_sylow_of_le S hSC hP2 hPC
  have hce : c * e * c⁻¹ = e := by
    have := mem_centralizer_singleton_iff.mp hcC
    rw [this]; group
  -- the conjugate of `e'` by `c` lies in `E`
  have h1 : c * e' * c⁻¹ ∈ S.toSubgroup := hcS e' (mem_zpowers e')
  have h2 : c * e' * c⁻¹ ∈ E := by
    apply hinv _ h1
    calc c * e' * c⁻¹ * (c * e' * c⁻¹) = c * (e' * e') * c⁻¹ := by group
      _ = 1 := by rw [he'2]; group
  -- central fusion
  have hcent : ∀ x ∈ E, x ∈ centralizer (S.toSubgroup : Set L) := fun x hx =>
    mem_centralizer_iff.mpr fun s hs => (hEc x hx s hs).symm
  have hconj : (c * g)⁻¹⁻¹ * e * (c * g)⁻¹ ∈ centralizer (S.toSubgroup : Set L) := by
    have : (c * g)⁻¹⁻¹ * e * (c * g)⁻¹ = c * e' * c⁻¹ := by rw [he']; group
    rw [this]
    exact hcent _ h2
  obtain ⟨n, hn, hne⟩ := S.conj_eq_normalizer_conj_of_mem_centralizer e (c * g)⁻¹
    (hcent e he) hconj
  have hn' : n⁻¹ * e * n = e := by
    have h3 := hN n⁻¹ (inv_mem hn) e he
    rwa [inv_inv] at h3
  have h4 : c * e' * c⁻¹ = e := by
    rw [← hn', ← hne]
    rw [he']
    group
  calc e' = c⁻¹ * (c * e' * c⁻¹) * c := by group
    _ = c⁻¹ * e * c := by rw [h4]
    _ = c⁻¹ * (c * e * c⁻¹) * c := by rw [hce]
    _ = e := by group

/-- In a finite group, if the commutators of every element with a `2`-group `E` of exponent `2` lie
in a subgroup `O` of odd order, every left coset of `O` contains an element centralizing `E`. -/
theorem exists_centralizing_mem_coset {E O : Subgroup L}
    (hE2 : ∀ e ∈ E, e * e = 1) (hO : Odd (Nat.card O))
    (hEO : ∀ e ∈ E, ∀ g : L, g * e * g⁻¹ * e⁻¹ ∈ O) (x : L) :
    ∃ y : L, (∀ e ∈ E, e * y = y * e) ∧ y⁻¹ * x ∈ O := by
  let α := {y : L // x⁻¹ * y ∈ O}
  have hmem : ∀ e ∈ E, ∀ y : L, x⁻¹ * y ∈ O → x⁻¹ * (e * y * e⁻¹) ∈ O := by
    intro e he y hy
    have h1 : y⁻¹ * e * y⁻¹⁻¹ * e⁻¹ ∈ O := hEO e he y⁻¹
    have e1 : x⁻¹ * (e * y * e⁻¹) = (x⁻¹ * y) * (y⁻¹ * e * y⁻¹⁻¹ * e⁻¹) := by group
    rw [e1]
    exact O.mul_mem hy h1
  let act : MulAction E α :=
    { smul := fun e y => ⟨e * y * (e : L)⁻¹, hmem e e.2 y y.2⟩
      one_smul := fun y => Subtype.ext (by simp [HSMul.hSMul])
      mul_smul := fun e₁ e₂ y => Subtype.ext (by
        change ((e₁ * e₂ : E) : L) * y * ((e₁ * e₂ : E) : L)⁻¹ =
          (e₁ : L) * ((e₂ : L) * y * (e₂ : L)⁻¹) * (e₁ : L)⁻¹
        rw [Subgroup.coe_mul]
        group) }
  have hEp : IsPGroup 2 E := by
    intro e
    refine ⟨1, Subtype.ext ?_⟩
    change (e : L) ^ 2 ^ 1 = 1
    rw [pow_one, sq]
    exact hE2 e e.2
  have hcard : Nat.card α = Nat.card O := Nat.card_congr
    { toFun := fun y => ⟨x⁻¹ * y, y.2⟩
      invFun := fun o => ⟨x * o, by simp⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun o => Subtype.ext (by simp) }
  have hnd : ¬ 2 ∣ Nat.card α := by
    rw [hcard]
    exact fun h => (Nat.not_even_iff_odd.mpr hO) (even_iff_two_dvd.mpr h)
  have := Finite.of_injective (fun y : α => (y : L)) Subtype.val_injective
  obtain ⟨y, hy⟩ := hEp.nonempty_fixed_point_of_prime_not_dvd_card α hnd
  refine ⟨y, fun e he => ?_, ?_⟩
  · have h1 : (⟨e, he⟩ : E) • y = y := hy ⟨e, he⟩
    have h2 : e * y * e⁻¹ = y := congrArg Subtype.val h1
    calc e * y = e * y * e⁻¹ * e := by group
      _ = y * e := by rw [h2]
  · have := O.inv_mem y.2
    rwa [mul_inv_rev, inv_inv] at this

omit [Finite L] in
/-- A subgroup of order `4` and exponent `2` is a Klein four-group. -/
theorem isKleinFour_of_card_four {E : Subgroup L} (hE2 : ∀ e ∈ E, e * e = 1)
    (hcard : Nat.card E = 4) : IsKleinFour E := by
  refine ⟨hcard, (Nat.prime_two.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one
    fun x => Subtype.ext ((sq (x : L)).trans (hE2 x x.2)))).resolve_left fun h => ?_⟩
  have := Monoid.exp_eq_one_iff.mp h
  rw [Nat.card_of_subsingleton (1 : E)] at hcard
  omega

omit [Finite L] in
/-- In a subgroup of order `4` and exponent `2`, two different nonidentity elements `e` and `a`
give all elements `1`, `e`, `a` and `e * a`. -/
theorem eq_of_card_four {E : Subgroup L} (hE2 : ∀ e ∈ E, e * e = 1) (hcard : Nat.card E = 4)
    {e a m : L} (he : e ∈ E) (ha : a ∈ E) (hm : m ∈ E) (he1 : e ≠ 1) (ha1 : a ≠ 1)
    (hae : a ≠ e) : m = 1 ∨ m = e ∨ m = a ∨ m = e * a := by
  have := isKleinFour_of_card_four hE2 hcard
  by_contra! h
  exact h.2.2.2 (congrArg Subtype.val (IsKleinFour.eq_mul_of_ne_all (x := (⟨e, he⟩ : E))
    (y := ⟨a, ha⟩) (z := ⟨m, hm⟩) (fun h' => he1 (congrArg Subtype.val h'))
    (fun h' => ha1 (congrArg Subtype.val h')) (fun h' => hae (congrArg Subtype.val h').symm)
    (fun h' => h.1 (congrArg Subtype.val h')) (fun h' => h.2.1 (congrArg Subtype.val h'))
    fun h' => h.2.2.1 (congrArg Subtype.val h')))

omit [Finite L] in
/-- Let `R` have exponent `2` and contain `E`, and let `H'` and `J'` have index `2` in `R` and meet
`E` in nontrivial subgroups with trivial intersection. Then every element of `R` is the product of
an element of `E` and an element of `H' ⊓ J'`. -/
theorem exists_mul_of_hyperplanes {E R H' J' : Subgroup L} (hR2 : ∀ r ∈ R, r * r = 1)
    (hER : E ≤ R) (hH' : H'.relIndex R = 2) (hJ' : J'.relIndex R = 2)
    (hHJ : (E ⊓ H') ⊓ (E ⊓ J') = ⊥) (hH1 : E ⊓ H' ≠ ⊥) (hJ1 : E ⊓ J' ≠ ⊥) :
    ∀ r ∈ R, ∃ e ∈ E, ∃ k ∈ H' ⊓ J', r = e * k := by
  obtain ⟨t, ⟨htE, htH⟩, ht1⟩ := (E ⊓ H').ne_bot_iff_exists_ne_one.mp hH1 |>.elim fun x hx =>
    (⟨x, x.2, fun h => hx (Subtype.ext h)⟩ : ∃ t : L, t ∈ E ⊓ H' ∧ t ≠ 1)
  obtain ⟨s, ⟨hsE, hsJ⟩, hs1⟩ := (E ⊓ J').ne_bot_iff_exists_ne_one.mp hJ1 |>.elim fun x hx =>
    (⟨x, x.2, fun h => hx (Subtype.ext h)⟩ : ∃ t : L, t ∈ E ⊓ J' ∧ t ≠ 1)
  have htJ : t ∉ J' := fun h => ht1 (by
    have h1 : t ∈ (E ⊓ H') ⊓ (E ⊓ J') := ⟨⟨htE, htH⟩, ⟨htE, h⟩⟩
    rwa [hHJ, mem_bot] at h1)
  have hsH : s ∉ H' := fun h => hs1 (by
    have h1 : s ∈ (E ⊓ H') ⊓ (E ⊓ J') := ⟨⟨hsE, h⟩, ⟨hsE, hsJ⟩⟩
    rwa [hHJ, mem_bot] at h1)
  have key : ∀ r ∈ R, ∀ e ∈ E, e * r ∈ H' → e * r ∈ J' → ∃ e ∈ E, ∃ k ∈ H' ⊓ J', r = e * k := by
    intro r _ e he h1 h2
    exact ⟨e, he, e * r, ⟨h1, h2⟩, by rw [← mul_assoc, hR2 e (hER he), one_mul]⟩
  have hstH : s * t ∉ H' := by
    rw [mul_mem_iff_of_relIndex_two hH' (hER hsE) (hER htE)]
    exact fun h => hsH (h.mpr htH)
  have hstJ : s * t ∉ J' := by
    rw [mul_mem_iff_of_relIndex_two hJ' (hER hsE) (hER htE)]
    exact fun h => htJ (h.mp hsJ)
  intro r hr
  by_cases h1 : r ∈ H' <;> by_cases h2 : r ∈ J'
  · exact key r hr 1 E.one_mem (by rwa [one_mul]) (by rwa [one_mul])
  · exact key r hr t htE
      ((mul_mem_iff_of_relIndex_two hH' (hER htE) hr).mpr (iff_of_true htH h1))
      ((mul_mem_iff_of_relIndex_two hJ' (hER htE) hr).mpr (iff_of_false htJ h2))
  · exact key r hr s hsE
      ((mul_mem_iff_of_relIndex_two hH' (hER hsE) hr).mpr (iff_of_false hsH h1))
      ((mul_mem_iff_of_relIndex_two hJ' (hER hsE) hr).mpr (iff_of_true hsJ h2))
  · have hst := E.mul_mem hsE htE
    exact key r hr (s * t) hst
      ((mul_mem_iff_of_relIndex_two hH' (hER hst) hr).mpr (iff_of_false hstH h1))
      ((mul_mem_iff_of_relIndex_two hJ' (hER hst) hr).mpr (iff_of_false hstJ h2))

omit [Finite L] in
/-- The return argument. Let an elementary abelian `2`-subgroup `R` be the product of a subgroup `E`
of order `4` and a subgroup `K` meeting `E` trivially, let `g` centralize `K` and rotate `R` modulo
`K`, and let `n` centralize in `R` exactly `E` and have its commutators with `R` in `E`. If no
nonidentity element of `E` is conjugate into `K` and two elements of `E` conjugate in the group are
equal, these hypotheses are contradictory. -/
theorem false_of_return {R E K : Subgroup L} {g n : L} (hR2 : ∀ r ∈ R, r * r = 1) (hER : E ≤ R)
    (hKR : K ≤ R) (hdec : ∀ r ∈ R, ∃ e ∈ E, ∃ k ∈ K, r = e * k) (hEK : E ⊓ K = ⊥)
    (hcard : Nat.card E = 4) (hg : RotatesModulo g R K) (hn1 : ∀ e ∈ E, n * e = e * n)
    (hn2 : ∀ r ∈ R, r ∉ E → n * r ≠ r * n) (hn3 : ∀ r ∈ R, n * r * n⁻¹ * r⁻¹ ∈ E)
    (hfus : ∀ x : L, ∀ e ∈ E, x * e * x⁻¹ ∈ E → x * e * x⁻¹ = e)
    (hret : ∀ x : L, ∀ e ∈ E, e ≠ 1 → x * e * x⁻¹ ∉ K) : False := by
  have hcomm := comm_of_sq hR2
  have hE2 : ∀ e ∈ E, e * e = 1 := fun e he => hR2 e (hER he)
  have hdisj : ∀ x : L, x ∈ E → x ∈ K → x = 1 := fun x h1 h2 => by
    have h3 : x ∈ E ⊓ K := ⟨h1, h2⟩
    rwa [hEK, mem_bot] at h3
  have : Finite E := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨e, he, he1⟩ : ∃ e ∈ E, e ≠ 1 := by
    have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨e, he⟩ := exists_ne (1 : E)
    exact ⟨e, e.2, fun h => he (Subtype.ext h)⟩
  have heK : e ∉ K := fun h => he1 (hdisj e he h)
  -- the image of `e`
  obtain ⟨a, ha, c, hc, hgc⟩ := hdec _ (hg.1 e (hER he))
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hret g e he he1 (by rw [hgc, one_mul]; exact hc)
  have hae : a ≠ e := by
    rintro rfl
    apply hg.2.2 a (hER he) heK
    rw [hgc, inv_mul_cancel_left]
    exact hc
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [mul_one] at hgc
    exact hae (by rw [← hgc]; exact hfus g e he (by rw [hgc]; exact ha))
  have hcE : c ∉ E := fun h => hc1 (hdisj c h hc)
  have hgcc : g * c * g⁻¹ = c := by rw [hg.2.1 c hc]; group
  -- the commutator of `n` with `c`
  set m := n * c * n⁻¹ * c⁻¹ with hm
  have hmE : m ∈ E := hn3 c (hKR hc)
  have hnc : n * c * n⁻¹ = m * c := by rw [hm]; group
  have hm1 : m ≠ 1 := by
    intro h
    apply hn2 c (hKR hc) hcE
    calc n * c = n * c * n⁻¹ * n := by group
      _ = c * n := by rw [hnc, h, one_mul]
  have hnE : ∀ x ∈ E, n * x * n⁻¹ = x := fun x hx => by rw [hn1 x hx]; group
  have heaE : e * a ∈ E := E.mul_mem he ha
  have hea1 : e * a ≠ 1 := by
    intro h
    apply hae
    calc a = (e * e) * a := by rw [hE2 e he, one_mul]
      _ = e * (e * a) := by group
      _ = e := by rw [h, mul_one]
  -- the image of `a`
  obtain ⟨a', ha', c', hc', hga⟩ := hdec _ (hg.1 a (hER ha))
  have ha'eq : a' = e * a := by
    rcases eq_of_card_four hE2 hcard he ha ha' he1 ha1 hae with h | h | h | h
    · exact absurd (by rw [hga, h, one_mul]; exact hc') (hret g a ha ha1)
    · exfalso
      apply hg.2.2 (e * a) (hER heaE) (fun h1 => hea1 (hdisj _ heaE h1))
      have h1 : g * (e * a) * g⁻¹ = (e * a) * (c * c') := by
        calc g * (e * a) * g⁻¹ = (g * e * g⁻¹) * (g * a * g⁻¹) := by group
          _ = a * c * (e * c') := by rw [hgc, hga, h]
          _ = a * (c * e) * c' := by group
          _ = a * (e * c) * c' := by rw [hcomm c (hKR hc) e (hER he)]
          _ = (a * e) * (c * c') := by group
          _ = (e * a) * (c * c') := by rw [hcomm a (hER ha) e (hER he)]
      rw [h1, inv_mul_cancel_left]
      exact K.mul_mem hc hc'
    · exfalso
      apply hg.2.2 a (hER ha) (fun h1 => ha1 (hdisj a ha h1))
      rw [hga, h, inv_mul_cancel_left]
      exact hc'
    · exact h
  have hgc' : g * c' * g⁻¹ = c' := by rw [hg.2.1 c' hc']; group
  have hgga : g * (g * a * g⁻¹) * g⁻¹ = e * c := by
    calc g * (g * a * g⁻¹) * g⁻¹ = (g * e * g⁻¹) * (g * a * g⁻¹) * (g * c' * g⁻¹) := by
          nth_rewrite 1 [hga]
          rw [ha'eq]
          group
      _ = a * c * (e * a * c') * c' := by rw [hgc, hga, ha'eq, hgc']
      _ = a * (c * (e * a)) * (c' * c') := by group
      _ = a * ((e * a) * c) := by
          rw [hR2 c' (hKR hc'), mul_one, hcomm c (hKR hc) (e * a) (hER heaE)]
      _ = (a * (e * a)) * c := by group
      _ = ((e * a) * a) * c := by rw [hcomm a (hER ha) (e * a) (hER heaE)]
      _ = e * (a * a) * c := by group
      _ = e * c := by rw [hE2 a ha, mul_one]
  have hma : m ≠ a := by
    intro h
    apply hret (n * g) e he he1
    have h1 : n * g * e * (n * g)⁻¹ = c := by
      calc n * g * e * (n * g)⁻¹ = n * (g * e * g⁻¹) * n⁻¹ := by group
        _ = (n * a * n⁻¹) * (n * c * n⁻¹) := by rw [hgc]; group
        _ = a * (a * c) := by rw [hnE a ha, hnc, h]
        _ = (a * a) * c := by group
        _ = c := by rw [hE2 a ha, one_mul]
    rw [h1]
    exact hc
  have hme : m ≠ e := by
    intro h
    apply hret (n * g * g) a ha ha1
    have h1 : n * g * g * a * (n * g * g)⁻¹ = c := by
      calc n * g * g * a * (n * g * g)⁻¹ = n * (g * (g * a * g⁻¹) * g⁻¹) * n⁻¹ := by group
        _ = (n * e * n⁻¹) * (n * c * n⁻¹) := by rw [hgga]; group
        _ = e * (e * c) := by rw [hnE e he, hnc, h]
        _ = (e * e) * c := by group
        _ = c := by rw [hE2 e he, one_mul]
    rw [h1]
    exact hc
  have hmea : m = e * a := by
    rcases eq_of_card_four hE2 hcard he ha hmE he1 ha1 hae with h | h | h | h
    exacts [absurd h hm1, absurd h hme, absurd h hma, h]
  -- the square of `n * g` conjugates `e` to `a`
  have h1 : n * (g * e * g⁻¹) * n⁻¹ = e * c := by
    calc n * (g * e * g⁻¹) * n⁻¹ = (n * a * n⁻¹) * (n * c * n⁻¹) := by rw [hgc]; group
      _ = a * (e * a * c) := by rw [hnE a ha, hnc, hmea]
      _ = (a * (e * a)) * c := by group
      _ = ((e * a) * a) * c := by rw [hcomm a (hER ha) (e * a) (hER heaE)]
      _ = e * (a * a) * c := by group
      _ = e * c := by rw [hE2 a ha, mul_one]
  have h2 : n * g * n * g * e * (n * g * n * g)⁻¹ = a := by
    calc n * g * n * g * e * (n * g * n * g)⁻¹
        = n * (g * (n * (g * e * g⁻¹) * n⁻¹) * g⁻¹) * n⁻¹ := by group
      _ = n * ((g * e * g⁻¹) * (g * c * g⁻¹)) * n⁻¹ := by rw [h1]; group
      _ = n * (a * (c * c)) * n⁻¹ := by rw [hgc, hgcc]; group
      _ = a := by rw [hR2 c (hKR hc), mul_one, hnE a ha]
  have h3 := hfus (n * g * n * g) e he (by rw [h2]; exact ha)
  exact hae (h2.symm.trans h3)

/-- Two different subgroups of index `2` of `E` with trivial intersection force `E` to have order
`4`. -/
theorem card_eq_four {E H J : Subgroup L} (hHE : H ≤ E) (hJE : J ≤ E) (hH : H.relIndex E = 2)
    (hJ : J.relIndex E = 2) (hne : H ≠ J) (hHJ : H ⊓ J = ⊥) : Nat.card E = 4 := by
  have h1 : Nat.card E ≤ 4 := by
    have := relIndex_inf_le (H := H) (K := J) (L := E)
    rwa [hHJ, relIndex_bot_left, hH, hJ] at this
  have h2 : 2 * Nat.card H = Nat.card E := by
    have := relIndex_mul_card H E
    rwa [hH, inf_eq_left.mpr hHE] at this
  have h3 : 2 * Nat.card J = Nat.card E := by
    have := relIndex_mul_card J E
    rwa [hJ, inf_eq_left.mpr hJE] at this
  have h4 : Nat.card H ≠ 1 := by
    intro h
    apply hne
    rw [card_eq_one.mp h, card_eq_one.mp (show Nat.card J = 1 by omega)]
  have h5 : 0 < Nat.card H := Nat.card_pos
  omega

/-- In a finite group, an element of the normalizer of a Sylow `2`-subgroup `S` whose square lies in
a subgroup containing `S` lies in that subgroup. -/
private theorem mem_of_sq_mem_of_mem_normalizer (S : Sylow 2 L) {C : Subgroup L}
    (hSC : S.toSubgroup ≤ C) {g : L} (hg : g ∈ normalizer (S.toSubgroup : Set L))
    (h2 : g ^ 2 ∈ C) : g ∈ C := by
  obtain ⟨a, m, hm, hgm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  have h1 : IsPGroup 2 (zpowers (g ^ m)) := TwoAutomorphismSquare.isPGroup_zpowers (k := a)
    (by rw [← pow_mul, mul_comm, ← hgm, pow_orderOf_eq_one])
  have h3 : g ^ m ∈ S.toSubgroup :=
    ((h1.inf_normalizer_sylow S).le ⟨mem_zpowers _, pow_mem hg m⟩).2
  obtain ⟨q, hq⟩ := hm
  have h4 : g = ((g ^ 2) ^ q)⁻¹ * g ^ m := by
    rw [hq, pow_succ g (2 * q), pow_mul, inv_mul_cancel_left]
  rw [h4]
  exact C.mul_mem (C.inv_mem (C.pow_mem h2 q)) (hSC h3)

/-- In a finite group, let `E` be a subgroup of order `4` and exponent `2` of the centre of a Sylow
`2`-subgroup `S`. An element of the normalizer of `S` whose conjugation sends `E` into itself and
moves one element of `E` rotates `E` modulo the trivial subgroup. -/
theorem rotatesModulo_bot_of_moves (S : Sylow 2 L) {E : Subgroup L}
    (hE : CentralElementary S.toSubgroup E) (hcard : Nat.card E = 4) {g : L}
    (hg : g ∈ normalizer (S.toSubgroup : Set L)) (hgE : ∀ e ∈ E, g * e * g⁻¹ ∈ E) {e₀ : L}
    (he₀ : e₀ ∈ E) (hmove : g * e₀ * g⁻¹ ≠ e₀) : RotatesModulo g E ⊥ := by
  refine ⟨hgE, fun y hy => by rw [mem_bot.mp hy, mul_one, one_mul], fun e he he1 hcon => ?_⟩
  rw [mem_bot] at he1 hcon
  have hge : g * e * g⁻¹ = e := (inv_mul_eq_one.mp hcon).symm
  have he₀1 : e₀ ≠ 1 := by
    rintro rfl
    exact hmove (by rw [mul_one, mul_inv_cancel])
  have he₀e : e₀ ≠ e := by
    rintro rfl
    exact hmove hge
  have hinj : ∀ x y : L, g * x * g⁻¹ = g * y * g⁻¹ → x = y := fun x y h =>
    mul_left_cancel (mul_right_cancel h)
  rcases eq_of_card_four hE.sq hcard he he₀ (hgE e₀ he₀) he1 he₀1 he₀e with h | h | h | h
  · exact he₀1 (hinj e₀ 1 (by rw [h, mul_one, mul_inv_cancel]))
  · exact he₀e (hinj e₀ e (h.trans hge.symm))
  · exact hmove h
  · apply hmove
    have h2 : g ^ 2 ∈ centralizer {e₀} := by
      rw [mem_centralizer_singleton_iff]
      have h3 : g ^ 2 * e₀ * (g ^ 2)⁻¹ = e₀ := by
        calc g ^ 2 * e₀ * (g ^ 2)⁻¹ = g * (g * e₀ * g⁻¹) * g⁻¹ := by rw [sq]; group
          _ = g * (e * e₀) * g⁻¹ := by rw [h]
          _ = (g * e * g⁻¹) * (g * e₀ * g⁻¹) := by group
          _ = e * (e * e₀) := by rw [hge, h]
          _ = (e * e) * e₀ := by group
          _ = e₀ := by rw [hE.sq e he, one_mul]
      calc g ^ 2 * e₀ = g ^ 2 * e₀ * (g ^ 2)⁻¹ * g ^ 2 := by group
        _ = e₀ * g ^ 2 := by rw [h3]
    have hSC : S.toSubgroup ≤ centralizer {e₀} := fun s hs =>
      mem_centralizer_singleton_iff.mpr (hE.comm e₀ he₀ s hs).symm
    have h3 : g * e₀ = e₀ * g :=
      mem_centralizer_singleton_iff.mp (mem_of_sq_mem_of_mem_normalizer S hSC hg h2)
    rw [h3, mul_inv_cancel_right]

/-- In a finite group, a proper subgroup `T` of a `2`-subgroup `S` is normalized by an element of
`S` outside `T` whose square lies in `T`. -/
theorem exists_sq_mem_of_lt {S T : Subgroup L} (hS : IsPGroup 2 S) (hTS : T < S) :
    ∃ n ∈ S, n ∉ T ∧ n ∈ normalizer (T : Set L) ∧ n ^ 2 ∈ T := by
  obtain ⟨x, hxS, hxN, hxT⟩ := TwoAutomorphismSquare.exists_mem_normalizer_notMem hS hTS
  obtain ⟨k, hk⟩ := hS ⟨x, hxS⟩
  obtain ⟨i, hi, hi2⟩ := TwoAutomorphismSquare.exists_two_pow_sq_mem hxT (k := k)
    (by rw [show x ^ 2 ^ k = 1 from congrArg Subtype.val hk]; exact T.one_mem)
  exact ⟨x ^ 2 ^ i, S.pow_mem hxS _, hi, pow_mem hxN _, hi2⟩

end MathlibExt.GroupTheory.CoprimeAction
