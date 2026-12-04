/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Sierpiński and Riesel repstring covering correspondence

For natural numbers $k \ge 1$, $\mathfrak{t} \ge 1$, $w \ge 1$, and $z \ge 0$, a single finite
covering system produces Sierpiński numbers along the binary repstrings $k_2^{(z;t)}$ with
$t \equiv \mathfrak{t} \pmod{w}$ if and only if a single finite covering system produces Riesel
numbers along $k_2^{(z;t')}$ with $t' \equiv -\mathfrak{t} \pmod{w}$.

Writing $d = z + \ell$ where $\ell \ge 1$ is the binary digit length of $k$, every covering prime
$p$ divides $2^m - 1$ for some $m \ge 1$ and is therefore odd. Constancy of the covering condition
along the progression forces $2^{dw} \equiv 1 \pmod p$, together with $p \mid w$ when
$2^d \equiv 1 \pmod p$, so shifting the covering exponents by $d\mathfrak{t}$ (or a matching
positive residue modulo $m$) interchanges the two families of covering conditions.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes, Leif Schaumann
  and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026),
  Article A12, Theorem 4.6 (p. 10). https://math.colgate.edu/~integers/aa12/aa12.pdf
-/

namespace MetaMathlibExt

namespace sierpinski_riesel_repstring_covering

private def shiftTriples (Δ : ℕ) (S : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  S.image fun s => (s.1 + Δ, s.2.1, s.2.2)

private theorem isCoveringSystem_shiftTriples (Δ : ℕ) {S : Finset (ℕ × ℕ × ℕ)}
    (hcov : Int.IsCoveringSystem (S.image fun s => ((s.1 : ℤ), s.2.1))) :
    Int.IsCoveringSystem ((shiftTriples Δ S).image fun s => ((s.1 : ℤ), s.2.1)) := by
  intro x
  obtain ⟨c, hc, hcx⟩ := hcov (x - (Δ : ℤ))
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
  refine ⟨(((s.1 + Δ : ℕ) : ℤ), s.2.1), Finset.mem_image.mpr ?_, ?_⟩
  · exact ⟨(s.1 + Δ, s.2.1, s.2.2), Finset.mem_image_of_mem _ hs, rfl⟩
  · simpa only [sub_add_cancel, Nat.cast_add] using hcx.add (Int.ModEq.refl (Δ : ℤ))

private theorem injOn_shiftTriples (Δ : ℕ) {S : Finset (ℕ × ℕ × ℕ)}
    (hinj : Set.InjOn (fun s : ℕ × ℕ × ℕ => s.2.2) (S : Set (ℕ × ℕ × ℕ))) :
    Set.InjOn (fun s : ℕ × ℕ × ℕ => s.2.2)
      ((shiftTriples Δ S : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ hp
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs₁)
  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs₂)
  rw [hinj ha₁ ha₂ hp]

private theorem two_le_two_pow_block {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    2 ≤ 2 ^ (z + (Nat.digits 2 k).length) := by
  have hlen : 0 < (Nat.digits 2 k).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  simpa only [pow_one] using
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ z + (Nat.digits 2 k).length)

private theorem one_le_repstring {k z t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    1 ≤ repstring 2 k z t := by
  rw [repstring_eq_mul_geomSum (two_le_two_pow_block hk z)]
  have h0 : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have hle : (2 ^ (z + (Nat.digits 2 k).length)) ^ 0 ≤
      ∑ i ∈ Finset.range t, (2 ^ (z + (Nat.digits 2 k).length)) ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hsum : 1 ≤ ∑ i ∈ Finset.range t, (2 ^ (z + (Nat.digits 2 k).length)) ^ i := by
    simpa only [pow_zero] using hle
  exact Nat.mul_le_mul hk hsum

private theorem two_ne_zero_zmod {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hper : p ∣ 2 ^ m - 1) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hp2m : p ∣ 2 ^ m := hp2.trans (dvd_pow_self 2 (by omega))
  have hp1 : p ∣ 1 :=
    (Nat.dvd_add_right hper).mp (by simpa only [Nat.sub_add_cancel Nat.one_le_two_pow] using hp2m)
  exact hp.not_dvd_one hp1

private theorem two_pow_eq_one_zmod {p m : ℕ} (hper : p ∣ 2 ^ m - 1) :
    (2 : ZMod p) ^ m = 1 := by
  have hmod : 2 ^ m ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hper).symm
  simpa using (ZMod.natCast_eq_natCast_iff (2 ^ m) 1 p).mpr hmod

private def repSum (p d n : ℕ) : ZMod p :=
  ∑ i ∈ Finset.range n, ((2 : ZMod p) ^ d) ^ i

private theorem repstring_cast_zmod {k z t p : ℕ} (hk : 1 ≤ k) :
    (repstring 2 k z t : ZMod p) =
      (k : ZMod p) * repSum p (z + (Nat.digits 2 k).length) t := by
  rw [repstring_eq_mul_geomSum (two_le_two_pow_block hk z), repSum]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]

private theorem repSum_add (p d a b : ℕ) :
    repSum p d (a + b) = repSum p d a + ((2 : ZMod p) ^ d) ^ a * repSum p d b := by
  simp only [repSum, Finset.sum_range_add, pow_add, ← Finset.mul_sum]

private theorem repSum_period_zero {p d w t₀ : ℕ} (hp : p.Prime) (h2 : (2 : ZMod p) ≠ 0)
    {a u : ZMod p} (hu : u ≠ 0) (ht0 : a * repSum p d t₀ = u)
    (htw : a * repSum p d (t₀ + w) = u) : repSum p d w = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : a * repSum p d t₀ + a * (((2 : ZMod p) ^ d) ^ t₀ * repSum p d w) =
      a * repSum p d t₀ := by
    rw [← mul_add, ← repSum_add, htw, ht0]
  have hmul0 : a * (((2 : ZMod p) ^ d) ^ t₀ * repSum p d w) = 0 :=
    add_left_cancel (by simpa only [add_zero] using h1)
  have ha0 : a ≠ 0 := fun ha => hu (by simpa only [ha, zero_mul] using ht0.symm)
  have hx0 : ((2 : ZMod p) ^ d) ^ t₀ ≠ 0 := pow_ne_zero t₀ (pow_ne_zero d h2)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left ha0)).resolve_left hx0

private theorem repSum_relation {p d 𝔱 w t t' : ℕ} (hp : p.Prime) (hfw : repSum p d w = 0)
    (ht : t ≡ 𝔱 [MOD w]) (ht' : (t' : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w]) :
    repSum p d t' * ((2 : ZMod p) ^ d) ^ 𝔱 + repSum p d t = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hxw : ((2 : ZMod p) ^ d) ^ w = 1 := by
    have hg : repSum p d w * ((2 : ZMod p) ^ d - 1) = ((2 : ZMod p) ^ d) ^ w - 1 :=
      geom_sum_mul ((2 : ZMod p) ^ d) w
    rw [hfw, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hdvd_sum : w ∣ t' + 𝔱 := by
    have hz : ((t' + 𝔱 : ℕ) : ℤ) ≡ 0 [ZMOD w] := by
      simpa only [Nat.cast_add, neg_add_cancel] using ht'.add (Int.ModEq.refl (𝔱 : ℤ))
    exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hz)
  by_cases hx1 : (2 : ZMod p) ^ d = 1
  · have hw0 : (w : ZMod p) = 0 := by simpa [repSum, hx1] using hfw
    have hdvd_tt' : w ∣ t' + t := by
      have hz : ((t' + t : ℕ) : ℤ) ≡ 0 [ZMOD w] := by
        have ht_int : (t : ℤ) ≡ (𝔱 : ℤ) [ZMOD w] := Int.natCast_modEq_iff.mpr ht
        simpa only [Nat.cast_add, neg_add_cancel] using ht'.add ht_int
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hz)
    obtain ⟨q, hq⟩ := hdvd_tt'
    have hsum_cast :
        repSum p d t' * ((2 : ZMod p) ^ d) ^ 𝔱 + repSum p d t = ((t' + t : ℕ) : ZMod p) := by
      simp [repSum, hx1, Nat.cast_add]
    rw [hsum_cast, hq, Nat.cast_mul, hw0, zero_mul]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx1)
    rw [zero_mul, add_mul, mul_right_comm (repSum p d t') (((2 : ZMod p) ^ d) ^ 𝔱) _]
    have hg1 : repSum p d t' * ((2 : ZMod p) ^ d - 1) = ((2 : ZMod p) ^ d) ^ t' - 1 :=
      geom_sum_mul ((2 : ZMod p) ^ d) t'
    have hg2 : repSum p d t * ((2 : ZMod p) ^ d - 1) = ((2 : ZMod p) ^ d) ^ t - 1 :=
      geom_sum_mul ((2 : ZMod p) ^ d) t
    rw [hg1, hg2, sub_mul, one_mul, ← pow_add]
    obtain ⟨q, hq⟩ := hdvd_sum
    have hpow_sum : ((2 : ZMod p) ^ d) ^ (t' + 𝔱) = 1 := by rw [hq, pow_mul, hxw, one_pow]
    have hpow_t : ((2 : ZMod p) ^ d) ^ t = ((2 : ZMod p) ^ d) ^ 𝔱 :=
      pow_eq_pow_of_modEq ht hxw
    rw [hpow_sum, hpow_t]
    ring

private theorem sierpinski_dvd_to_zmod {k z t r p : ℕ} (hk : 1 ≤ k)
    (hdvd : p ∣ repstring 2 k z t * 2 ^ r + 1) :
    ((k : ZMod p) * (2 : ZMod p) ^ r) * repSum p (z + (Nat.digits 2 k).length) t = -1 := by
  have hz : ((repstring 2 k z t * 2 ^ r + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    repstring_cast_zmod hk] at hz
  apply eq_neg_of_add_eq_zero_left
  calc ((k : ZMod p) * (2 : ZMod p) ^ r) * repSum p (z + (Nat.digits 2 k).length) t + 1
      = (k : ZMod p) * repSum p (z + (Nat.digits 2 k).length) t * (2 : ZMod p) ^ r + 1 := by ring
    _ = 0 := hz

private theorem riesel_dvd_to_zmod {k z t r p : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hdvd : p ∣ repstring 2 k z t * 2 ^ r - 1) :
    ((k : ZMod p) * (2 : ZMod p) ^ r) * repSum p (z + (Nat.digits 2 k).length) t = 1 := by
  have hge : 1 ≤ repstring 2 k z t * 2 ^ r :=
    Nat.mul_le_mul (one_le_repstring hk ht) Nat.one_le_two_pow
  have hz : ((repstring 2 k z t * 2 ^ r - 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  rw [Nat.cast_sub hge] at hz
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    repstring_cast_zmod hk] at hz
  apply sub_eq_zero.mp
  calc ((k : ZMod p) * (2 : ZMod p) ^ r) * repSum p (z + (Nat.digits 2 k).length) t - 1
      = (k : ZMod p) * repSum p (z + (Nat.digits 2 k).length) t * (2 : ZMod p) ^ r - 1 := by ring
    _ = 0 := hz

private theorem riesel_dvd_of_zmod {k z t' r' p : ℕ} (hk : 1 ≤ k) (ht' : 1 ≤ t')
    (hz : (k : ZMod p) * repSum p (z + (Nat.digits 2 k).length) t' * (2 : ZMod p) ^ r' - 1 = 0) :
    p ∣ repstring 2 k z t' * 2 ^ r' - 1 := by
  have hge : 1 ≤ repstring 2 k z t' * 2 ^ r' :=
    Nat.mul_le_mul (one_le_repstring hk ht') Nat.one_le_two_pow
  refine (ZMod.natCast_eq_zero_iff _ p).mp ?_
  rw [Nat.cast_sub hge]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    repstring_cast_zmod hk] using hz

private theorem sierpinski_dvd_of_zmod {k z t r p : ℕ} (hk : 1 ≤ k)
    (hz : (k : ZMod p) * repSum p (z + (Nat.digits 2 k).length) t * (2 : ZMod p) ^ r + 1 = 0) :
    p ∣ repstring 2 k z t * 2 ^ r + 1 := by
  refine (ZMod.natCast_eq_zero_iff _ p).mp ?_
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    repstring_cast_zmod hk] using hz

end sierpinski_riesel_repstring_covering

@[expose] public section

open sierpinski_riesel_repstring_covering in
/-- **Theorem 4.6 (Sierpiński and Riesel repstring coverings correspond).** Let $k \ge 1$,
$\mathfrak{t} \ge 1$, $w \ge 1$ and $z \ge 0$ be natural numbers. There is a single finite set
of triples that is Sierpiński covering data for the $2$-repstring $k_2^{(z;t)}$ for every
$t \ge 1$ with $t \equiv \mathfrak{t} \pmod{w}$ if and only if there is a single finite set
of triples that is Riesel covering data for $k_2^{(z;t')}$ for every $t' \ge 1$ with
$t' \equiv -\mathfrak{t} \pmod{w}$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.6
(`integers-2026-A12-thm-4-6`). -/
public theorem sierpinskiCoveringData_repstring_iff_riesel {k 𝔱 w : ℕ} (hk : 1 ≤ k)
    (h𝔱 : 1 ≤ 𝔱) (hw : 1 ≤ w) (z : ℕ) :
    (∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 𝔱 [MOD w] →
        IsSierpinskiCoveringData (repstring 2 k z t) S) ↔
      ∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] →
        IsRieselCoveringData (repstring 2 k z t') S' := by
  let d := z + (Nat.digits 2 k).length
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hcov, hinj, hdata⟩ := hS 𝔱 h𝔱 Nat.ModEq.rfl
    have hS1 := hS (𝔱 + w) (by omega) (Nat.add_modEq_left_iff.mpr (dvd_refl w))
    refine ⟨shiftTriples (d * 𝔱) S, fun t' ht'1 ht'mod => ?_⟩
    refine ⟨isCoveringSystem_shiftTriples (d * 𝔱) hcov, injOn_shiftTriples (d * 𝔱) hinj, ?_⟩
    intro s' hs'
    obtain ⟨⟨r, m, p⟩, hs, rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨hm, hp, hper, hfac0⟩ := hdata (r, m, p) hs
    have hfac1 := (hS1.2.2 (r, m, p) hs).2.2.2
    refine ⟨hm, hp, hper, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hm hper
    have h0 := sierpinski_dvd_to_zmod hk hfac0
    have h1 := sierpinski_dvd_to_zmod hk hfac1
    have hfw := repSum_period_zero hp h2 (neg_ne_zero.mpr one_ne_zero) h0 h1
    have hrel := repSum_relation hp hfw Nat.ModEq.rfl ht'mod
    have hneg : repSum p d t' * ((2 : ZMod p) ^ d) ^ 𝔱 = -repSum p d 𝔱 :=
      eq_neg_of_add_eq_zero_left hrel
    refine riesel_dvd_of_zmod hk ht'1 ?_
    calc (k : ZMod p) * repSum p d t' * (2 : ZMod p) ^ (r + d * 𝔱) - 1
        = ((k : ZMod p) * (2 : ZMod p) ^ r) * (repSum p d t' * ((2 : ZMod p) ^ d) ^ 𝔱) - 1 := by
          rw [pow_add, pow_mul]; ring
      _ = -(((k : ZMod p) * (2 : ZMod p) ^ r) * repSum p d 𝔱) - 1 := by
          rw [hneg]; ring
      _ = 0 := by rw [h0]; ring
  · rintro ⟨S', hS'⟩
    let t₀' := w * (𝔱 + 1) - 𝔱
    have hw_mul : 𝔱 + 1 ≤ w * (𝔱 + 1) := Nat.le_mul_of_pos_left (𝔱 + 1) hw
    have ht₀'1 : 1 ≤ t₀' := by dsimp only [t₀']; omega
    have ht₀'mod : (t₀' : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] := by
      dsimp only [t₀']
      rw [Nat.cast_sub (by omega : 𝔱 ≤ w * (𝔱 + 1)), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simpa only [sub_eq_add_neg, zero_add] using
        (Int.modEq_zero_iff_dvd.mpr ⟨(𝔱 : ℤ) + 1, rfl⟩).add (Int.ModEq.refl (-(𝔱 : ℤ)))
    have ht₁'mod : ((t₀' + w : ℕ) : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] := by
      rw [Nat.cast_add]
      simpa only [add_zero] using ht₀'mod.add (Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩)
    obtain ⟨hcov, hinj, hdata⟩ := hS' t₀' ht₀'1 ht₀'mod
    have hS1 := hS' (t₀' + w) (by omega) ht₁'mod
    let M := ∏ s ∈ S', s.2.1
    have hM : 0 < M :=
      Finset.prod_pos fun s hs => Nat.lt_of_lt_of_le Nat.zero_lt_one (hdata s hs).1
    let Δ := M * (d * 𝔱) - d * 𝔱
    have hΔ : Δ + d * 𝔱 = M * (d * 𝔱) := Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hM)
    refine ⟨shiftTriples Δ S', fun t ht1 htmod => ?_⟩
    refine ⟨isCoveringSystem_shiftTriples Δ hcov, injOn_shiftTriples Δ hinj, ?_⟩
    intro s hs
    obtain ⟨⟨r', m, p⟩, hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm, hp, hper, hfac0⟩ := hdata (r', m, p) hs'
    have hfac1 := (hS1.2.2 (r', m, p) hs').2.2.2
    refine ⟨hm, hp, hper, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hm hper
    have hpm : (2 : ZMod p) ^ m = 1 := two_pow_eq_one_zmod hper
    have h0 := riesel_dvd_to_zmod hk ht₀'1 hfac0
    have h1 := riesel_dvd_to_zmod hk (by omega) hfac1
    have hfw := repSum_period_zero hp h2 one_ne_zero h0 h1
    have hrel := repSum_relation hp hfw htmod ht₀'mod
    have hneg : repSum p d t = -(repSum p d t₀' * ((2 : ZMod p) ^ d) ^ 𝔱) :=
      eq_neg_of_add_eq_zero_right hrel
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun x : ℕ × ℕ × ℕ => x.2.1) hs'
    have hqM : M = m * q := hq
    have hΔpow : ((2 : ZMod p) ^ d) ^ 𝔱 * (2 : ZMod p) ^ Δ = 1 := by
      rw [← pow_mul, ← pow_add, add_comm, hΔ, hqM, mul_assoc, pow_mul, hpm, one_pow]
    refine sierpinski_dvd_of_zmod hk ?_
    calc (k : ZMod p) * repSum p d t * (2 : ZMod p) ^ (r' + Δ) + 1
        = -(((k : ZMod p) * (2 : ZMod p) ^ r') *
            (repSum p d t₀' * (((2 : ZMod p) ^ d) ^ 𝔱 * (2 : ZMod p) ^ Δ))) + 1 := by
          rw [hneg, pow_add]; ring
      _ = -(((k : ZMod p) * (2 : ZMod p) ^ r') * repSum p d t₀') + 1 := by
          rw [hΔpow, mul_one]
      _ = 0 := by rw [h0]; ring

end

end MetaMathlibExt
