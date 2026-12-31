/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Short sums of combinations of the pieces `χ(n / d)`

Let `χ` be a primitive Dirichlet character modulo `q ≥ 2`, let `k ≥ 1`, and for `d ∣ q ^ (k - 1)`
let `F_d(n) = χ(n / d)` if `d ∣ n` and `F_d(n) = 0` otherwise, read on `ZMod (q ^ k)`.
`characterLike_variance`: for coefficients with `|c_d| = 1` and for `H > 0`, the sums of
`∑ c_d F_d` over blocks, averaged over the starting points in `ZMod (q ^ k)` and the block lengths
in `(H, 2 H]`, have mean square at least `⌊H / 2⌋ / (4 H q)` times the number of `i < k` with
`2 q ^ i ≤ H`. The Lean statement has the sums in place of the averages, and holds for all `H`.

The pieces `F_d` have disjoint Fourier supports, also after shifts: only characters of exact order
`d q` occur in `F_d`, because `d q` is a period and, by primitivity, the sums of `F_d` over `p`
steps of `d q / p` vanish for every prime `p ∣ q`. So the mean square of the combination is the sum
of those of the pieces, and the pieces `d = q ^ i` with `i < k` and `2 q ^ i ≤ H` give the bound: an
interval of length `q ^ i` contains exactly one multiple of `q ^ i`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

section Fiber

variable {q : ℕ} [NeZero q]

-- A primitive character sums to zero over each fiber of reduction to a proper divisor.
private lemma primitive_fiber_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {e : ℕ}
    (he : e ∣ q) (hlt : e < q) (u : ZMod q) :
    ∑ v : ZMod q, (if ZMod.castHom he (ZMod e) v = ZMod.castHom he (ZMod e) u then χ v else 0) =
      0 := by
  classical
  have hnot : ¬ χ.FactorsThrough e := by
    intro h
    have hle : χ.conductor ≤ e := Nat.sInf_le h
    rw [hχ] at hle
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap he] at hnot
  obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp hnot
  have hw1' : ZMod.castHom he (ZMod e) (w : ZMod q) = 1 := by
    have h := congrArg (fun x : (ZMod e)ˣ => (x : ZMod e)) (MonoidHom.mem_ker.mp hw1)
    simpa [ZMod.unitsMap_val, ZMod.castHom_apply] using h
  have hw2' : χ (w : ZMod q) ≠ 1 := by
    intro h
    apply hw2
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext
    rw [MulChar.coe_toUnitHom, h, Units.val_one]
  set f : ZMod q → ℂ := fun v =>
    if ZMod.castHom he (ZMod e) v = ZMod.castHom he (ZMod e) u then χ v else 0 with hf
  set S := ∑ v : ZMod q, f v with hS
  have hmul : S = χ (w : ZMod q) * S := by
    have h := Equiv.sum_comp (Units.mulLeft w) f
    calc S = ∑ v : ZMod q, f ((Units.mulLeft w) v) := h.symm
      _ = ∑ v : ZMod q, χ (w : ZMod q) * f v := by
          refine sum_congr rfl fun v _ => ?_
          have hv : (Units.mulLeft w) v = (w : ZMod q) * v := rfl
          rw [hv, hf]
          simp only [map_mul, hw1', one_mul]
          split <;> simp
      _ = χ (w : ZMod q) * S := (mul_sum _ _ _).symm
  have h1 : (1 - χ (w : ZMod q)) * S = 0 := by rw [sub_mul, one_mul, ← hmul, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hw2'
  · exact h

-- A primitive character sums to zero along `p` consecutive steps of `q / p`.
private lemma primitive_shift_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hpq : p ∣ q) (u : ℕ) :
    ∑ t ∈ range p, χ (((u + t * (q / p) : ℕ) : ZMod q)) = 0 := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  set e := q / p with he_def
  have hep : e * p = q := Nat.div_mul_cancel hpq
  have he : e ∣ q := ⟨p, hep.symm⟩
  have hepos : 0 < e := Nat.pos_of_ne_zero fun h => hq0 (by rw [← hep, h, zero_mul])
  have hlt : e < q := by
    rw [← hep]
    exact lt_mul_of_one_lt_right hepos hp.one_lt
  rw [← primitive_fiber_sum hχ he hlt (u : ZMod q), ← sum_filter]
  refine sum_bij (fun t _ => ((u + t * e : ℕ) : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self,
      mul_zero, add_zero]
  · intro t ht t' ht' h
    have ht1 := mem_range.mp ht
    have ht2 := mem_range.mp ht'
    rw [ZMod.natCast_eq_natCast_iff'] at h
    have h' : (u + t * e) % (e * p) = (u + t' * e) % (e * p) := by rw [hep]; exact h
    have hm := Nat.ModEq.add_left_cancel' u h'
    have hm' : t * e ≡ t' * e [MOD p * e] := by rw [mul_comm p e]; exact hm
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.mul_right_cancel' hepos.ne' hm') ht1 ht2
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    set w := v - (u : ZMod q) with hw
    have hw0 : ZMod.castHom he (ZMod e) w = 0 := by
      rw [hw, map_sub, hv', sub_self]
    have hdvd : e ∣ w.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hw0
      exact hw0
    obtain ⟨j, hj⟩ := hdvd
    have hjlt : j < p := by
      have := ZMod.val_lt w
      rw [hj, ← hep] at this
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨j, mem_range.mpr hjlt, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, mul_comm (j : ZMod q), ← Nat.cast_mul, ← hj,
      ZMod.natCast_zmod_val, hw, add_sub_cancel]

end Fiber

section Spectral

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/- The piece `n ↦ χ(n / d)` on multiples of `d`, and `0` elsewhere. -/
noncomputable def charPiece (d n : ℕ) : ℂ := if d ∣ n then χ ((n / d : ℕ) : ZMod q) else 0

-- `d q` is a period of `charPiece χ d`.
omit [NeZero q] in
private lemma charPiece_add_period {d : ℕ} (hd : 0 < d) (n : ℕ) :
    charPiece χ d (n + d * q) = charPiece χ d n := by
  unfold charPiece
  have h1 : d ∣ n + d * q ↔ d ∣ n := Nat.dvd_add_left (dvd_mul_right d q)
  by_cases h : d ∣ n
  · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
    obtain ⟨m, rfl⟩ := h
    rw [← mul_add, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    push_cast
    simp
  · rw [ite_eq_right (mt h1.mp h), ite_eq_right h]

-- Multiples of `d q` are periods too.
omit [NeZero q] in
private lemma charPiece_add_mul_period {d : ℕ} (hd : 0 < d) (n j : ℕ) :
    charPiece χ d (n + j * (d * q)) = charPiece χ d n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← add_assoc, charPiece_add_period χ hd, ih]

-- Reduction modulo a multiple `Q` of `d q` does not change `charPiece χ d`.
omit [NeZero q] in
private lemma charPiece_mod {d Q : ℕ} (hd : 0 < d) (hQ : d * q ∣ Q) (n : ℕ) :
    charPiece χ d (n % Q) = charPiece χ d n := by
  obtain ⟨c, hc⟩ := hQ
  conv_rhs => rw [← Nat.mod_add_div n Q]
  rw [hc, show d * q * c * (n / (d * q * c)) = (c * (n / (d * q * c))) * (d * q) by ring,
    charPiece_add_mul_period χ hd]

-- Summing `charPiece χ d` over `p` steps of `d q / p` gives `0`, for primitive `χ`.
private lemma charPiece_shift_sum (hχ : χ.IsPrimitive) {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) {d : ℕ}
    (hd : 0 < d) (n : ℕ) :
    ∑ t ∈ range p, charPiece χ d (n + t * (d * (q / p))) = 0 := by
  classical
  unfold charPiece
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    have he (t : ℕ) : d * m + t * (d * (q / p)) = d * (m + t * (q / p)) := by ring
    simp only [he, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd]
    exact primitive_shift_sum hχ hp hpq m
  · have hn (t : ℕ) : ¬ d ∣ n + t * (d * (q / p)) := fun h' =>
      h ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right d _) t)).mp h')
    simp [hn]

variable {Q : ℕ} [NeZero Q]

/- `charPiece χ d` read on `ZMod Q`. -/
noncomputable def pieceOn (d : ℕ) (a : ZMod Q) : ℂ := charPiece χ d a.val

omit [NeZero q] in
private lemma pieceOn_add_natCast {d : ℕ} (hd : 0 < d) (hQ : d * q ∣ Q) (a : ZMod Q) (m : ℕ) :
    pieceOn χ d (a + (m : ZMod Q)) = charPiece χ d (a.val + m) := by
  unfold pieceOn
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, charPiece_mod χ hd hQ]

-- The transform of a shifted piece.
omit [NeZero q] in
private lemma dft_piece_shift (d : ℕ) (c : ZMod Q) (ψ : AddChar (ZMod Q) ℂ) :
    dftFun (fun a => pieceOn χ d (a + c)) ψ = ψ (-c) * dftFun (pieceOn χ d) ψ := by
  simpa only [sub_neg_eq_add] using dftFun_translate (pieceOn χ d) (-c) ψ

-- Frequencies without `d q` in their kernel do not see `charPiece χ d`.
omit [NeZero q] in
private lemma dft_piece_of_period {d : ℕ} (hd : 0 < d) (hQ : d * q ∣ Q) {ψ : AddChar (ZMod Q) ℂ}
    (hψ : ψ ((d * q : ℕ) : ZMod Q) ≠ 1) : dftFun (pieceOn χ d) ψ = 0 := by
  have he : (fun a : ZMod Q => pieceOn χ d (a + ((d * q : ℕ) : ZMod Q))) = pieceOn χ d := by
    funext a
    rw [pieceOn_add_natCast χ hd hQ, charPiece_add_period χ hd, pieceOn]
  have hs := dft_piece_shift χ d ((d * q : ℕ) : ZMod Q) ψ
  rw [he, AddChar.map_neg_eq_inv] at hs
  by_contra h
  exact hψ (inv_eq_one.mp (mul_right_cancel₀ h ((one_mul _).trans hs)).symm)

-- Frequencies with `d (q / p)` in their kernel do not see `charPiece χ d`, for primitive `χ`.
private lemma dft_piece_of_sub (hχ : χ.IsPrimitive) {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) {d : ℕ}
    (hd : 0 < d) (hQ : d * q ∣ Q) {ψ : AddChar (ZMod Q) ℂ}
    (hψ : ψ ((d * (q / p) : ℕ) : ZMod Q) = 1) : dftFun (pieceOn χ d) ψ = 0 := by
  have hshift (t : ℕ) : dftFun (fun a => pieceOn χ d (a + ((t * (d * (q / p)) : ℕ) : ZMod Q))) ψ =
      dftFun (pieceOn χ d) ψ := by
    rw [dft_piece_shift, AddChar.map_neg_eq_inv, Nat.cast_mul t, ← nsmul_eq_mul,
      AddChar.map_nsmul_eq_pow, hψ, one_pow, inv_one, one_mul]
  have hsum : ∑ t ∈ range p,
      dftFun (fun a => pieceOn χ d (a + ((t * (d * (q / p)) : ℕ) : ZMod Q))) ψ = 0 := by
    simp only [dftFun]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp only [← mul_sum, pieceOn_add_natCast χ hd hQ, charPiece_shift_sum χ hχ hp hpq hd, mul_zero]
  simp only [hshift, sum_const, card_range, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

-- Distinct pieces have disjoint Fourier supports.
private lemma dft_piece_disjoint (hχ : χ.IsPrimitive) {k : ℕ} (hk : 1 ≤ k) (hQ : Q = q ^ k)
    {d₁ d₂ : ℕ} (h₁ : d₁ ∣ q ^ (k - 1)) (h₂ : d₂ ∣ q ^ (k - 1)) (hne : d₁ ≠ d₂)
    (ψ : AddChar (ZMod Q) ℂ) : dftFun (pieceOn χ d₁) ψ * dftFun (pieceOn χ d₂) ψ = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hpow : q ^ (k - 1) ≠ 0 := pow_ne_zero _ hq.ne'
  have hdiv (d : ℕ) (hd : d ∣ q ^ (k - 1)) : d * q ∣ Q := by
    rw [hQ, show k = (k - 1) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul_right hd q
  have hpos (d : ℕ) (hd : d ∣ q ^ (k - 1)) : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  by_contra hprod
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hprod
  have hper (d : ℕ) (hd : d ∣ q ^ (k - 1)) (hc : dftFun (pieceOn χ d) ψ ≠ 0) :
      ψ ((d * q : ℕ) : ZMod Q) = 1 := by
    by_contra h
    exact hc (dft_piece_of_period χ (hpos d hd) (hdiv d hd) h)
  have hsub (d : ℕ) (hd : d ∣ q ^ (k - 1)) (hc : dftFun (pieceOn χ d) ψ ≠ 0) {p : ℕ}
      (hp : p.Prime) (hpq : p ∣ q) : ψ ((d * (q / p) : ℕ) : ZMod Q) ≠ 1 := fun h =>
    hc (dft_piece_of_sub χ hχ hp hpq (hpos d hd) (hdiv d hd) h)
  -- a proper divisor of `d q` in the kernel of `ψ` contradicts `hsub`
  have hkey (d : ℕ) (hd : d ∣ q ^ (k - 1)) (hc : dftFun (pieceOn χ d) ψ ≠ 0) {g : ℕ}
      (hg : g ∣ d * q) (hgne : g ≠ d * q) (hψg : ψ (g : ZMod Q) = 1) : False := by
    obtain ⟨c, hc'⟩ := hg
    have hc1 : c ≠ 1 := by rintro rfl; exact hgne (by rw [hc', mul_one])
    obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc1
    have hpdq : p ∣ d * q := hc' ▸ dvd_mul_of_dvd_right hpc g
    have hpq : p ∣ q := by
      rcases (Nat.Prime.dvd_mul hp).mp hpdq with h | h
      · exact hp.dvd_of_dvd_pow (h.trans hd)
      · exact h
    obtain ⟨r, hr⟩ := hpc
    have heq : d * (q / p) = g * r := by
      have h1 : d * q = g * r * p := by rw [hc', hr]; ring
      rw [← Nat.mul_div_assoc d hpq, h1, Nat.mul_div_cancel _ hp.pos]
    apply hsub d hd hc hp hpq
    rw [heq, Nat.cast_mul, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hψg, one_pow]
  set g := Nat.gcd (d₁ * q) (d₂ * q) with hg
  have hψg : ψ (g : ZMod Q) = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab (d₁ * q) (d₂ * q)
    have hcast : (g : ZMod Q) = ((d₁ * q).gcdA (d₂ * q)) • ((d₁ * q : ℕ) : ZMod Q) +
        ((d₁ * q).gcdB (d₂ * q)) • ((d₂ * q : ℕ) : ZMod Q) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      have := congrArg (fun z : ℤ => (z : ZMod Q)) hbez
      push_cast at this
      rw [hg]
      push_cast
      rw [this]
      ring
    rw [hcast, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow,
      hper d₁ h₁ ha, hper d₂ h₂ hb, one_zpow, one_zpow, one_mul]
  by_cases hg1 : g = d₁ * q
  · have hg2 : g ≠ d₂ * q := by
      intro h
      apply hne
      have : d₁ * q = d₂ * q := hg1.symm.trans h
      exact Nat.eq_of_mul_eq_mul_right hq this
    exact hkey d₂ h₂ hb (Nat.gcd_dvd_right _ _) hg2 hψg
  · exact hkey d₁ h₁ ha (Nat.gcd_dvd_left _ _) hg1 hψg

-- Shifted copies of distinct pieces are orthogonal on `ZMod (q ^ k)`.
private lemma piece_orthogonal (hχ : χ.IsPrimitive) {k : ℕ} (hk : 1 ≤ k) (hQ : Q = q ^ k)
    {d₁ d₂ : ℕ} (h₁ : d₁ ∣ q ^ (k - 1)) (h₂ : d₂ ∣ q ^ (k - 1)) (hne : d₁ ≠ d₂) (m₁ m₂ : ℕ) :
    ∑ a : ZMod Q, pieceOn χ d₁ (a + (m₁ : ZMod Q)) *
      starRingEnd ℂ (pieceOn χ d₂ (a + (m₂ : ZMod Q))) = 0 := by
  have h := dft_plancherel (fun a => pieceOn χ d₂ (a + (m₂ : ZMod Q)))
    fun a => pieceOn χ d₁ (a + (m₁ : ZMod Q))
  rw [sum_eq_zero (s := univ) (f := fun ψ => star (dftFun _ ψ) * dftFun _ ψ) fun ψ _ => ?_,
    mul_zero] at h
  · rw [← h]
    exact sum_congr rfl fun a _ => mul_comm _ _
  · rw [dft_piece_shift, dft_piece_shift]
    rcases mul_eq_zero.mp (dft_piece_disjoint χ hχ hk hQ h₁ h₂ hne ψ) with h0 | h0 <;> simp [h0]

end Spectral

section Counting

-- Summing a function of `x / e` over `x < L e` counts each value `e` times.
private lemma sum_range_mul_div (f : ℕ → ℝ) {e : ℕ} (he : 0 < e) (L : ℕ) :
    ∑ x ∈ range (L * e), f (x / e) = e * ∑ j ∈ range L, f j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have h (x : ℕ) (hx : x ∈ range e) : f ((L * e + x) / e) = f L := by
      rw [show L * e + x = x + e * L by ring, Nat.add_mul_div_left _ _ he,
        Nat.div_eq_of_lt (mem_range.mp hx), zero_add]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]

-- Among `M q` consecutive integers from `0`, exactly `M` are multiples of `q`.
private lemma count_multiples {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ j ∈ range (M * q), (if j % q = 0 then (1 : ℝ) else 0) = M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have h (x : ℕ) (hx : x ∈ range q) : (if (M * q + x) % q = 0 then (1 : ℝ) else 0) =
        if x = 0 then 1 else 0 := by
      rw [show M * q + x = x + q * M by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (mem_range.mp hx)]
    rw [sum_congr rfl h, sum_ite_eq' (range q) 0, ite_eq_left (mem_range.mpr hq)]
    push_cast
    ring

end Counting

section Variance

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

-- An interval of length `e` after `N` contains exactly one multiple of `e`.
omit [NeZero q] in
private lemma sum_charPiece_interval {e : ℕ} (he : 0 < e) (N : ℕ) :
    ∑ n ∈ Ioc N (N + e), charPiece χ e n = χ (((N / e + 1 : ℕ) : ZMod q)) := by
  classical
  unfold charPiece
  rw [← sum_filter]
  have hfilter : (Ioc N (N + e)).filter (fun n => e ∣ n) = {e * (N / e + 1)} := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      have hlo : N / e < j := by
        rw [Nat.div_lt_iff_lt_mul he]
        linarith [mul_comm e j]
      have hhi : j ≤ N / e + 1 := by
        by_contra h
        push Not at h
        have : e * (N / e + 2) ≤ e * j := Nat.mul_le_mul_left e (by omega)
        have hmod := Nat.lt_mul_div_succ N he
        nlinarith
      rw [show j = N / e + 1 by omega]
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.lt_mul_div_succ N he
      · have := Nat.mul_div_le N e
        nlinarith [mul_comm e (N / e)]
  rw [hfilter, sum_singleton, Nat.mul_div_cancel_left _ he]

variable {Q : ℕ} [NeZero Q]

-- The one-term block sums are large in mean square: at least `Q / q`.
private lemma short_block_mean {e : ℕ} (he : 0 < e) (hQ : e * q ∣ Q) (H' : ℕ) :
    (Q / q : ℝ) ≤ ∑ a : ZMod Q, ‖∑ m ∈ Ioc H' (H' + e), pieceOn χ e (a + (m : ZMod Q))‖ ^ 2 := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hval (a : ZMod Q) : (∑ m ∈ Ioc H' (H' + e), pieceOn χ e (a + (m : ZMod Q))) =
      χ ((((a.val + H') / e + 1 : ℕ)) : ZMod q) := by
    rw [← sum_charPiece_interval χ he (a.val + H')]
    have h : (Ioc (a.val + H') (a.val + H' + e)) =
        (Ioc H' (H' + e)).map (addLeftEmbedding a.val) := by
      ext n
      simp only [mem_Ioc, mem_map, addLeftEmbedding_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨n - a.val, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [h, sum_map]
    exact sum_congr rfl fun m _ => pieceOn_add_natCast χ he hQ a m
  have hlow (a : ZMod Q) : (if ((a.val + H') / e) % q = 0 then (1 : ℝ) else 0) ≤
      ‖∑ m ∈ Ioc H' (H' + e), pieceOn χ e (a + (m : ZMod Q))‖ ^ 2 := by
    rw [hval]
    split
    · rename_i h
      have h1 : (((a.val + H') / e + 1 : ℕ) : ZMod q) = 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_eq_right, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero h
      rw [h1, map_one, norm_one, one_pow]
    · positivity
  refine le_trans ?_ (sum_le_sum fun a _ => hlow a)
  -- shift `a` by `H'` and count
  obtain ⟨M, hM⟩ := hQ
  have hcount : ∑ a : ZMod Q, (if ((a.val + H') / e) % q = 0 then (1 : ℝ) else 0) =
      ∑ a : ZMod Q, (if (a.val / e) % q = 0 then (1 : ℝ) else 0) := by
    have hcompat (y : ℕ) : ((y % Q) / e) % q = (y / e) % q := by
      rw [hM, show e * q * M = e * (q * M) by ring, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    have h := Equiv.sum_comp (Equiv.addRight ((H' : ℕ) : ZMod Q))
      (fun a : ZMod Q => if (a.val / e) % q = 0 then (1 : ℝ) else 0)
    rw [← h]
    refine sum_congr rfl fun a _ => ?_
    simp only [Equiv.coe_addRight, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, hcompat]
  rw [hcount]
  have hrange : ∑ a : ZMod Q, (if (a.val / e) % q = 0 then (1 : ℝ) else 0) =
      ∑ x ∈ range Q, (if (x / e) % q = 0 then (1 : ℝ) else 0) := by
    refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr (ZMod.val_lt a))
      (fun a _ b _ h => ZMod.val_injective Q h)
      (fun x hx => ⟨(x : ZMod Q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hx)⟩)
      (fun _ _ => rfl)
  rw [hrange, hM, show e * q * M = (M * q) * e by ring,
    sum_range_mul_div (fun j => if j % q = 0 then (1 : ℝ) else 0) he, count_multiples hq]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show ((M * q * e : ℕ) : ℝ) / q = e * M by push_cast; field_simp]

end Variance

-- An orthogonal family with unimodular coefficients: the square mean of the combination is the sum
-- of the square means.
private lemma orth_expand {Q : ℕ} [NeZero Q] (D : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ d, ‖c d‖ = 1)
    (G : ℕ → ZMod Q → ℂ)
    (horth : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ∑ a, G d₁ a * starRingEnd ℂ (G d₂ a) = 0) :
    ∑ a, ‖∑ d ∈ D, c d * G d a‖ ^ 2 = ∑ d ∈ D, ∑ a, ‖G d a‖ ^ 2 := by
  classical
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : (∑ a, ((‖∑ d ∈ D, c d * G d a‖ ^ 2 : ℝ) : ℂ)) =
      ∑ d ∈ D, ∑ a, ((‖G d a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hsq, map_sum, map_mul, sum_mul_sum]
    rw [sum_comm]
    calc (∑ d ∈ D, ∑ a, ∑ d' ∈ D, c d * G d a * (starRingEnd ℂ (c d') * starRingEnd ℂ (G d' a)))
        = ∑ d ∈ D, ∑ d' ∈ D, c d * starRingEnd ℂ (c d') *
            ∑ a, G d a * starRingEnd ℂ (G d' a) := by
          refine sum_congr rfl fun d _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun d' _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ = ∑ d ∈ D, c d * starRingEnd ℂ (c d) * ∑ a, G d a * starRingEnd ℂ (G d a) := by
          refine sum_congr rfl fun d hd => ?_
          rw [← add_sum_erase _ _ hd]
          have hz : ∑ x ∈ D.erase d, c d * starRingEnd ℂ (c x) *
              ∑ a, G d a * starRingEnd ℂ (G x a) = 0 := sum_eq_zero fun d' hd' => by
            rw [horth d hd d' (mem_of_mem_erase hd') (ne_of_mem_erase hd').symm, mul_zero]
          rw [hz, add_zero]
      _ = _ := by
          refine sum_congr rfl fun d _ => ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one,
            one_mul]
  exact_mod_cast key

section Final

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Q : ℕ} [NeZero Q]

/- For `q ≥ 2` and `k ≥ 1`, the mean square of the short sums of a combination of character pieces
with coefficients of modulus `1` is at least proportional to the number of `i < k` with
`2 q ^ i ≤ H`. -/
theorem characterLike_variance (hχ : χ.IsPrimitive) (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (hQ : Q = q ^ k) (c : ℕ → ℂ) (hc : ∀ d, ‖c d‖ = 1) (H : ℕ) :
    (((range k).filter fun i => 2 * q ^ i ≤ H).card : ℝ) * ((H / 2 : ℕ) : ℝ) * (Q / q : ℝ) ≤
      4 * ∑ H' ∈ Ioc H (2 * H), ∑ a : ZMod Q,
        ‖∑ m ∈ Icc 1 H', ∑ d ∈ (q ^ (k - 1)).divisors,
          c d * pieceOn χ d (a + (m : ZMod Q))‖ ^ 2 := by
  classical
  set D := (q ^ (k - 1)).divisors with hD
  set I := (range k).filter fun i => 2 * q ^ i ≤ H with hI
  let G (d H' : ℕ) (a : ZMod Q) : ℂ := ∑ m ∈ Icc 1 H', pieceOn χ d (a + (m : ZMod Q))
  have hqpos : 0 < q := by omega
  have hmemD {d : ℕ} (hd : d ∈ D) : d ∣ q ^ (k - 1) := Nat.dvd_of_mem_divisors hd
  -- orthogonality of the blocks of distinct pieces
  have horth (H' : ℕ) : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      ∑ a, G d₁ H' a * starRingEnd ℂ (G d₂ H' a) = 0 := by
    intro d₁ h₁ d₂ h₂ hne
    simp only [G, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun m₁ _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun m₂ _ =>
      piece_orthogonal χ hχ hk hQ (hmemD h₁) (hmemD h₂) hne m₁ m₂
  have hexpand (H' : ℕ) : ∑ a : ZMod Q, ‖∑ m ∈ Icc 1 H', ∑ d ∈ D,
      c d * pieceOn χ d (a + (m : ZMod Q))‖ ^ 2 = ∑ d ∈ D, ∑ a, ‖G d H' a‖ ^ 2 := by
    rw [← orth_expand D c hc (G · H') (horth H')]
    refine sum_congr rfl fun a _ => ?_
    simp only [G, mul_sum]
    rw [sum_comm]
  -- restrict to the pieces `d = q ^ i`, `i ∈ I`
  have hsub (H' : ℕ) : ∑ i ∈ I, ∑ a, ‖G (q ^ i) H' a‖ ^ 2 ≤ ∑ d ∈ D, ∑ a, ‖G d H' a‖ ^ 2 := by
    have hinj : Set.InjOn (fun i => q ^ i) I := fun i _ j _ h =>
      Nat.pow_right_injective hq h
    rw [← sum_image (f := fun d => ∑ a, ‖G d H' a‖ ^ 2) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have hik : i < k := mem_range.mp (mem_filter.mp hi).1
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow q (by omega), pow_ne_zero _ (by omega)⟩
  -- each piece `q ^ i` with `2 q ^ i ≤ H` contributes
  have hpiece (i : ℕ) (hi : i ∈ I) : ((H / 2 : ℕ) : ℝ) * (Q / q : ℝ) ≤
      4 * ∑ H' ∈ Ioc H (2 * H), ∑ a, ‖G (q ^ i) H' a‖ ^ 2 := by
    obtain ⟨hik, h2⟩ := mem_filter.mp hi
    have hik' : i < k := mem_range.mp hik
    set e := q ^ i with he_def
    have he : 0 < e := pow_pos hqpos i
    have heQ : e * q ∣ Q := by
      rw [hQ, he_def, ← pow_succ]
      exact pow_dvd_pow q (by omega)
    set S := ∑ H' ∈ Ioc H (2 * H), ∑ a, ‖G e H' a‖ ^ 2 with hS
    have hdiff (H' : ℕ) (a : ZMod Q) : G e (H' + e) a - G e H' a =
        ∑ m ∈ Ioc H' (H' + e), pieceOn χ e (a + (m : ZMod Q)) := by
      have h := sum_Ioc_consecutive (fun m : ℕ => pieceOn χ e (a + (m : ZMod Q)))
        (Nat.zero_le H') (Nat.le_add_right H' e)
      simp only [G]
      rw [show Icc 1 (H' + e) = Ioc 0 (H' + e) from Icc_add_one_left_eq_Ioc 0 _,
        show Icc 1 H' = Ioc 0 H' from Icc_add_one_left_eq_Ioc 0 _, ← h, add_sub_cancel_left]
    have hstep (H' : ℕ) : (Q / q : ℝ) ≤
        2 * ∑ a, ‖G e (H' + e) a‖ ^ 2 + 2 * ∑ a, ‖G e H' a‖ ^ 2 := by
      refine (short_block_mean χ he heQ H').trans ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [← hdiff]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (G e (H' + e) a) (G e H' a)) 2
      nlinarith [sq_nonneg (‖G e (H' + e) a‖ - ‖G e H' a‖)]
    set J := Ioc H (H + H / 2) with hJ
    have hJcard : (J.card : ℝ) = (H / 2 : ℕ) := by
      rw [hJ, Nat.card_Ioc, Nat.add_sub_cancel_left]
    have hsum := sum_le_sum fun H' (_ : H' ∈ J) => hstep H'
    rw [sum_const, nsmul_eq_mul, hJcard, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have hA : ∑ H' ∈ J, ∑ a, ‖G e (H' + e) a‖ ^ 2 ≤ S := by
      have h := sum_map J (addRightEmbedding e) (fun H'' => ∑ a, ‖G e H'' a‖ ^ 2)
      simp only [addRightEmbedding_apply] at h
      rw [← h]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      have := mem_Ioc.mp hy
      simp only [addRightEmbedding_apply, mem_Ioc]
      omega
    have hB : ∑ H' ∈ J, ∑ a, ‖G e H' a‖ ^ 2 ≤ S := by
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
      have := mem_Ioc.mp hx
      exact mem_Ioc.mpr ⟨this.1, by omega⟩
    linarith
  -- assemble
  calc ((I.card : ℝ) * ((H / 2 : ℕ) : ℝ) * (Q / q : ℝ))
      = ∑ i ∈ I, ((H / 2 : ℕ) : ℝ) * (Q / q : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ i ∈ I, 4 * ∑ H' ∈ Ioc H (2 * H), ∑ a, ‖G (q ^ i) H' a‖ ^ 2 := sum_le_sum hpiece
    _ = 4 * ∑ H' ∈ Ioc H (2 * H), ∑ i ∈ I, ∑ a, ‖G (q ^ i) H' a‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ 4 * ∑ H' ∈ Ioc H (2 * H), ∑ d ∈ D, ∑ a, ‖G d H' a‖ ^ 2 := by
        gcongr with H' _
        exact hsub H'
    _ = _ := by
        congr 1
        exact sum_congr rfl fun H' _ => (hexpand H').symm

end Final

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
