/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Generalized Singleton bounds for list decoding

This module proves the generalized Singleton bounds for list decoding (Shangguan and Tamo,
STOC 2020, Theorem 1.2) for a positive list size $L$:

* For any code $C \subseteq \alpha^n$ over a finite alphabet of size $q$ that is
  $(e, L)$-list-decodable with $a = \lfloor (L + 1) e / L \rfloor \le n$,
  $|C| \le L \cdot q^{n - a}$.
* For any linear code $C \le F^n$ over a finite field $F$ with $|F| > L$ satisfying the same
  hypotheses, $\dim_F C \le n - a$.
* Asymptotically, for $q \ge 2$ and relative radius $0 \le \rho \le 1$, any family of nonempty
  $(\lfloor \rho n \rfloor, L)$-list-decodable codes satisfies
  $\rho \le \frac{L}{L + 1}\left(1 - \frac{\log_q |C_n|}{n}\right) + \delta$
  eventually for every $\delta > 0$.

## References

* C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed–Solomon codes beyond the
  Johnson radius*, STOC 2020, Theorem 1.2, <https://arxiv.org/abs/1911.01502>.
-/

public section

open Cslib.CodingTheory Filter

namespace MathlibExt.Combinatorics.Coding.ListDecoding

universe u

section Helpers

/-- Integer arithmetic for the coordinate-partition step: if $a = \lfloor (L + 1) e / L \rfloor$
with $L > 0$, then $a - \lfloor a / (L + 1) \rfloor \le e$. -/
private lemma sub_div_succ_le {L e : ℕ} (_hL : 0 < L) :
    let a := (L + 1) * e / L
    a - a / (L + 1) ≤ e := by
  intro a
  have hLa : L * a ≤ (L + 1) * e := Nat.mul_div_le ((L + 1) * e) L
  set q := a / (L + 1)
  set r := a % (L + 1)
  have ha : (L + 1) * q + r = a := Nat.div_add_mod a (L + 1)
  have hr : r ≤ L := Nat.le_of_lt_succ (Nat.mod_lt a (Nat.succ_pos L))
  have ha' : L * q + q + r = a := by linarith
  have hmul : (L + 1) * (a - q) < (L + 1) * (e + 1) := by
    have h1 : a - q = L * q + r := by omega
    rw [h1]
    nlinarith
  have hlt : a - q < e + 1 := Nat.lt_of_mul_lt_mul_left hmul
  omega

/-- Finite-code generalized Singleton bound:
$|C| \le L \cdot q^{n - \lfloor (L + 1) e / L \rfloor}$. -/
private lemma generalizedSingletonBound_finite {L : ℕ} (hL : 0 < L)
    (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] (n e : ℕ)
    (C : Finset (Fin n → α)) (hld : IsListDecodable C e L) (ha_le : (L + 1) * e / L ≤ n) :
    C.card ≤ L * Fintype.card α ^ (n - (L + 1) * e / L) := by
  set a := (L + 1) * e / L
  set m := n - a
  by_contra hlt
  push Not at hlt
  -- Project onto the last `m = n - a` coordinates.
  let π : (Fin n → α) → (Fin m → α) := fun c i ↦ c ⟨a + i.val, by omega⟩
  have hcard_cod : (Finset.univ : Finset (Fin m → α)).card = Fintype.card α ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hpigeon : (Finset.univ : Finset (Fin m → α)).card * L < C.card := by
    rw [hcard_cod, mul_comm]; exact hlt
  have hexists : ∃ u : Fin m → α, L < (C.filter (fun c ↦ π c = u)).card := by
    by_contra hall
    push Not at hall
    have hsum : C.card = ∑ u : Fin m → α, (C.filter (fun c ↦ π c = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    have hle : ∑ u : Fin m → α, (C.filter (fun c ↦ π c = u)).card ≤
        (Finset.univ : Finset (Fin m → α)).card * L := by
      calc ∑ u : Fin m → α, (C.filter (fun c ↦ π c = u)).card
          ≤ ∑ _u : Fin m → α, L := Finset.sum_le_sum fun u _ ↦ hall u
        _ = (Finset.univ : Finset (Fin m → α)).card * L := by rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨u, hu⟩ := hexists
  set S := C.filter (fun c ↦ π c = u)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hu)
  let eT : T ≃ Fin (L + 1) := T.equivFinOfCardEq hTcard
  let f : Fin (L + 1) → (Fin n → α) := fun r ↦ (eT.symm r).1
  have hf_mem : ∀ r, f r ∈ S := fun r ↦ hTS (eT.symm r).2
  have hf_pi : ∀ r, π (f r) = u := fun r ↦ (Finset.mem_filter.mp (hf_mem r)).2
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦
    eT.symm.injective (Subtype.ext h)
  -- Construct the center word `y` by cycling through `f 0, ..., f L` on the first `a` coordinates.
  let y : Fin n → α := fun j ↦
    if _ : j.val < a then f ⟨j.val % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩ j
    else f ⟨0, Nat.succ_pos L⟩ j
  have hdist : ∀ r : Fin (L + 1), hammingDist y (f r) ≤ e := by
    intro r
    set A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < a
    set B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      j.val < a ∧ j.val % (L + 1) = r.val
    have hBA : B ⊆ A := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    have hA_card : A.card = a := by
      have hbij : A.card = (Finset.univ : Finset (Fin a)).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin a → ℕ) h))
          (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hB_card : a / (L + 1) ≤ B.card := by
      let g : Fin (a / (L + 1)) → Fin n := fun k ↦
        ⟨k.val * (L + 1) + r.val, by
          have hk : (k.val + 1) * (L + 1) ≤ a := by
            have := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt k.2)
            exact this.trans (Nat.div_mul_le_self a (L + 1))
          have hr : r.val < L + 1 := r.2
          nlinarith⟩
      have hg_mem : ∀ k, g k ∈ B := by
        intro k
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hk : (k.val + 1) * (L + 1) ≤ a :=
            (Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt k.2)).trans
              (Nat.div_mul_le_self a (L + 1))
          have hr : r.val < L + 1 := r.2
          dsimp [g]; nlinarith
        · dsimp [g]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ h
        have hv : k₁.val * (L + 1) + r.val = k₂.val * (L + 1) + r.val := congr_arg Fin.val h
        have hm : k₁.val * (L + 1) = k₂.val * (L + 1) := Nat.add_right_cancel hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos L) hm)
      calc a / (L + 1) = (Finset.univ.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ ↦ hg_mem k)
    have hsub : (Finset.univ.filter fun j : Fin n ↦ y j ≠ f r j) ⊆ A \ B := by
      intro j hj
      have hne : y j ≠ f r j := (Finset.mem_filter.mp hj).2
      have hja : j.val < a := by
        by_contra hge
        have hge' : a ≤ j.val := Nat.le_of_not_lt hge
        have hEq : y j = f r j := by
          simp only [y, hge, ↓reduceDIte]
          have h0 := congr_fun (hf_pi ⟨0, Nat.succ_pos L⟩) ⟨j.val - a, by omega⟩
          have hr := congr_fun (hf_pi r) ⟨j.val - a, by omega⟩
          have hj_eq : (⟨a + (j.val - a), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          simpa [π, hj_eq] using h0.trans hr.symm
        exact hne hEq
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja⟩, ?_⟩
      intro hjB
      have hmod : j.val % (L + 1) = r.val := (Finset.mem_filter.mp hjB).2.2
      have hEq : y j = f r j := by
        simp only [y, hja, ↓reduceDIte]
        congr 1
        exact Fin.ext hmod
      exact hne hEq
    calc hammingDist y (f r)
        = (Finset.univ.filter fun j : Fin n ↦ y j ≠ f r j).card := rfl
      _ ≤ (A \ B).card := Finset.card_le_card hsub
      _ = A.card - B.card := Finset.card_sdiff_of_subset hBA
      _ ≤ a - a / (L + 1) := by omega
      _ ≤ e := sub_div_succ_le hL
  have hT_sub : T ⊆ C.filter (fun c ↦ hammingDist y c ≤ e) := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hTS hc)).1, ?_⟩
    have hfe : f (eT ⟨c, hc⟩) = c := by simp [f]
    rw [← hfe]
    exact hdist (eT ⟨c, hc⟩)
  have hcard_le : L + 1 ≤ L := by
    calc L + 1 = T.card := hTcard.symm
      _ ≤ (C.filter fun c ↦ hammingDist y c ≤ e).card := Finset.card_le_card hT_sub
      _ ≤ L := hld y
  omega

/-- Linear-code generalized Singleton bound: over a finite field $F$ with $|F| > L$,
$\dim_F C \le n - \lfloor (L + 1) e / L \rfloor$. -/
private lemma generalizedSingletonBound_linear {L : ℕ} (hL : 0 < L)
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] (n e : ℕ)
    (C : LinearCode F (Fin n)) [DecidablePred (· ∈ C)] (hLF : L < Fintype.card F)
    (hld : IsListDecodable (Finset.univ.filter (· ∈ C)) e L)
    (ha_le : (L + 1) * e / L ≤ n) :
    Module.finrank F C ≤ n - (L + 1) * e / L := by
  have hfin := generalizedSingletonBound_finite hL F n e
    (Finset.univ.filter (· ∈ C)) hld ha_le
  have hcardC : (Finset.univ.filter (· ∈ C)).card = Fintype.card F ^ Module.finrank F C := by
    rw [← Fintype.card_subtype (· ∈ C)]
    exact Module.card_eq_pow_finrank (K := F) (V := C)
  rw [hcardC] at hfin
  set q := Fintype.card F
  set m := n - (L + 1) * e / L
  have hq_pos : 0 < q ^ m := Nat.pow_pos (by omega)
  have hlt : q ^ Module.finrank F C < q ^ (m + 1) := by
    calc q ^ Module.finrank F C ≤ L * q ^ m := hfin
      _ < q * q ^ m := Nat.mul_lt_mul_of_pos_right hLF hq_pos
      _ = q ^ (m + 1) := by rw [pow_succ, mul_comm]
  have h1q : 1 < q := by omega
  have hlt_exp : Module.finrank F C < m + 1 := (Nat.pow_lt_pow_iff_right h1q).mp hlt
  omega

/-- Asymptotic generalized Singleton bound. -/
private lemma generalizedSingletonBound_asymptotic {L : ℕ} (hL : 0 < L)
    (α : Type u) [Fintype α] [DecidableEq α] (ρ : ℝ) (C : (n : ℕ) → Finset (Fin n → α))
    (hq : 1 < Fintype.card α) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1)
    (hev : ∀ᶠ n in atTop, (C n).Nonempty ∧ IsListDecodable (C n) ⌊ρ * n⌋₊ L ∧
      (L + 1) * ⌊ρ * n⌋₊ / L ≤ n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ρ ≤ (L : ℝ) / (L + 1) * (1 - Real.logb (Fintype.card α) (C n).card / n) + δ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hq_real : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hq
  let K : ℝ := max 0 ((L : ℝ) / ((L : ℝ) + 1) * Real.logb (Fintype.card α) L +
    (2 * (L : ℝ) + 1) / ((L : ℝ) + 1))
  have hK_nn : 0 ≤ K := le_max_left _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / δ)
  filter_upwards [hev, eventually_ge_atTop (max N₀ 1)] with n ⟨hne, hld, ha_le⟩ hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnN : K / δ < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hfin := generalizedSingletonBound_finite hL α n ⌊ρ * n⌋₊ (C n) hld ha_le
  set a := (L + 1) * ⌊ρ * n⌋₊ / L
  have hC_pos : (0 : ℝ) < ((C n).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hfin_r : ((C n).card : ℝ) ≤ (L : ℝ) * (Fintype.card α : ℝ) ^ (n - a) := by
    exact_mod_cast hfin
  have hlog : Real.logb (Fintype.card α) (C n).card ≤
      Real.logb (Fintype.card α) L + ((n - a : ℕ) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le hq_real hC_pos hfin_r
    rw [Real.logb_mul hL_pos.ne' (pow_pos (by linarith) _).ne',
      Real.logb_pow, Real.logb_self_eq_one hq_real, mul_one] at h1
    exact h1
  have hna_cast : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
  rw [hna_cast] at hlog
  -- Lower bound on `a = ⌊(L + 1) * ⌊ρ * n⌋₊ / L⌋`.
  have hfloor : ρ * (n : ℝ) - 1 ≤ (⌊ρ * (n : ℝ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * (n : ℝ))
    linarith
  have hdiv : ((L + 1 : ℕ) * ⌊ρ * (n : ℝ)⌋₊ : ℝ) / (L : ℝ) - 1 ≤ (a : ℝ) := by
    have hnat : (L + 1) * ⌊ρ * (n : ℝ)⌋₊ < L * a + L := by
      have h1 : L * a + (L + 1) * ⌊ρ * (n : ℝ)⌋₊ % L = (L + 1) * ⌊ρ * (n : ℝ)⌋₊ :=
        Nat.div_add_mod ((L + 1) * ⌊ρ * (n : ℝ)⌋₊) L
      have h2 := Nat.mod_lt ((L + 1) * ⌊ρ * (n : ℝ)⌋₊) hL
      omega
    have hreal : ((L + 1 : ℕ) * ⌊ρ * (n : ℝ)⌋₊ : ℝ) < (L : ℝ) * (a : ℝ) + (L : ℝ) := by
      exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ hL_pos]
    linarith
  have ha_lb : ((L : ℝ) + 1) / (L : ℝ) * (ρ * (n : ℝ)) - (2 * (L : ℝ) + 1) / (L : ℝ) ≤ (a : ℝ) := by
    have h1 : ((L : ℝ) + 1) * (ρ * (n : ℝ) - 1) / (L : ℝ) - 1 ≤
        ((L + 1 : ℕ) * ⌊ρ * (n : ℝ)⌋₊ : ℝ) / (L : ℝ) - 1 := by
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hmul : ((L : ℝ) + 1) * (ρ * (n : ℝ) - 1) ≤ ((L : ℝ) + 1) * (⌊ρ * (n : ℝ)⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hfloor hL1_pos.le
      linarith [div_le_div_of_nonneg_right hmul hL_pos.le]
    have h2 : ((L : ℝ) + 1) / (L : ℝ) * (ρ * (n : ℝ)) - (2 * (L : ℝ) + 1) / (L : ℝ) =
        ((L : ℝ) + 1) * (ρ * (n : ℝ) - 1) / (L : ℝ) - 1 := by
      field_simp [hL_pos.ne']
      ring
    linarith
  -- Combine upper and lower bounds on `a`.
  have hcomb : ((L : ℝ) + 1) / (L : ℝ) * (ρ * (n : ℝ)) ≤
      (n : ℝ) - Real.logb (Fintype.card α) (C n).card +
        Real.logb (Fintype.card α) L + (2 * (L : ℝ) + 1) / (L : ℝ) := by
    linarith
  have hdivn : ((L : ℝ) + 1) / (L : ℝ) * ρ ≤
      (1 - Real.logb (Fintype.card α) (C n).card / (n : ℝ)) +
        (Real.logb (Fintype.card α) L + (2 * (L : ℝ) + 1) / (L : ℝ)) / (n : ℝ) := by
    have h := div_le_div_of_nonneg_right hcomb hn_pos.le
    have hlhs : ((L : ℝ) + 1) / (L : ℝ) * (ρ * (n : ℝ)) / (n : ℝ) =
        ((L : ℝ) + 1) / (L : ℝ) * ρ := by
      field_simp [hn_pos.ne']
    have hrhs : ((n : ℝ) - Real.logb (Fintype.card α) (C n).card +
        Real.logb (Fintype.card α) L + (2 * (L : ℝ) + 1) / (L : ℝ)) / (n : ℝ) =
        (1 - Real.logb (Fintype.card α) (C n).card / (n : ℝ)) +
          (Real.logb (Fintype.card α) L + (2 * (L : ℝ) + 1) / (L : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hmulL : ρ ≤ (L : ℝ) / ((L : ℝ) + 1) *
      (1 - Real.logb (Fintype.card α) (C n).card / (n : ℝ)) +
      ((L : ℝ) / ((L : ℝ) + 1) * Real.logb (Fintype.card α) L +
        (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) / (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdivn (div_nonneg hL_pos.le hL1_pos.le)
    have hlhs : (L : ℝ) / ((L : ℝ) + 1) * (((L : ℝ) + 1) / (L : ℝ) * ρ) = ρ := by
      field_simp [hL_pos.ne', hL1_pos.ne']
    have hrhs : (L : ℝ) / ((L : ℝ) + 1) *
        ((1 - Real.logb (Fintype.card α) (C n).card / (n : ℝ)) +
          (Real.logb (Fintype.card α) L + (2 * (L : ℝ) + 1) / (L : ℝ)) / (n : ℝ)) =
        (L : ℝ) / ((L : ℝ) + 1) * (1 - Real.logb (Fintype.card α) (C n).card / (n : ℝ)) +
        ((L : ℝ) / ((L : ℝ) + 1) * Real.logb (Fintype.card α) L +
          (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) / (n : ℝ) := by
      field_simp [hL_pos.ne', hL1_pos.ne', hn_pos.ne']
    linarith
  have herr : ((L : ℝ) / ((L : ℝ) + 1) * Real.logb (Fintype.card α) L +
      (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) / (n : ℝ) ≤ δ := by
    have h1 : ((L : ℝ) / ((L : ℝ) + 1) * Real.logb (Fintype.card α) L +
        (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) / (n : ℝ) ≤ K / (n : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le
    have h2 : K / (n : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn_pos]
      have := (div_lt_iff₀ hδ).mp hnN
      linarith
    exact h1.trans h2
  linarith

end Helpers

/-- **Generalized Singleton bounds for list decoding.** Fix a positive list size `L`.
For the finite bounds let `e` be the integer Hamming radius and put `a = ⌊(L+1)e/L⌋`.

* Over a nonempty finite alphabet of size `q`, if every ball of radius `e` contains at most
  `L` words of a length-`n` code `C` and `a ≤ n`, then `|C| ≤ L·q^(n−a)`.
  At `L = 1`, `a = 2e`, so the bound becomes `|C| ≤ q^(n−2e)`.
* Over a finite field of size `q > L`, a length-`n` linear code with the same list-decoding
  and radius hypotheses has dimension at most `n − a`.
* Fix an alphabet of size `q ≥ 2` and a relative radius `0 ≤ ρ ≤ 1`. Set `eₙ = ⌊ρn⌋`.
  Suppose that for all sufficiently large `n`, the code `Cₙ` is nonempty, every ball of
  radius `eₙ` contains at most `L` of its words, and `⌊(L+1)eₙ/L⌋ ≤ n`. Then for every
  `δ > 0`, all sufficiently large `n` satisfy `ρ ≤ L/(L+1) · (1 − log_q(|Cₙ|)/n) + δ`.

Source: C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed–Solomon codes beyond
the Johnson radius*, Theorem 1.2, <https://arxiv.org/abs/1911.01502>. -/
theorem generalizedSingletonBounds (L : ℕ) (hL : 0 < L) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] (n e : ℕ)
      (C : Finset (Fin n → α)), IsListDecodable C e L → (L + 1) * e / L ≤ n →
      C.card ≤ L * Fintype.card α ^ (n - (L + 1) * e / L)) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] (n e : ℕ)
      (C : LinearCode F (Fin n)) [DecidablePred (· ∈ C)], L < Fintype.card F →
      IsListDecodable (Finset.univ.filter (· ∈ C)) e L → (L + 1) * e / L ≤ n →
      Module.finrank F C ≤ n - (L + 1) * e / L) ∧
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (ρ : ℝ) (C : (n : ℕ) → Finset (Fin n → α)),
      1 < Fintype.card α → 0 ≤ ρ → ρ ≤ 1 →
      (∀ᶠ n in atTop, (C n).Nonempty ∧ IsListDecodable (C n) ⌊ρ * n⌋₊ L ∧
        (L + 1) * ⌊ρ * n⌋₊ / L ≤ n) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ρ ≤ (L : ℝ) / (L + 1) * (1 - Real.logb (Fintype.card α) (C n).card / n) + δ) :=
  ⟨fun α _ _ _ n e C hld ha ↦ generalizedSingletonBound_finite hL α n e C hld ha,
   fun F _ _ _ n e C _ hLF hld ha ↦ generalizedSingletonBound_linear hL F n e C hLF hld ha,
   fun α _ _ ρ C hq hρ0 hρ1 hev δ hδ ↦
     generalizedSingletonBound_asymptotic hL α ρ C hq hρ0 hρ1 hev δ hδ⟩

end MathlibExt.Combinatorics.Coding.ListDecoding
