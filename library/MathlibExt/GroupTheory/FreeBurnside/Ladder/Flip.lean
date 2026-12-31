/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.InverseTurns
import Mathlib.Tactic

/-!
# Flipping one end of a factor of a canonical word

A factor `W` of a canonical word of rank `r - 1` that ends inside a long power of a root `a` of rank
`r` has a partner that arrives at the same line `… a a a …` and follows it in the other direction.
This file constructs the partner and compares it with `W` (compare Lemmas 4.24, 4.25, 4.35 and 4.44
of Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

private theorem wpow_one (a : Word) : wpow a 1 = a := by simp [wpow]

private theorem wpow_zero (a : Word) : wpow a 0 = [] := rfl

/- The formal inverse of an end of a word is a beginning of the formal inverse. -/
theorem invRev_suffix {u v : Word} (h : u <:+ v) : FreeGroup.invRev u <+: FreeGroup.invRev v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨FreeGroup.invRev t, by rw [FreeGroup.invRev_append]⟩

/- The formal inverse of a beginning of a word is an end of the formal inverse. -/
theorem invRev_prefix {u v : Word} (h : u <+: v) : FreeGroup.invRev u <:+ FreeGroup.invRev v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨FreeGroup.invRev t, by rw [FreeGroup.invRev_append]⟩

/- Two words with period `p` that overlap in at least `p` letters have a union with period `p`. -/
private theorem hasPeriod_append_overlap {α : Type*} {x m y : List α} {p : ℕ}
    (h1 : (x ++ m).HasPeriod p)
    (h2 : (m ++ y).HasPeriod p) (hm : p ≤ m.length) : (x ++ m ++ y).HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?] at h1 h2 ⊢
  intro i hi
  have hlen : (x ++ m ++ y).length = x.length + m.length + y.length := by
    simp only [List.length_append]
  rw [hlen] at hi
  have hxm : (x ++ m).length = x.length + m.length := List.length_append
  have hmy : (m ++ y).length = m.length + y.length := List.length_append
  rw [hxm] at h1
  rw [hmy] at h2
  by_cases hc : i + p < x.length + m.length
  · have e := h1 i (by omega)
    have a1 : ((x ++ m) ++ y)[i]? = (x ++ m)[i]? := List.getElem?_append_left (by omega)
    have a2 : ((x ++ m) ++ y)[i + p]? = (x ++ m)[i + p]? := List.getElem?_append_left (by omega)
    rw [a1, a2]; exact e
  · push Not at hc
    have hix : x.length ≤ i := by omega
    have e := h2 (i - x.length) (by omega)
    have a1 : (x ++ (m ++ y))[i]? = (m ++ y)[i - x.length]? := List.getElem?_append_right hix
    have a2 : (x ++ (m ++ y))[i + p]? = (m ++ y)[i + p - x.length]? :=
      List.getElem?_append_right (by omega)
    rw [List.append_assoc, a1, a2, show i + p - x.length = i - x.length + p by omega]
    exact e

/- A word with period `|c|` that ends with `c` is a suffix of a power of `c`. -/
private theorem suffix_wpow_of_hasPeriod {c : Word} (hc : c ≠ []) :
    ∀ (k : ℕ) (W : Word), W.length ≤ k → W.HasPeriod c.length → c <:+ W → ∃ K, W <:+ wpow c K := by
  intro k
  induction k with
  | zero =>
    intro W hW _ hcW
    have := hcW.length_le
    have : c.length = 0 := by omega
    exact absurd (List.length_eq_zero_iff.mp this) hc
  | succ k ih =>
    intro W hW hp hcW
    rcases Nat.lt_or_ge c.length W.length with hlt | hle
    · obtain ⟨a, W', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
        (by omega : 0 < W.length))
      have hcW' : c <:+ W' := by
        refine List.suffix_of_suffix_length_le hcW (List.suffix_cons a W') ?_
        simp only [List.length_cons] at hlt; omega
      have hp' : W'.HasPeriod c.length := hp.infix (List.suffix_cons a W').isInfix
      obtain ⟨K, s, hs⟩ := ih W' (by simp only [List.length_cons] at hW; omega) hp' hcW'
      -- the letter before `W'` in `c ^ (K + 1)`
      have hW'len : c.length ≤ W'.length := hcW'.length_le
      have hcs : c ++ s ++ W' = wpow c (K + 1) := by rw [wpow_succ', ← hs, List.append_assoc]
      have hcs0 : c ++ s ≠ [] := by simp [hc]
      have hc1 : 0 < c.length := List.length_pos_iff.mpr hc
      -- the letter `a` is the last letter of `c s`
      have ha : (a :: W')[0]? = (a :: W')[0 + c.length]? :=
        (List.hasPeriod_iff_getElem?.mp hp) 0 (by simp only [List.length_cons] at hlt ⊢; omega)
      have hper := (List.hasPeriod_iff_getElem?.mp (hasPeriod_flatten_replicate c (K + 1)))
        ((c ++ s).length - 1) (by
          rw [← wpow, ← hcs]; simp only [List.length_append] at hW'len ⊢; omega)
      rw [← wpow, ← hcs] at hper
      have e1 : (c ++ s ++ W')[(c ++ s).length - 1]? = some ((c ++ s).getLast hcs0) := by
        rw [List.getElem?_append_left (by have := List.length_pos_iff.mpr hcs0; omega),
          List.getLast_eq_getElem, List.getElem?_eq_getElem]
      have e2 : (c ++ s ++ W')[(c ++ s).length - 1 + c.length]? = W'[c.length - 1]? := by
        rw [List.getElem?_append_right (by omega)]
        congr 1
        have := List.length_pos_iff.mpr hcs0
        omega
      simp only [List.getElem?_cons_zero, zero_add] at ha
      rw [show c.length = (c.length - 1) + 1 by omega, List.getElem?_cons_succ] at ha
      have hlast : (c ++ s).getLast hcs0 = a := by
        have := e1.symm.trans (hper.trans e2)
        rw [← ha] at this
        exact Option.some_injective _ this
      refine ⟨K + 1, (c ++ s).dropLast, ?_⟩
      rw [← hcs]
      conv_rhs => rw [← List.dropLast_append_getLast hcs0, hlast]
      simp only [List.append_assoc, List.singleton_append]
    · have := hcW.length_le
      have hWc : W = c := (hcW.eq_of_length (by omega)).symm
      exact ⟨1, [], by rw [hWc, wpow_one]; rfl⟩

/-! ### Periodic ends -/

open Classical in
/- The length of the longest suffix of `P` that is a suffix of a power of `a`. -/
noncomputable def lext (a P : Word) : ℕ :=
  Nat.findGreatest (fun k => ∃ N, P.drop (P.length - k) <:+ wpow a N) P.length

/- The length of the longest prefix of `Q` that is a prefix of a power of `a`. -/
noncomputable def rext (a Q : Word) : ℕ := lext (FreeGroup.invRev a) (FreeGroup.invRev Q)

/- The periodic end of a word is not longer than the word. -/
theorem lext_le (a P : Word) : lext a P ≤ P.length := by
  classical exact Nat.findGreatest_le _

/- An end of `P` that is an end of a power of `a` lies in the periodic end. -/
theorem le_lext {a P v : Word} {N : ℕ} (hv : v <:+ P) (hN : v <:+ wpow a N) :
    v.length ≤ lext a P := by
  classical
  refine Nat.le_findGreatest hv.length_le ⟨N, ?_⟩
  rwa [← List.suffix_iff_eq_drop.mp hv]

/- The longest periodic suffix. -/
theorem lext_spec (a P : Word) :
    ∃ P₀ v N, P = P₀ ++ v ∧ v.length = lext a P ∧ v <:+ wpow a N := by
  classical
  obtain ⟨N, hN⟩ := Nat.findGreatest_spec (P := fun k => ∃ N, P.drop (P.length - k) <:+ wpow a N)
    (n := P.length) (m := 0) (Nat.zero_le _) ⟨0, by simp [wpow]⟩
  refine ⟨P.take (P.length - lext a P), P.drop (P.length - lext a P), N,
    (List.take_append_drop _ _).symm, ?_, hN⟩
  rw [List.length_drop]
  have := lext_le a P
  omega

/- An end of `P` inside the periodic end is an end of a power of `a`. -/
theorem suffix_of_length_le_lext {a P v : Word} (hv : v <:+ P) (hle : v.length ≤ lext a P) :
    ∃ N, v <:+ wpow a N := by
  obtain ⟨P₀, w, N, hP, hw, hN⟩ := lext_spec a P
  refine ⟨N, (List.suffix_of_suffix_length_le hv ⟨P₀, hP.symm⟩ (by omega)).trans hN⟩

/- A periodic end shorter than the word does not change when the word is extended to the
left. -/
theorem lext_append {a L W : Word} (h : lext a W < W.length) : lext a (L ++ W) = lext a W := by
  apply le_antisymm
  · obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec a (L ++ W)
    rw [← hv]
    have hvs : v <:+ L ++ W := ⟨P₀, hP.symm⟩
    rcases Nat.lt_or_ge v.length W.length with h1 | h1
    · exact le_lext (List.suffix_of_suffix_length_le hvs (List.suffix_append _ _) h1.le) hN
    · exfalso
      have h2 : W <:+ v := List.suffix_of_suffix_length_le (List.suffix_append _ _) hvs h1
      exact absurd (le_lext (List.suffix_refl W) (h2.trans hN)) (by omega)
  · obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec a W
    rw [← hv]
    exact le_lext (List.IsSuffix.trans ⟨P₀, hP.symm⟩ (List.suffix_append _ _)) hN

/- **Periodic ends merge or stay apart.** If a prefix of `W` of length `ℓ` has period `|c|` and
overlaps the longest `c`-periodic suffix of `W` in at least `|c|` letters, then all of `W` is
`c`-periodic. -/
theorem lext_eq_length_of_overlap {c W : Word} (hc : c ≠ []) {ℓ : ℕ} (hℓ : ℓ ≤ W.length)
    (hper : (W.take ℓ).HasPeriod c.length) (hcl : c.length ≤ lext c W)
    (hov : W.length + c.length ≤ ℓ + lext c W) : lext c W = W.length := by
  refine le_antisymm (lext_le c W) ?_
  obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec c W
  have hcv : c <:+ v := by
    have hN1 : 1 ≤ N := by
      by_contra h; push Not at h
      obtain rfl : N = 0 := by omega
      have := hN.length_le; rw [wpow_zero, List.length_nil] at this
      have := List.length_pos_iff.mpr hc
      omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hN1
    refine List.suffix_of_suffix_length_le ?_ hN (by omega)
    rw [Data.wpow_add, wpow_one]; exact List.suffix_append _ _
  -- `W = X M Y` with `X M = W.take ℓ` and `M Y = v`
  have hP₀ : P₀.length ≤ ℓ := by
    have := congrArg List.length hP; simp only [List.length_append] at this; omega
  have hsplit : W = P₀ ++ (W.take ℓ).drop P₀.length ++ W.drop ℓ := by
    conv_lhs => rw [← List.take_append_drop ℓ W]
    congr 1
    conv_lhs => rw [← List.take_append_drop P₀.length (W.take ℓ)]
    congr 1
    rw [List.take_take, min_eq_left hP₀, hP, List.take_left]
  have hXM : P₀ ++ (W.take ℓ).drop P₀.length = W.take ℓ := by
    conv_rhs => rw [← List.take_append_drop P₀.length (W.take ℓ)]
    congr 1
    rw [List.take_take, min_eq_left hP₀, hP, List.take_left]
  have hMY : (W.take ℓ).drop P₀.length ++ W.drop ℓ = v := by
    refine List.append_cancel_left (as := P₀) ?_
    rw [← List.append_assoc, ← hsplit, hP]
  have hMlen : c.length ≤ ((W.take ℓ).drop P₀.length).length := by
    rw [List.length_drop, List.length_take, min_eq_left hℓ]
    have := congrArg List.length hP; simp only [List.length_append] at this; omega
  have hWper : W.HasPeriod c.length := by
    rw [hsplit]
    refine hasPeriod_append_overlap (by rw [hXM]; exact hper) ?_ hMlen
    rw [hMY]
    exact (hasPeriod_flatten_replicate c N).infix hN.isInfix
  obtain ⟨K, hK⟩ := suffix_wpow_of_hasPeriod hc W.length W le_rfl hWper
    (hcv.trans ⟨P₀, hP.symm⟩)
  exact le_lext (List.suffix_refl W) hK

/- The periodic beginning of a word is not longer than the word. -/
theorem rext_le (a Q : Word) : rext a Q ≤ Q.length := by
  have := lext_le (FreeGroup.invRev a) (FreeGroup.invRev Q)
  rwa [FreeGroup.invRev_length] at this

/- A beginning of `Q` that is a beginning of a power of `a` lies in the periodic beginning. -/
theorem le_rext {a Q v : Word} {N : ℕ} (hv : v <+: Q) (hN : v <+: wpow a N) :
    v.length ≤ rext a Q := by
  have := le_lext (invRev_prefix hv) (N := N) (a := FreeGroup.invRev a) (by
    rw [← Data.invRev_wpow]; exact invRev_prefix hN)
  rwa [FreeGroup.invRev_length] at this

/- The periodic beginning of a word is a beginning of a power of `a`. -/
theorem rext_spec (a Q : Word) :
    ∃ v Q₀ N, Q = v ++ Q₀ ∧ v.length = rext a Q ∧ v <+: wpow a N := by
  obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec (FreeGroup.invRev a) (FreeGroup.invRev Q)
  refine ⟨FreeGroup.invRev v, FreeGroup.invRev P₀, N, ?_, ?_, ?_⟩
  · rw [← FreeGroup.invRev_append, ← hP, FreeGroup.invRev_invRev]
  · rw [FreeGroup.invRev_length]; exact hv
  · have := invRev_suffix hN
    rwa [← Data.invRev_wpow, FreeGroup.invRev_invRev] at this

/- A beginning of `Q` inside the periodic beginning is a beginning of a power of `a`. -/
theorem prefix_of_length_le_rext {a Q v : Word} (hv : v <+: Q) (hle : v.length ≤ rext a Q) :
    ∃ N, v <+: wpow a N := by
  obtain ⟨w, Q₀, N, hP, hw, hN⟩ := rext_spec a Q
  exact ⟨N, (List.prefix_of_prefix_length_le hv ⟨Q₀, hP.symm⟩ (by omega)).trans hN⟩

/- A periodic beginning shorter than the word does not change when the word is extended to the
right. -/
theorem rext_append {a W R : Word} (h : rext a W < W.length) : rext a (W ++ R) = rext a W := by
  unfold rext at h ⊢
  rw [FreeGroup.invRev_append]
  exact lext_append (by rwa [FreeGroup.invRev_length])

/- **Periodic starts are read off a common prefix**: if `X` and `X'` agree on their first `m`
letters and the `d`-periodic start of `X` is shorter than `m`, the two periodic starts are equal. -/
theorem rext_eq_of_take_eq {d X X' : Word} {m : ℕ} (h : X.take m = X'.take m)
    (hlt : rext d X < m) : rext d X' = rext d X := by
  obtain ⟨z, Q₀, N, hz, hzl, hzN⟩ := rext_spec d X
  have hzX : z <+: X := ⟨Q₀, hz.symm⟩
  have hρX := rext_le d X
  -- the periodic start of `X` is a prefix of `X'`
  have hzX' : z <+: X' := by
    have h1 : z <+: X.take m := List.prefix_of_prefix_length_le hzX (List.take_prefix _ _)
      (by rw [List.length_take]; omega)
    rw [h] at h1
    exact h1.trans (List.take_prefix _ _)
  have hge : rext d X ≤ rext d X' := by rw [← hzl]; exact le_rext hzX' hzN
  refine le_antisymm ?_ hge
  by_contra hc
  push Not at hc
  have hρX' := rext_le d X'
  -- `X` is longer than its periodic start
  have h5 : rext d X + 1 ≤ X.length := by
    by_contra h6
    push Not at h6
    have h7 := congrArg List.length h
    rw [List.length_take, List.length_take] at h7
    omega
  -- one more letter of `X'` continues the period, and it is also a letter of `X`
  obtain ⟨z', Q₀', N', hz', hzl', hzN'⟩ := rext_spec d X'
  have h2 : X'.take (rext d X + 1) <+: wpow d N' :=
    (List.prefix_of_prefix_length_le (List.take_prefix _ _) ⟨Q₀', hz'.symm⟩ (by
      rw [List.length_take]; omega)).trans hzN'
  have h3 : X.take (rext d X + 1) = X'.take (rext d X + 1) := by
    have := congrArg (List.take (rext d X + 1)) h
    rwa [List.take_take, List.take_take, min_eq_left (by omega)] at this
  have h4 := le_rext (List.take_prefix (rext d X + 1) X) (h3 ▸ h2)
  rw [List.length_take] at h4
  omega

/- Formal inverses exchange periodic ends and periodic beginnings. -/
theorem rext_invRev (a Q : Word) :
    rext (FreeGroup.invRev a) (FreeGroup.invRev Q) = lext a Q := by
  rw [rext, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]

/- Moving a part of the period from the front of a power to its end. -/
theorem append_wpow_comm (a₁ a₂ : Word) (k : ℕ) :
    a₁ ++ wpow (a₂ ++ a₁) k = wpow (a₁ ++ a₂) k ++ a₁ := by
  induction k with
  | zero => simp [wpow]
  | succ k ih =>
    rw [wpow_succ', wpow_succ', List.append_assoc (a₁ ++ a₂), ← ih]
    simp only [List.append_assoc]

/- A suffix of a power of `c` is `a ^ k a₁` for `c = a₂ a₁` and `a = a₁ a₂`. -/
private theorem exists_form_of_suffix_wpow {c v : Word} (hc : c ≠ []) {N : ℕ}
    (hv : v <:+ wpow c N) : ∃ k a₁ a₂, c = a₂ ++ a₁ ∧ a₂ ≠ [] ∧ v = wpow (a₁ ++ a₂) k ++ a₁ := by
  obtain ⟨c'', j, ⟨c', hc'⟩, rfl⟩ := exists_suffix_wpow hv
  rcases eq_or_ne c' [] with h0 | h0
  · subst h0
    rw [List.nil_append] at hc'
    subst hc'
    exact ⟨j + 1, [], c'', by simp, hc, by simp [wpow_succ']⟩
  · exact ⟨j, c'', c', hc'.symm, h0, by rw [← hc', append_wpow_comm]⟩

namespace Data

variable {D : Data} {n r i : ℕ}

/- Words with a common long power at both ends that are equal modulo the relators of ranks at most
`i` are equal, if both are factors of canonical words of rank `i`. -/
theorem factor_unique (h : D.IH n i) {b c : Word} (hbp : Primitive b)
    (hbnot : ∀ j, 1 ≤ j → j ≤ i → b ∉ D.Root j) (hcp : Primitive c)
    (hcnot : ∀ j, 1 ≤ j → j ≤ i → c ∉ D.Root j) {L R L' R' W W' U U' V V' : Word}
    (hW : L ++ W ++ R ∈ D.Can i) (hW' : L' ++ W' ++ R' ∈ D.Can i) (h1 : W = wpow b τ ++ U)
    (h1' : W' = wpow b τ ++ U') (h2 : W = V ++ wpow c τ) (h2' : W' = V' ++ wpow c τ)
    (heq : D.Equiv n i W W') : W = W' := by
  have e1 : L ++ W' ++ R' ∈ D.Can i := by
    have := h.periodic b L (U ++ R) L' (U' ++ R') hbp hbnot (by
      rw [h1] at hW; simpa only [List.append_assoc] using hW) (by
      rw [h1'] at hW'; simpa only [List.append_assoc] using hW') τ le_rfl
    rw [h1']; simpa only [List.append_assoc] using this
  have e2 : L ++ W' ++ R ∈ D.Can i := by
    have := h.periodic c (L ++ V') R' (L ++ V) R hcp hcnot (by
      rw [h2'] at e1; simpa only [List.append_assoc] using e1) (by
      rw [h2] at hW; simpa only [List.append_assoc] using hW) τ le_rfl
    rw [h2']; simpa only [List.append_assoc] using this
  have e3 : L ++ W ++ R = L ++ W' ++ R := by
    rw [← h.idempotent _ hW, ← h.idempotent _ e2]
    refine (h.equiv_iff _ _).mp ?_
    have := (N_normal i).conj_mem _ heq (FreeGroup.mk L)
    unfold Equiv
    simp only [← FreeGroup.mul_mk]
    convert this using 1
    group
  simpa only [List.append_cancel_left_eq, List.append_cancel_right_eq] using e3

/- The same for prefixes of canonical words with a common long power at the end. -/
theorem prefix_unique (h : D.IH n i) {c : Word} (hcp : Primitive c)
    (hcnot : ∀ j, 1 ≤ j → j ≤ i → c ∉ D.Root j) {R R' W W' V V' : Word}
    (hW : W ++ R ∈ D.Can i) (hW' : W' ++ R' ∈ D.Can i) (h2 : W = V ++ wpow c τ)
    (h2' : W' = V' ++ wpow c τ) (heq : D.Equiv n i W W') : W = W' := by
  have e2 : W' ++ R ∈ D.Can i := by
    have := h.periodic c V' R' V R hcp hcnot (by rwa [h2'] at hW') (by rwa [h2] at hW) τ le_rfl
    rwa [h2']
  have e3 : W ++ R = W' ++ R := by
    rw [← h.idempotent _ hW, ← h.idempotent _ e2]
    refine (h.equiv_iff _ _).mp ?_
    unfold Equiv at heq ⊢
    simp only [← FreeGroup.mul_mk]
    convert heq using 1
    group
  exact List.append_cancel_right e3

/- **Flipping the end of a prefix.** Let `L a ^ k a₁ T` be canonical of rank `r - 1`, where the
power of the root `a = a₁ a₂` of rank `r` cannot be prolonged to the left. Then
`L a ^ k a₁ · (a₂ a₁) ^ (-K)` has the canonical form `Lt D₃ β`, up to what follows on the line:
`L = Lt D₁` and `D₂ β` is the power `(a₂ a ^ (K - k - 1))⁻¹`, for a canonical triangle
`(D₁, D₂, D₃)` of rank `r - 1`. -/
private theorem exists_flip (hb : D.Base) (hr : 2 ≤ r) (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hR : D.RootsOK r) {a a₁ a₂ L T : Word} {k K : ℕ} (ha : a ∈ D.Root r) (ha12 : a = a₁ ++ a₂)
    (hk : τ ≤ k) (hK : k + τ + 1 ≤ K) (hA : L ++ (wpow a k ++ a₁) ++ T ∈ D.Can (r - 1))
    (hmaxL : ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y) :
    ∃ Lt D₁ D₂ D₃ β R, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ L = Lt ++ D₁ ∧
      D₂ ++ β = FreeGroup.invRev (a₂ ++ wpow a (K - k - 1)) ∧ D₂.length < τ * a.length ∧
        Lt ++ D₃ ++ β ++ R ∈ D.Can (r - 1) := by
  have hτ : τ = 15 := rfl
  have h := hih (r - 1) (by omega) le_rfl
  have hap := hR.primitive a ha
  have ha0 : 0 < a.length := List.length_pos_iff.mpr hap.2.1
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hR.disjoint j (by omega)) haj ha
  have hbr := hR.inv a ha
  have hbp : Primitive (FreeGroup.invRev a) := primitive_invRev hap
  have hbnot : ∀ j, 1 ≤ j → j ≤ r - 1 → FreeGroup.invRev a ∉ D.Root j := fun j _ hj hbj =>
    Set.disjoint_left.mp (hR.disjoint j (by omega)) hbj hbr
  have hAk : L ++ wpow a k ++ (a₁ ++ T) ∈ D.Can (r - 1) := by
    simpa only [List.append_assoc] using hA
  have hWL : L ++ wpow a (2 * τ + τ) ++ (a₁ ++ T) ∈ D.Can (r - 1) :=
    mem_Can_wpow h hk (by omega) hap hnot hAk
  have hWm : L ++ wpow a (4 * τ + K) ++ (a₁ ++ T) ∈ D.Can (r - 1) :=
    mem_Can_wpow h hk (by omega) hap hnot hAk
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h (by omega : τ ≤ 2 * τ + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hX
  obtain ⟨Y, hY, hYeq⟩ := exists_can_suffix_wpow hb hih h (by omega : τ ≤ 2 * τ + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hY
  obtain ⟨Lt, D₁, D₂, D₃, R', htri, hLD, hDR, hZ⟩ :=
    can_mul_invRev_wpow hb hr hih hR.disjoint hR.primitive ha le_rfl
      (by omega : 2 * τ + 2 * τ + 1 ≤ 4 * τ + K) hX hXeq hY hYeq hWL hWm hmaxL
  have hDR' : D₂ ++ R' = FreeGroup.invRev (a₂ ++ wpow a (K - k - 1)) ++
      (FreeGroup.invRev (wpow a k ++ a₁) ++ FreeGroup.invRev Y) := by
    rw [hDR, ← FreeGroup.invRev_append, ← FreeGroup.invRev_append]
    refine congrArg FreeGroup.invRev ?_
    have e1 : wpow a (4 * τ + K - 2 * τ - 2 * τ - 1) ++ a = wpow a K := by
      have : K = (4 * τ + K - 2 * τ - 2 * τ - 1) + 1 := by omega
      conv_rhs => rw [this, wpow_add, wpow_one]
    have e2 : wpow a K = wpow a k ++ (a₁ ++ a₂) ++ wpow a (K - k - 1) := by
      rw [← ha12]
      have : K = k + 1 + (K - k - 1) := by omega
      conv_lhs => rw [this, wpow_add, wpow_add, wpow_one]
    rw [List.append_assoc Y, e1, e2]
    simp only [List.append_assoc]
  have hlen : τ * a.length ≤ (FreeGroup.invRev (a₂ ++ wpow a (K - k - 1))).length := by
    rw [FreeGroup.invRev_length, List.length_append, wpow_length]
    have : τ * a.length ≤ (K - k - 1) * a.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpat : FreeGroup.invRev (a₂ ++ wpow a (K - k - 1)) <+:
      wpow (FreeGroup.invRev a) (K - k) := by
    rw [← invRev_wpow]
    refine invRev_suffix ⟨a₁, ?_⟩
    have : K - k = 1 + (K - k - 1) := by omega
    conv_rhs => rw [this, wpow_add, wpow_one]
    conv_rhs => rw [ha12]
    conv_lhs => rw [ha12]
    simp only [List.append_assoc]
  have hD₂len : D₂.length < τ * a.length := by
    by_contra hc
    push Not at hc
    have hblen : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
    refine htri.2.1 _ hbp hbnot ?_
    have h1 : wpow (FreeGroup.invRev a) τ <+: FreeGroup.invRev (a₂ ++ wpow a (K - k - 1)) :=
      List.prefix_of_prefix_length_le (wpow_prefix _ (by omega : τ ≤ K - k)) hpat
        (by rw [wpow_length, hblen]; exact hlen)
    have h2 : wpow (FreeGroup.invRev a) τ <+: D₂ ++ R' := by
      rw [hDR']; exact h1.trans (List.prefix_append _ _)
    exact (List.prefix_of_prefix_length_le h2 (List.prefix_append _ _)
      (by rw [wpow_length, hblen]; exact hc)).isInfix
  obtain ⟨β, hβ⟩ : D₂ <+: FreeGroup.invRev (a₂ ++ wpow a (K - k - 1)) :=
    List.prefix_of_prefix_length_le ⟨R', hDR'⟩ (List.prefix_append _ _) (by omega)
  refine ⟨Lt, D₁, D₂, D₃, β, FreeGroup.invRev (wpow a k ++ a₁) ++ FreeGroup.invRev Y, htri, hLD, hβ,
    hD₂len, ?_⟩
  have hR' : R' = β ++ (FreeGroup.invRev (wpow a k ++ a₁) ++ FreeGroup.invRev Y) := by
    refine List.append_cancel_left (as := D₂) ?_
    rw [hDR', ← hβ, List.append_assoc]
  have := can_mem hb _ hih (L ++ wpow a (2 * τ + τ) ++ FreeGroup.invRev (wpow a (4 * τ + K)))
  rw [hZ, hR'] at this
  simpa only [List.append_assoc] using this

/- **The flip of the end of a prefix.** Let `P` be a prefix of a canonical word of rank `r - 1`
that ends with a long power of the root `c` of rank `r`. Then there is a prefix `P' = Lt D₃ β` of a
canonical word that is equal to `P c ^ (-K)` modulo the relators of ranks at most `r - 1`; here
`P = Lt D₁ v` for the longest `c`-periodic suffix `v` of `P`, `(D₁, D₂, D₃)` is a canonical triangle
of rank `r - 1`, and `D₂ β` is a power of `c⁻¹`. The longest periodic ends of `P` and `P'` have
together length `K |c|`, up to less than `τ |c|`. -/
theorem RootData.flip_end (H : D.RootData n r) (hr : 2 ≤ r) {P T c : Word} {K : ℕ}
    (hc : c ∈ D.Root r) (hP : P ++ T ∈ D.Can (r - 1)) (hx : τ * c.length ≤ lext c P)
    (hK : lext c P + (τ + 1) * c.length ≤ K * c.length) :
    ∃ Lt D₁ D₂ D₃ v β R, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ P = Lt ++ D₁ ++ v ∧
      v.length = lext c P ∧ (∃ N, v <:+ wpow c N) ∧ D₂.length < τ * c.length ∧
        Lt ++ D₃ ++ β ++ R ∈ D.Can (r - 1) ∧ D₂ ++ β <:+ wpow (FreeGroup.invRev c) K ∧
          D₂.length + β.length + v.length = K * c.length ∧
            FreeGroup.mk (D₂ ++ β) = FreeGroup.mk v * (FreeGroup.mk c ^ K)⁻¹ ∧
              β.length ≤ lext (FreeGroup.invRev c) (Lt ++ D₃ ++ β) ∧
                lext (FreeGroup.invRev c) (Lt ++ D₃ ++ β) < β.length + τ * c.length := by
  have hτ : τ = 15 := rfl
  have hR := H.roots r (by omega) le_rfl
  have h := H.ih (r - 1) (by omega) le_rfl
  have hcp := hR.primitive c hc
  have hc0 : 0 < c.length := List.length_pos_iff.mpr hcp.2.1
  obtain ⟨P₀, v, N, rfl, hv, hN⟩ := lext_spec c P
  rw [← hv] at hx hK ⊢
  obtain ⟨k, a₁, a₂, hca, ha₂, hva⟩ := exists_form_of_suffix_wpow hcp.2.1 hN
  have hclen : c.length = a₂.length + a₁.length := by rw [hca, List.length_append]
  have ha₂0 : 0 < a₂.length := List.length_pos_iff.mpr ha₂
  have hac : a₁ ++ a₂ = c.rotate a₂.length := by rw [hca, List.rotate_append_length_eq]
  have ha : a₁ ++ a₂ ∈ D.Root r := by rw [hac]; exact hR.rotate c hc _
  have hvlen : v.length = k * c.length + a₁.length := by
    rw [hva, List.length_append, wpow_length, List.length_append, hclen, add_comm a₁.length]
  have hk : τ ≤ k := by
    by_contra hcon
    push Not at hcon
    have : (k + 1) * c.length ≤ τ * c.length := Nat.mul_le_mul_right _ hcon
    rw [add_mul, one_mul] at this
    omega
  have hkK : k + τ + 1 ≤ K := by
    by_contra hcon
    push Not at hcon
    have h1 : K * c.length ≤ (k + τ) * c.length := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at h1
    rw [add_mul, one_mul] at hK
    omega
  have e0 : v = a₁ ++ wpow c k := by rw [hva, ← append_wpow_comm, ← hca]
  have e0' : wpow c (k + 1) = a₂ ++ v := by
    rw [wpow_succ', e0, ← List.append_assoc, ← hca]
  have hmaxL : ∀ x ∈ (a₁ ++ a₂).getLast?, ∀ y ∈ P₀.getLast?, x ≠ y := by
    rintro x hx' y hy rfl
    rw [List.getLast?_append_of_ne_nil _ ha₂] at hx'
    obtain ⟨a₂', ha₂'⟩ := List.getLast?_eq_some_iff.mp hx'
    obtain ⟨P₁, hP₁⟩ := List.getLast?_eq_some_iff.mp hy
    have h1 : [x] ++ v <:+ P₀ ++ v := ⟨P₁, by rw [hP₁]; simp⟩
    have h2 : [x] ++ v <:+ wpow c (k + 1) :=
      ⟨a₂', by rw [e0', ha₂', List.append_assoc]⟩
    have := le_lext h1 h2
    rw [← hv, List.length_append, List.length_singleton] at this
    omega
  obtain ⟨Lt, D₁, D₂, D₃, β, R, htri, hLD, hDβ, hD₂, hcan⟩ :=
    exists_flip H.base hr H.ih hR ha rfl hk hkK (by rw [← hva]; exact hP) hmaxL
  have halen : (a₁ ++ a₂).length = c.length := by rw [hac, List.length_rotate]
  rw [halen] at hD₂
  -- `a₂ a ^ m = c ^ m a₂` is a prefix of `c ^ K`
  have hm : K = (K - k - 1) + (k + 1) := by omega
  have e1 : a₂ ++ wpow (a₁ ++ a₂) (K - k - 1) = wpow c (K - k - 1) ++ a₂ := by
    rw [append_wpow_comm, ← hca]
  have e2 : wpow c K = (a₂ ++ wpow (a₁ ++ a₂) (K - k - 1)) ++ v := by
    rw [e1, List.append_assoc, ← e0', ← wpow_add, ← hm]
  have hDβ' : D₂ ++ β <:+ wpow (FreeGroup.invRev c) K := by
    rw [hDβ, ← invRev_wpow]
    exact invRev_prefix ⟨v, e2.symm⟩
  have hlen : D₂.length + β.length + v.length = K * c.length := by
    have h1 := congrArg List.length e2
    have h2 := congrArg List.length hDβ
    rw [wpow_length, List.length_append] at h1
    rw [List.length_append, FreeGroup.invRev_length] at h2
    omega
  refine ⟨Lt, D₁, D₂, D₃, v, β, R, htri, by rw [hLD], rfl, ⟨N, hN⟩, hD₂, hcan, hDβ', hlen, ?_, ?_,
    ?_⟩
  · rw [hDβ, ← mk_wpow, e2, ← FreeGroup.inv_mk,
      show FreeGroup.mk ((a₂ ++ wpow (a₁ ++ a₂) (K - k - 1)) ++ v) =
        FreeGroup.mk (a₂ ++ wpow (a₁ ++ a₂) (K - k - 1)) * FreeGroup.mk v from
          FreeGroup.mul_mk.symm]
    generalize FreeGroup.mk (a₂ ++ wpow (a₁ ++ a₂) (K - k - 1)) = x
    group
  · exact le_lext (List.suffix_append _ _) ((List.suffix_append D₂ β).trans hDβ')
  · -- the prolongation of `β` to the left
    obtain ⟨Q₀, w, M, hQ, hw, hM⟩ := lext_spec (FreeGroup.invRev c) (Lt ++ D₃ ++ β)
    rw [← hw]
    rcases Nat.lt_or_ge β.length w.length with hlt | hle
    swap
    · have : 0 < τ * c.length := Nat.mul_pos (by omega) hc0
      omega
    obtain ⟨v₁, rfl⟩ : β <:+ w :=
      List.suffix_of_suffix_length_le (List.suffix_append _ _) ⟨Q₀, hQ.symm⟩ hlt.le
    have hv₁ : v₁ <:+ Lt ++ D₃ := by
      refine ⟨Q₀, List.append_cancel_right (bs := β) ?_⟩
      rw [hQ, List.append_assoc]
    -- compare with the power that ends with `D₂ β`
    set m := max M K with hmdef
    have hap := hR.primitive _ ha
    have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → FreeGroup.invRev (a₁ ++ a₂) ∉ D.Root j := fun j _ hj hj' =>
      Set.disjoint_left.mp (hR.disjoint j (by omega)) hj' (hR.inv _ ha)
    have e3 : wpow (FreeGroup.invRev c) m =
        FreeGroup.invRev (v ++ wpow c (m - K)) ++ D₂ ++ β := by
      have : m = K + (m - K) := by omega
      rw [List.append_assoc, hDβ, ← FreeGroup.invRev_append, ← List.append_assoc, ← e2, ← wpow_add,
        ← this, invRev_wpow]
    have e4 : FreeGroup.invRev (v ++ wpow c (m - K)) <:+
        wpow (FreeGroup.invRev (a₁ ++ a₂)) (k + (m - K) + 1) := by
      rw [← invRev_wpow]
      refine invRev_prefix ⟨a₂, ?_⟩
      have h1 : v ++ wpow c (m - K) = wpow (a₁ ++ a₂) (k + (m - K)) ++ a₁ := by
        rw [e0, List.append_assoc, ← wpow_add, ← append_wpow_comm, ← hca]
      rw [h1, wpow_add _ _ 1, wpow_one, List.append_assoc]
    have hpat : v₁ <:+ wpow (FreeGroup.invRev (a₁ ++ a₂)) (k + (m - K) + 1) ++ D₂ := by
      have h1 : v₁ ++ β <:+ wpow (FreeGroup.invRev c) m := by
        have : m = (m - M) + M := by omega
        rw [this, wpow_add]
        exact hM.trans (List.suffix_append _ _)
      rw [e3] at h1
      obtain ⟨s, hs⟩ := h1
      have h2 : v₁ <:+ FreeGroup.invRev (v ++ wpow c (m - K)) ++ D₂ :=
        ⟨s, List.append_cancel_right (bs := β) (by rw [← hs, List.append_assoc])⟩
      obtain ⟨t, ht⟩ := e4
      exact h2.trans ⟨t, by rw [← List.append_assoc, ht]⟩
    have hD₂pat : D₂ <+: wpow (FreeGroup.invRev (a₁ ++ a₂)) (K - k) := by
      refine List.IsPrefix.trans ⟨β, hDβ⟩ ?_
      rw [← invRev_wpow]
      refine invRev_suffix ⟨a₁, ?_⟩
      have : K - k = 1 + (K - k - 1) := by omega
      conv_rhs => rw [this, wpow_add, wpow_one]
      simp only [List.append_assoc]
    have hfin := length_lt_of_left_prolongation (M := k + (m - K) + 1 + (K - k)) H.ih h
      (L' := Lt) (D₁ := D₁) (u := v) (R'' := T) (v₁ := v₁) (by rw [← hLD]; exact hP) htri
      (primitive_invRev hap) hnot (N := k + (m - K) + 1) ?_ ?_ ?_ hv₁ hpat
    · rw [FreeGroup.invRev_length, halen] at hfin
      rw [List.length_append]
      omega
    · refine List.IsSuffix.trans ?_ e4
      rw [FreeGroup.invRev_append]
      exact List.suffix_append _ _
    · rw [FreeGroup.invRev_length, halen]; exact hx
    · obtain ⟨s, hs⟩ := hD₂pat
      refine ⟨[], s, ?_⟩
      rw [List.nil_append, List.append_assoc, hs, ← wpow_add]

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
