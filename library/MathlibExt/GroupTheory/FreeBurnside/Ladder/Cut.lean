/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Block
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Seam
import Mathlib.Tactic

/-!
# The ladder of a word

Every canonical word of rank `r - 1` whose fractional powers of rank `r` are not too long is the
word of a good ladder whose sites are exactly its maximal occurrences of measure at least `6 τ + 4`
(`RootData.exists_cut_ladder_of`; compare Section 4.7 of Atkarskaya, Rips and Tent
(arXiv:2303.15997v5)). A word cut into blocks at long occurrences of rank `r`, with the four blocks
of `Block4` between two consecutive cuts and the end blocks of `Block0` and `BlockT`, is the word of
a good ladder. The long occurrences of a word, cut a fixed number of periods after their starts,
give such blocks.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/-- The concatenation of the words `Ab a, …, Ab (a + k - 1)`. -/
private def catB (Ab : ℕ → Word) (a : ℕ) : ℕ → Word
  | 0 => []
  | k + 1 => Ab a ++ catB Ab (a + 1) k

/- A product of blocks depends only on the blocks in it. -/
private theorem catB_congr {Ab Ab' : ℕ → Word} : ∀ (a k : ℕ),
    (∀ j, a ≤ j → j < a + k → Ab j = Ab' j) → catB Ab a k = catB Ab' a k
  | _, 0, _ => rfl
  | a, k + 1, h => by
    rw [catB, catB, h a le_rfl (by omega), catB_congr (a + 1) k fun j h1 h2 => h j (by omega)
      (by omega)]

/- A segment of the word of a ladder is a product of blocks. -/
private theorem seg_eq_catB (Λ : Ladder) (s : ℕ → Bool) : ∀ (a k : ℕ),
    Λ.seg s a k = catB (fun j => Λ.W j (s j) (s (j + 1))) a k
  | _, 0 => rfl
  | a, k + 1 => by rw [Ladder.seg, catB, seg_eq_catB Λ s (a + 1) k]

private theorem abs_sum_lt_of_nat {a b K p t : ℕ} (h1 : K * p < a + b + t * p)
    (h2 : a + b < K * p + t * p) : |(a : ℚ) + b - K * p| < t * p := by
  have h1' : ((K * p : ℕ) : ℚ) < ((a + b + t * p : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : ((a + b : ℕ) : ℚ) < ((K * p + t * p : ℕ) : ℚ) := by exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_sub_lt_iff]; constructor <;> linarith

private theorem abs_diff_lt_of_nat {a b q : ℕ} (h1 : a < b + q) (h2 : b < a + q) :
    |(a : ℚ) - b| < q := by
  have h1' : ((a : ℕ) : ℚ) < ((b + q : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : ((b : ℕ) : ℚ) < ((a + q : ℕ) : ℚ) := by exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_sub_lt_iff]; constructor <;> linarith

/- The side root of a present site is its period. -/
theorem sideRoot_false (b : Word) : sideRoot b false = b := rfl

/- The side root of a turned site is the formal inverse of its period. -/
theorem sideRoot_true (b : Word) : sideRoot b true = FreeGroup.invRev b := rfl

/- **A good ladder from its blocks.** A canonical word `A = Ab 0 ⋯ Ab t` of rank `r - 1`, cut at
sites `1, …, t` with roots `b j` and integers `K j`, with the end blocks and the four blocks between
consecutive sites, is the word of a good ladder for all sites in the state `false`. -/
private theorem RootData.exists_ladder (H : D.RootData n r) (hr : 2 ≤ r) {A : Word} (t : ℕ)
    (b : ℕ → Word) (K : ℕ → ℕ) (Ab : ℕ → Word) (hAeq : A = catB Ab 0 (t + 1))
    (hA : A ∈ D.Can (r - 1)) (hb : ∀ j, 1 ≤ j → j ≤ t → b j ∈ D.Root r)
    (hK : ∀ j, 1 ≤ j → j ≤ t → K j ≤ n)
    (h0 : 1 ≤ t → ∃ B, B false = Ab 0 ∧ D.Block0 n r (b 1) (n - K 1) (catB Ab 1 t) B)
    (ht : 1 ≤ t → ∃ B, B false = Ab t ∧ D.BlockT n r (b t) (K t) (catB Ab 0 t) B)
    (hmid : ∀ j, 1 ≤ j → j < t → ∃ B, B false false = Ab j ∧
      D.Block4 n r (b j) (b (j + 1)) (K j) (n - K (j + 1)) (catB Ab 0 j) (catB Ab (j + 1) (t - j))
        B) :
    ∃ Λ : Ladder, Λ.Good D n r ∧ Λ.t = t ∧ Λ.b = b ∧ Λ.K = K ∧
      (∀ j, j ≤ t → Λ.W j false false = Ab j) ∧ Λ.word (fun _ => false) = A := by
  classical
  have hR := H.roots r (by omega) le_rfl
  have hτ2 : ∀ x : ℕ, ((τ + τ + 1) * x : ℕ) = ((2 * (τ : ℚ) + 1) * x : ℚ) := by
    intro x; push_cast; ring
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- no site
    have hA0 : A = Ab 0 := by rw [hAeq]; simp [catB]
    refine ⟨⟨0, b, K, fun _ _ _ => A⟩, ⟨⟨fun j h1 (h2 : j ≤ 0) => absurd h2 (by omega),
      fun j h1 (h2 : j ≤ 0) => absurd h2 (by omega), fun j (h : j < 0) => absurd h (by omega),
      fun j hj s s' => ⟨[], [], by simpa using hA, fun _ => rfl, fun _ => rfl⟩,
      fun j h1 (h2 : j ≤ 0) => absurd h2 (by omega), fun _ => rfl, fun _ => rfl,
      fun j h1 (h2 : j ≤ 0) => absurd h2 (by omega),
      fun j (h : j < 0) => absurd h (by omega)⟩, fun j h1 (h2 : j ≤ 0) => absurd h2 (by omega),
      fun j h1 (h2 : j < 0) => absurd h2 (by omega)⟩, rfl, rfl, rfl, fun j (hj : j ≤ 0) => ?_, rfl⟩
    obtain rfl : j = 0 := by omega
    exact hA0
  obtain ⟨B0, hB0e, hB0⟩ := h0 htpos
  obtain ⟨Bt, hBte, hBt⟩ := ht htpos
  choose B4 hB4e hB4 using hmid
  let W : ℕ → Bool → Bool → Word := fun j s s' =>
    if j = 0 then B0 s' else if j = t then Bt s else
      if h : 1 ≤ j ∧ j < t then B4 j h.1 h.2 s s' else []
  have hW0 : ∀ s s', W 0 s s' = B0 s' := fun s s' => by simp [W]
  have hWt : ∀ s s', W t s s' = Bt s := fun s s' => by
    simp [W, show t ≠ 0 by omega]
  have hWj : ∀ j (h1 : 1 ≤ j) (h2 : j < t) s s', W j s s' = B4 j h1 h2 s s' :=
    fun j h1 h2 s s' => by
      simp [W, show j ≠ 0 by omega, show j ≠ t by omega, h1, h2]
  let Λ : Ladder := ⟨t, b, K, W⟩
  have hWff : ∀ j, j ≤ t → Λ.W j false false = Ab j := by
    intro j hj
    change W j false false = Ab j
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hW0, hB0e]
    rcases Nat.eq_or_lt_of_le hj with rfl | hjt
    · rw [hWt, hBte]
    · rw [hWj j hj0 hjt, hB4e]
  refine ⟨Λ, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl, rfl, rfl, hWff, ?_⟩
  · exact hb
  · -- start
    intro j h1 (h2 : j ≤ t) s s'
    change ∃ Y, W j s s' = _
    rcases Nat.eq_or_lt_of_le h2 with rfl | hjt
    · rw [hWt]; exact hBt.start s
    · rw [hWj j h1 hjt]; exact (hB4 j h1 hjt).start s s'
  · -- stop
    intro j (hj : j < t) s s'
    change ∃ X, W j s s' = _
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hW0]; exact hB0.stop s'
    · rw [hWj j hj0 hj]; exact (hB4 j hj0 hj).stop s s'
  · -- factor
    intro j (hj : j ≤ t) s s'
    change ∃ L R, L ++ W j s s' ++ R ∈ _ ∧ _ ∧ _
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨R', hR', -⟩ := hB0.factor s'
      exact ⟨[], R', by rw [hW0, List.nil_append]; exact hR', fun _ => rfl,
        fun h => absurd h (by change 0 ≠ t; omega)⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hjt
    · obtain ⟨L', hL', -⟩ := hBt.factor s
      exact ⟨L', [], by rw [hWt, List.append_nil]; exact hL',
        fun h => absurd h (by omega), fun _ => rfl⟩
    · obtain ⟨L', R', h, -, -⟩ := (hB4 j hj0 hjt).factor s s'
      exact ⟨L', R', by rw [hWj j hj0 hjt]; exact h, fun h => absurd h (by omega),
        fun h => absurd h (by change j ≠ t; omega)⟩
  · exact hK
  · intro s'; change W 0 true s' = W 0 false s'; rw [hW0, hW0]
  · intro s; change W t s true = W t s false; rw [hWt, hWt]
  · -- flip_start
    intro j h1 (h2 : j ≤ t) s'
    change D.Equiv n (r - 1) (W j true s') (FreeGroup.invRev (wpow (b j) (K j)) ++ W j false s')
    rcases Nat.eq_or_lt_of_le h2 with rfl | hjt
    · rw [hWt, hWt]; exact hBt.flip_start
    · rw [hWj j h1 hjt, hWj j h1 hjt]; exact (hB4 j h1 hjt).flip_start s'
  · -- flip_stop
    intro j (hj : j < t) s
    change D.Equiv n (r - 1) (W j s true) (W j s false ++ FreeGroup.invRev (wpow (b (j + 1))
      (n - K (j + 1))))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hW0, hW0]; exact hB0.flip_stop
    · rw [hWj j hj0 hj, hWj j hj0 hj]; exact (hB4 j hj0 hj).flip_stop s
  · -- the bounds at each site
    intro j h1 (h2 : j ≤ t)
    have hp : 0 < (b j).length := List.length_pos_iff.mpr (hR.primitive _ (hb j h1 h2)).2.1
    have hcast : ((n - K j : ℕ) : ℚ) = (n : ℚ) - K j := by rw [Nat.cast_sub (hK j h1 h2)]
    refine ⟨hp, fun r' => ?_, fun l => ?_, fun s => ?_, fun s => ?_⟩
    · -- right sum
      change |((rext (sideRoot (b j) false) (W j false r') : ℕ) : ℚ) +
        (rext (sideRoot (b j) true) (W j true r') : ℕ) - (K j : ℚ) * ((b j).length : ℕ)| <
          (τ : ℚ) * ((b j).length : ℕ)
      rw [sideRoot_false, sideRoot_true]
      rcases Nat.eq_or_lt_of_le h2 with rfl | hjt
      · rw [hWt, hWt]
        exact abs_sum_lt_of_nat hBt.right_sum_lo hBt.right_sum_hi
      · rw [hWj j h1 hjt, hWj j h1 hjt]
        exact abs_sum_lt_of_nat ((hB4 j h1 hjt).right_sum_lo r') ((hB4 j h1 hjt).right_sum_hi r')
    · -- left sum
      change |((lext (sideRoot (b j) false) (W (j - 1) l false) : ℕ) : ℚ) +
        (lext (sideRoot (b j) true) (W (j - 1) l true) : ℕ) - ((n : ℚ) - K j) *
          ((b j).length : ℕ)| < (τ : ℚ) * ((b j).length : ℕ)
      rw [sideRoot_false, sideRoot_true, ← hcast]
      rcases Nat.eq_or_lt_of_le h1 with rfl | hj1
      · rw [show 1 - 1 = 0 from rfl, hW0, hW0]
        exact abs_sum_lt_of_nat hB0.left_sum_lo hB0.left_sum_hi
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [show i + 1 - 1 = i by omega, hWj i (by omega) (by omega),
          hWj i (by omega) (by omega)]
        exact abs_sum_lt_of_nat ((hB4 i (by omega) (by omega)).left_sum_lo l)
          ((hB4 i (by omega) (by omega)).left_sum_hi l)
    · -- right change
      change |((rext (sideRoot (b j) s) (W j s false) : ℕ) : ℚ) -
        (rext (sideRoot (b j) s) (W j s true) : ℕ)| < (2 * (τ : ℚ) + 1) * ((b j).length : ℕ)
      rw [← hτ2]
      rcases Nat.eq_or_lt_of_le h2 with rfl | hjt
      · rw [hWt, hWt]
        have := Nat.mul_pos (by omega : 0 < τ + τ + 1) hp
        exact abs_diff_lt_of_nat (by omega) (by omega)
      · rw [hWj j h1 hjt, hWj j h1 hjt]
        exact abs_diff_lt_of_nat ((hB4 j h1 hjt).right_change s).1
          ((hB4 j h1 hjt).right_change s).2
    · -- left change
      change |((lext (sideRoot (b j) s) (W (j - 1) false s) : ℕ) : ℚ) -
        (lext (sideRoot (b j) s) (W (j - 1) true s) : ℕ)| < (2 * (τ : ℚ) + 1) * ((b j).length : ℕ)
      rw [← hτ2]
      rcases Nat.eq_or_lt_of_le h1 with rfl | hj1
      · rw [show 1 - 1 = 0 from rfl, hW0, hW0]
        have := Nat.mul_pos (by omega : 0 < τ + τ + 1) hp
        exact abs_diff_lt_of_nat (by omega) (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [show i + 1 - 1 = i by omega, hWj i (by omega) (by omega),
          hWj i (by omega) (by omega)]
        exact abs_diff_lt_of_nat ((hB4 i (by omega) (by omega)).left_change s).1
          ((hB4 i (by omega) (by omega)).left_change s).2
  · -- separate
    intro j h1 (h2 : j < t) s s'
    change lext _ (W j s s') < (W j s s').length ∧ rext _ (W j s s') < (W j s s').length
    rw [hWj j h1 h2]
    exact (hB4 j h1 h2).sep s s'
  · -- the word for the states `false`
    change Λ.pre (fun _ => false) t = A
    rw [Ladder.pre_eq_seg, seg_eq_catB, hAeq]
    exact catB_congr 0 (t + 1) fun j _ hj => hWff j (by omega)

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal

/-!
### The long occurrences of a word as sites of a ladder

The maximal occurrences of rank `r` of measure at least `θ` in a canonical word of rank `r - 1`,
cut a fixed number of periods after their starts, cut the word into blocks that form a good ladder
(compare Section 4.7 of Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
-/

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- A maximal occurrence `u` of rank `r` in `A = L u R` that is a fractional power of the root `a`
of measure at least `θ`. -/
structure LongOcc (D : Data) (r θ : ℕ) (A L u R a : Word) : Prop where
  eq : A = L ++ u ++ R
  root : a ∈ D.Root r
  frac : IsFracPowOf u a
  long : θ * a.length ≤ u.length
  max : D.MaxOcc r L u R

/- The long occurrences of a `κ`-bounded word have measure at most `K₀ - τ` if `κ + τ ≤ K₀`. -/
theorem longOcc_bound_of_bounded {K₀ : ℕ} {κ : ℚ} (hκ : κ + τ ≤ K₀) {A : Word}
    (hA : D.Bounded r κ A) : ∀ L u R a, D.LongOcc r (6 * τ + 4) A L u R a →
      u.length + τ * a.length ≤ K₀ * a.length := by
  intro L u R a h
  have h1 := hA a h.root u ⟨L, R, h.eq.symm⟩ h.frac
  have h2 : (0 : ℚ) ≤ a.length := by positivity
  have h3 : ((u.length + τ * a.length : ℕ) : ℚ) ≤ ((K₀ * a.length : ℕ) : ℚ) := by
    have h4 := mul_le_mul_of_nonneg_right hκ h2
    push_cast
    linarith
  exact_mod_cast h3

/- **Two long maximal occurrences overlap little**: if `u` starts before `u'`, then `u` ends less
than `τ + 1` periods (of either root) after the start of `u'`. -/
theorem LongOcc.overlap (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {θ : ℕ} (hθ : τ + 1 ≤ θ) {A L u R a L' u' R' a' : Word}
    (h : D.LongOcc r θ A L u R a) (h' : D.LongOcc r θ A L' u' R' a')
    (hlt : L.length < L'.length) :
    L.length + u.length < L'.length + (τ + 1) * a.length ∧
      L.length + u.length < L'.length + (τ + 1) * a'.length := by
  have ha0 : 0 < a.length := List.length_pos_iff.mpr (hR.primitive a h.root).2.1
  have ha0' : 0 < a'.length := List.length_pos_iff.mpr (hR.primitive a' h'.root).2.1
  have hlong := h.long
  have hlong' := h'.long
  have hθa : (τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ
  have hθa' : (τ + 1) * a'.length ≤ θ * a'.length := Nat.mul_le_mul_right _ hθ
  by_contra hc
  have hc' : L'.length + (τ + 1) * a.length ≤ L.length + u.length ∨
      L'.length + (τ + 1) * a'.length ≤ L.length + u.length := by
    by_contra h2; push Not at h2; exact hc ⟨h2.1, h2.2⟩
  have hpos : L'.length < L.length + u.length := by
    rcases hc' with h2 | h2
    · have : 0 < (τ + 1) * a.length := Nat.mul_pos (by omega) ha0
      omega
    · have : 0 < (τ + 1) * a'.length := Nat.mul_pos (by omega) ha0'
      omega
  -- `L' = L x`
  have hA := h.eq
  have hA' := h'.eq
  obtain ⟨x, hx⟩ : L <+: L' := by
    refine List.prefix_of_prefix_length_le (l₃ := A) ⟨u ++ R, ?_⟩ ⟨u' ++ R', ?_⟩ hlt.le
    · rw [← List.append_assoc, ← hA]
    · rw [← List.append_assoc, ← hA']
  subst hx
  have hrest : u ++ R = x ++ (u' ++ R') := by
    refine List.append_cancel_left (as := L) ?_
    rw [← List.append_assoc, ← hA, hA']; simp only [List.append_assoc]
  have hxu : x.length < u.length := by
    simp only [List.length_append] at hpos; omega
  -- `u = x m` with `m` a prefix of `u' R'`
  obtain ⟨m, hm⟩ : x <+: u := List.prefix_of_prefix_length_le (l₃ := u ++ R)
    ⟨u' ++ R', hrest.symm⟩ (List.prefix_append u R) hxu.le
  subst hm
  have hmrest : m ++ R = u' ++ R' := by
    refine List.append_cancel_left (as := x) ?_
    rw [← List.append_assoc, hrest]
  obtain ⟨N, hN⟩ := h.frac
  rcases le_or_gt u'.length m.length with hle | hgt
  · -- `u'` lies inside `u`: then `x u'` prolongs it
    have hum : u' <+: m := List.prefix_of_prefix_length_le (l₃ := u' ++ R') ⟨R', rfl⟩ ⟨R, hmrest⟩
      hle
    have hx0 : x = [] := h'.max.eq_nil_left hR h.root (k := 0) (List.suffix_append L x) (by
      rw [List.rotate_zero]
      exact ⟨N, ((List.prefix_append_right_inj x).mpr hum).trans hN⟩)
    subst hx0
    simp at hlt
  · -- `u'` ends after `u`: the two join
    obtain ⟨w, hw⟩ : m <+: u' := List.prefix_of_prefix_length_le (l₃ := u' ++ R') ⟨R, hmrest⟩
      ⟨R', rfl⟩ hgt.le
    subst hw
    have hw0 : w ≠ [] := by
      intro hw0; subst hw0; simp at hgt
    have hR' : R = w ++ R' := by
      refine List.append_cancel_left (as := m) ?_
      rw [hmrest, List.append_assoc]
    have hm1 : IsFracPowOf m (a.rotate x.length) := isFracPowOf_rotate_of_prefix hN
    have hm2 : IsFracPowOf m (a'.rotate 0) := by
      rw [List.rotate_zero]; exact h'.frac.prefix (List.prefix_append m w)
    have hmlen : (τ + 1) * a.length ≤ m.length ∨ (τ + 1) * a'.length ≤ m.length := by
      simp only [List.length_append] at hc' ⊢; omega
    obtain ⟨k, hk⟩ := eq_rotate_of_common hr hn hsc hR h.root h'.root hm2 hm1 hmlen
    have hlen' : a'.length = a.length := by rw [hk, List.length_rotate]
    have hj := join_frac (b := a) (x := x) (v₁ := m) (w := w) (hR.primitive a h.root).2.1
      (by rw [hlen'] at hmlen; rcases hmlen with h3 | h3 <;> nlinarith) (k := 0) (k' := k)
      (by rw [List.rotate_zero]; exact ⟨N, hN⟩) (by rw [← hk]; exact h'.frac)
    rw [List.rotate_zero] at hj
    exact hw0 (h.max.eq_nil_right hR h.root (k := 0) ⟨R', hR'.symm⟩
      (by rw [List.rotate_zero]; exact hj))

/- A long occurrence starts with `c₀` periods for `c₀ ≤ θ`. -/
theorem LongOcc.exists_cut {θ c₀ : ℕ} {A L u R a : Word} (h : D.LongOcc r θ A L u R a)
    (hc₀ : c₀ ≤ θ) : ∃ u₂, u = wpow a c₀ ++ u₂ ∧ ∃ N, u₂ <+: wpow a N := by
  obtain ⟨N, hN⟩ := h.frac
  have hlen : c₀ * a.length ≤ u.length := (Nat.mul_le_mul_right _ hc₀).trans h.long
  have hNc : c₀ ≤ N ∨ a = [] := by
    rcases eq_or_ne a [] with h0 | h0
    · exact Or.inr h0
    · left
      have h1 := hN.length_le
      rw [wpow_length] at h1
      exact Nat.le_of_mul_le_mul_right (by omega) (List.length_pos_iff.mpr h0)
  rcases hNc with hNc | h0
  · obtain ⟨u₂, hu₂⟩ := List.prefix_of_prefix_length_le (wpow_prefix a hNc) hN
      (by rw [wpow_length]; exact hlen)
    refine ⟨u₂, hu₂.symm, N - c₀, ?_⟩
    have : wpow a N = wpow a c₀ ++ wpow a (N - c₀) := by
      rw [← wpow_add, Nat.add_sub_cancel' hNc]
    rw [this, ← hu₂] at hN
    exact (List.prefix_append_right_inj _).mp hN
  · subst h0
    exact ⟨u, by simp [wpow], 0, by simpa [wpow] using hN⟩

/- At the cut of a long occurrence, the periodic part to the right is the rest of the occurrence.
-/
theorem LongOcc.rext_cut (hR : D.RootsOK r) {θ c₀ : ℕ} {A L u R a u₂ : Word}
    (h : D.LongOcc r θ A L u R a) (hu : u = wpow a c₀ ++ u₂) {N : ℕ} (hN : u₂ <+: wpow a N) :
    rext a (u₂ ++ R) = u₂.length := by
  refine le_antisymm ?_ (le_rext (List.prefix_append _ _) hN)
  by_contra hc
  push Not at hc
  obtain ⟨z, Q₀, M, hz, hzl, hzM⟩ := rext_spec a (u₂ ++ R)
  obtain ⟨y, hy⟩ : u₂ <+: z := List.prefix_of_prefix_length_le (l₃ := u₂ ++ R)
    (List.prefix_append _ _) ⟨Q₀, hz.symm⟩ (by omega)
  subst hy
  have hyR : y <+: R := ⟨Q₀, by
    refine List.append_cancel_left (as := u₂) ?_
    rw [← List.append_assoc, ← hz]⟩
  have hy0 : y = [] := h.max.eq_nil_right hR h.root (k := 0) hyR (by
    rw [List.rotate_zero, hu, List.append_assoc]
    exact ⟨c₀ + M, by rw [wpow_add]; exact (List.prefix_append_right_inj _).mpr hzM⟩)
  subst hy0
  rw [List.append_nil] at hzl
  omega

/- At the cut of a long occurrence, the periodic part to the left is the first `c₀` periods. -/
theorem LongOcc.lext_cut (hR : D.RootsOK r) {θ c₀ : ℕ} {A L u R a u₂ : Word}
    (h : D.LongOcc r θ A L u R a) (hu : u = wpow a c₀ ++ u₂) {N : ℕ} (hN : u₂ <+: wpow a N) :
    lext a (L ++ wpow a c₀) = c₀ * a.length := by
  refine le_antisymm ?_ (by
    have := le_lext (P := L ++ wpow a c₀) (List.suffix_append L _) (List.suffix_refl (wpow a c₀))
    rwa [wpow_length] at this)
  by_contra hc
  push Not at hc
  obtain ⟨P₀, z, M, hP, hzl, hzM⟩ := lext_spec a (L ++ wpow a c₀)
  obtain ⟨x, hx⟩ : wpow a c₀ <:+ z := List.suffix_of_suffix_length_le (l₃ := L ++ wpow a c₀)
    (List.suffix_append _ _) ⟨P₀, hP.symm⟩ (by rw [wpow_length]; omega)
  subst hx
  have hxL : x <:+ L := ⟨P₀, by
    refine List.append_cancel_right (bs := wpow a c₀) ?_
    rw [List.append_assoc, ← hP]⟩
  obtain ⟨k, hk⟩ := exists_rotate_of_infix_wpow (a := a) (u := x ++ u) (m := M + N) (by
    rw [hu, ← List.append_assoc, wpow_add]
    obtain ⟨s, hs⟩ := hzM
    obtain ⟨t, ht⟩ := hN
    exact ⟨s, t, by rw [← hs, ← ht]; simp only [List.append_assoc]⟩)
  have hx0 : x = [] := h.max.eq_nil_left hR h.root hxL hk
  subst hx0
  rw [List.nil_append, wpow_length] at hzl
  omega

/- Two long maximal occurrences with the same start are equal, with the same root. -/
theorem LongOcc.eq_of_start (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {θ : ℕ} (hθ : τ + 1 ≤ θ) {A L u R a L' u' R' a' : Word}
    (h : D.LongOcc r θ A L u R a) (h' : D.LongOcc r θ A L' u' R' a')
    (hL : L.length = L'.length) : L = L' ∧ u = u' ∧ a = a' := by
  have hA := h.eq
  have hA' := h'.eq
  have hLL : L = L' := by
    have h1 : L <+: A := ⟨u ++ R, by rw [hA]; simp only [List.append_assoc]⟩
    have h2 : L' <+: A := ⟨u' ++ R', by rw [hA']; simp only [List.append_assoc]⟩
    exact (List.prefix_of_prefix_length_le h1 h2 hL.le).eq_of_length hL
  subst hLL
  have hrest : u ++ R = u' ++ R' := by
    refine List.append_cancel_left (as := L) ?_
    rw [← List.append_assoc, ← hA, hA', List.append_assoc]
  -- neither is a proper prefix of the other
  have key : ∀ {u u' R R' a a' : Word}, D.LongOcc r θ A L u R a → D.LongOcc r θ A L u' R' a' →
      u ++ R = u' ++ R' → u.length ≤ u'.length → u = u' := by
    intro u u' R R' a a' h h' hrest hle
    obtain ⟨y, hy⟩ := List.prefix_of_prefix_length_le (l₃ := u' ++ R') ⟨R, hrest⟩
      (List.prefix_append u' R') hle
    subst hy
    have hyR : y <+: R := ⟨R', by
      refine List.append_cancel_left (as := u) ?_
      rw [hrest, List.append_assoc]⟩
    have hy0 : y = [] := h.max.eq_nil_right hR h'.root (k := 0) hyR (by
      rw [List.rotate_zero]; exact h'.frac)
    subst hy0
    simp
  have huu : u = u' := by
    rcases le_total u.length u'.length with hle | hle
    · exact key h h' hrest hle
    · exact (key h' h hrest.symm hle).symm
  subst huu
  refine ⟨rfl, rfl, root_unique hr hn hsc h.root h'.root h.frac h'.frac ?_⟩
  exact (Nat.mul_le_mul_right _ hθ).trans h.long

/- Extending a word to the right does not shorten its periodic beginning. -/
theorem rext_le_rext_append (a W R : Word) : rext a W ≤ rext a (W ++ R) := by
  unfold rext
  rw [FreeGroup.invRev_append]
  exact lext_le_lext_append _ _ _

/- The cut of a long occurrence `L u R`: `c₀ = 3 τ + 2` periods after its start. -/
abbrev cutPos (L a : Word) : ℕ := L.length + (3 * τ + 2) * a.length

/- **The block between the cuts of two long occurrences** has the four blocks of `Block4`, with
`K₀` periods to the right of each cut, if the word is canonical and the first occurrence has
measure at most `B / 2`, where `B + 2 τ ≤ 2 K₀` and `K₀ + 7 τ + 4 ≤ n`. -/
private theorem RootData.longOcc_block4 (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) {K₀ B₀ : ℕ}
    (hKB : B₀ + 2 * τ ≤ 2 * K₀) (hKn : K₀ + (7 * τ + 4) ≤ n)
    {A L u R a L' u' R' a' : Word} (h : D.LongOcc r (6 * τ + 4) A L u R a)
    (h' : D.LongOcc r (6 * τ + 4) A L' u' R' a') (hlt : L.length < L'.length)
    (hA : A ∈ D.Can (r - 1)) (hbd : 2 * u.length ≤ B₀ * a.length) :
    ∃ B, B false false = (A.drop (cutPos L a)).take (cutPos L' a' - cutPos L a) ∧
      D.Block4 n r a a' K₀ (n - K₀) (A.take (cutPos L a)) (A.drop (cutPos L' a')) B := by
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have ha0 : 0 < a.length := List.length_pos_iff.mpr (hR.primitive a h.root).2.1
  have ha0' : 0 < a'.length := List.length_pos_iff.mpr (hR.primitive a' h'.root).2.1
  obtain ⟨hov, hov'⟩ := h.overlap (by omega) (by simp only [τ]; omega) hsc hR (by simp [τ]) h' hlt
  obtain ⟨u₂, hu₂, N, hN⟩ := h.exists_cut (c₀ := 3 * τ + 2) (by omega)
  obtain ⟨u₂', hu₂', N', hN'⟩ := h'.exists_cut (c₀ := 3 * τ + 2) (by omega)
  have hlong := h.long
  have hlong' := h'.long
  have hulen : u.length = (3 * τ + 2) * a.length + u₂.length := by
    rw [hu₂, List.length_append, wpow_length]
  have hulen' : u'.length = (3 * τ + 2) * a'.length + u₂'.length := by
    rw [hu₂', List.length_append, wpow_length]
  -- arithmetic facts, with `T = τ |a|` and `T' = τ |a'|`
  have f1 : (6 * τ + 4) * a.length = 6 * (τ * a.length) + 4 * a.length := by ring
  have f1' : (6 * τ + 4) * a'.length = 6 * (τ * a'.length) + 4 * a'.length := by ring
  have f2 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
  have f2' : (3 * τ + 2) * a'.length = 3 * (τ * a'.length) + 2 * a'.length := by ring
  have f3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  have f3' : (τ + 1) * a'.length = τ * a'.length + a'.length := by ring
  have f4 : (τ + τ) * a.length = 2 * (τ * a.length) := by ring
  have f4' : (τ + τ) * a'.length = 2 * (τ * a'.length) := by ring
  have hAeq := h.eq
  have hAeq' := h'.eq
  have hAlen' : A.length = L'.length + u'.length + R'.length := by
    rw [hAeq']; simp only [List.length_append]
  obtain ⟨p, hpdef⟩ : ∃ p, cutPos L a = p := ⟨_, rfl⟩
  obtain ⟨p', hpdef'⟩ : ∃ p', cutPos L' a' = p' := ⟨_, rfl⟩
  have hp : p = L.length + (3 * τ + 2) * a.length := hpdef.symm
  have hp' : p' = L'.length + (3 * τ + 2) * a'.length := hpdef'.symm
  rw [hpdef, hpdef']
  have hpL' : p < L'.length := by omega
  have hend : L.length + u.length < p' := by omega
  have hpp : p < p' := by omega
  have hp'A : p' ≤ A.length := by omega
  -- the two sides of the block
  have hdrop : A.drop p = u₂ ++ R := by
    rw [hAeq, hu₂, hp]
    have : L ++ (wpow a (3 * τ + 2) ++ u₂) ++ R = (L ++ wpow a (3 * τ + 2)) ++ (u₂ ++ R) := by
      simp only [List.append_assoc]
    rw [this, List.drop_left' (by rw [List.length_append, wpow_length])]
  have htake : A.take p' = L' ++ wpow a' (3 * τ + 2) := by
    rw [hAeq', hu₂', hp']
    have : L' ++ (wpow a' (3 * τ + 2) ++ u₂') ++ R' =
        (L' ++ wpow a' (3 * τ + 2)) ++ (u₂' ++ R') := by
      simp only [List.append_assoc]
    rw [this, List.take_left' (by rw [List.length_append, wpow_length])]
  obtain ⟨W, hW⟩ : ∃ W, (A.drop p).take (p' - p) = W := ⟨_, rfl⟩
  rw [hW]
  have hWlen : W.length = p' - p := by
    rw [← hW, List.length_take, List.length_drop]; omega
  have hdd : A.drop p' = (A.drop p).drop (p' - p) := by
    rw [List.drop_drop]; congr 1; omega
  have hWR : W ++ A.drop p' = A.drop p := by rw [hdd, ← hW, List.take_append_drop]
  have hWsplit : A = A.take p ++ W ++ A.drop p' := by
    rw [List.append_assoc, hWR, List.take_append_drop]
  have hLW : A.take p ++ W = A.take p' := by
    have h1 : A.take p ++ W ++ A.drop p' = A.take p' ++ A.drop p' := by
      rw [← hWsplit, List.take_append_drop]
    exact List.append_cancel_right h1
  -- the periodic parts
  have hrextA : rext a (A.drop p) = u₂.length := by
    rw [hdrop]; exact h.rext_cut hR hu₂ hN
  have hlextA : lext a' (A.take p') = (3 * τ + 2) * a'.length := by
    rw [htake]; exact h'.lext_cut hR hu₂' hN'
  have hu₂W : u₂.length < W.length := by rw [hWlen]; omega
  have hrextW : rext a W = u₂.length := by
    have h1 : rext a W ≤ u₂.length := by
      rw [← hrextA, ← hWR]; exact rext_le_rext_append a W _
    have h2 := rext_append (a := a) (W := W) (R := A.drop p') (by omega)
    rw [hWR, hrextA] at h2
    omega
  have hcW : (3 * τ + 2) * a'.length < W.length := by rw [hWlen]; omega
  have hlextW : lext a' W = (3 * τ + 2) * a'.length := by
    have h1 : lext a' W ≤ (3 * τ + 2) * a'.length := by
      rw [← hlextA, ← hLW]; exact lext_le_lext_append a' _ W
    have h2 := lext_append (a := a') (L := A.take p) (W := W) (by omega)
    rw [hLW, hlextA] at h2
    omega
  -- the shapes of the ends
  obtain ⟨Y, hY⟩ : ∃ Y, W = wpow a (τ + τ) ++ Y :=
    exists_eq_wpow_append_of_le_rext (by rw [hrextW]; omega)
  obtain ⟨X, hX⟩ : ∃ X, W = X ++ wpow a' (τ + τ) :=
    exists_eq_append_wpow_of_le_lext (by rw [hlextW]; omega)
  have hroom : u₂.length + (4 * τ + 2) * a.length ≤ K₀ * a.length := by
    have g1 : (4 * τ + 2) * a.length = 4 * (τ * a.length) + 2 * a.length := by ring
    have g2 : B₀ * a.length + 2 * (τ * a.length) ≤ 2 * (K₀ * a.length) := by
      have := Nat.mul_le_mul_right a.length hKB
      calc B₀ * a.length + 2 * (τ * a.length) = (B₀ + 2 * τ) * a.length := by ring
        _ ≤ 2 * K₀ * a.length := this
        _ = 2 * (K₀ * a.length) := by ring
    omega
  have hroom' : (3 * τ + 2) * a'.length + (4 * τ + 2) * a'.length ≤ (n - K₀) * a'.length := by
    calc (3 * τ + 2) * a'.length + (4 * τ + 2) * a'.length = (7 * τ + 4) * a'.length := by ring
      _ ≤ (n - K₀) * a'.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨B, hB0, hB⟩ := H.exists_block4 hr hn (K := K₀) (K' := n - K₀) h.root h'.root
    (L := A.take p) (R := A.drop p') (by rw [← hWsplit]; exact hA) hY hX (by rw [hrextW]; omega)
    (by rw [hlextW]) (by rw [hrextW, hWlen]; omega) (by rw [hlextW, hWlen]; omega)
    (by rw [hrextW]; exact hroom) (by rw [hlextW]; exact hroom')
  exact ⟨B, hB0, hB⟩

/- The word before and after the cut of a long occurrence. -/
theorem LongOcc.take_cut {θ : ℕ} {A L u R a : Word} (h : D.LongOcc r θ A L u R a) {u₂ : Word}
    (hu : u = wpow a (3 * τ + 2) ++ u₂) :
    A.take (cutPos L a) = L ++ wpow a (3 * τ + 2) ∧ A.drop (cutPos L a) = u₂ ++ R := by
  have e : A = (L ++ wpow a (3 * τ + 2)) ++ (u₂ ++ R) := by
    rw [h.eq, hu]; simp only [List.append_assoc]
  have hl : (L ++ wpow a (3 * τ + 2)).length = cutPos L a := by
    rw [List.length_append, wpow_length]
  rw [e, ← hl]
  exact ⟨List.take_left' rfl, List.drop_left' rfl⟩

/- **The first block**, before the cut of a long occurrence. -/
private theorem RootData.longOcc_block0 (H : D.RootData n r) (hr : 2 ≤ r) {K₀ : ℕ}
    (hKn : K₀ + (7 * τ + 4) ≤ n)
    {A L u R a : Word} (h : D.LongOcc r (6 * τ + 4) A L u R a) (hA : A ∈ D.Can (r - 1)) :
    ∃ B, B false = A.take (cutPos L a) ∧ D.Block0 n r a (n - K₀) (A.drop (cutPos L a)) B := by
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨u₂, hu₂, N, hN⟩ := h.exists_cut (c₀ := 3 * τ + 2) (by omega)
  obtain ⟨ht, -⟩ := h.take_cut hu₂
  have hl : lext a (A.take (cutPos L a)) = (3 * τ + 2) * a.length := by
    rw [ht]; exact h.lext_cut hR hu₂ hN
  refine H.exists_block0 hr h.root (by rw [List.take_append_drop]; exact hA) ?_ ?_
  · rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [hl]
    have : (3 * τ + 2) * a.length + (τ + τ) * a.length ≤ (n - K₀) * a.length := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact this

/- **The last block**, after the cut of a long occurrence of measure at most `n / 2 + 8 τ + 2`. -/
private theorem RootData.longOcc_blockT (H : D.RootData n r) (hr : 2 ≤ r) {K₀ B₀ : ℕ}
    (hKB : B₀ + 2 * τ ≤ 2 * K₀)
    {A L u R a : Word} (h : D.LongOcc r (6 * τ + 4) A L u R a) (hA : A ∈ D.Can (r - 1))
    (hbd : 2 * u.length ≤ B₀ * a.length) :
    ∃ B, B false = A.drop (cutPos L a) ∧ D.BlockT n r a K₀ (A.take (cutPos L a)) B := by
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨u₂, hu₂, N, hN⟩ := h.exists_cut (c₀ := 3 * τ + 2) (by omega)
  obtain ⟨-, hd⟩ := h.take_cut hu₂
  have hrx : rext a (A.drop (cutPos L a)) = u₂.length := by
    rw [hd]; exact h.rext_cut hR hu₂ hN
  have hlong := h.long
  have hulen : u.length = (3 * τ + 2) * a.length + u₂.length := by
    rw [hu₂, List.length_append, wpow_length]
  refine H.exists_blockT hr h.root (by rw [List.take_append_drop]; exact hA) ?_ ?_
  · rw [hrx]
    have : (6 * τ + 4) * a.length = (3 * τ + 2) * a.length + (3 * τ + 2) * a.length := by ring
    have : τ * a.length ≤ (3 * τ + 2) * a.length := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hrx]
    have g1 : (τ + τ) * a.length = 2 * (τ * a.length) := by ring
    have g2 : B₀ * a.length + 2 * (τ * a.length) ≤ 2 * (K₀ * a.length) := by
      have := Nat.mul_le_mul_right a.length hKB
      calc B₀ * a.length + 2 * (τ * a.length) = (B₀ + 2 * τ) * a.length := by ring
        _ ≤ 2 * K₀ * a.length := this
        _ = 2 * (K₀ * a.length) := by ring
    have g5 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
    omega

/- The cuts of long occurrences follow their order. -/
theorem LongOcc.cutPos_lt (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {A L u R a L' u' R' a' : Word} (h : D.LongOcc r (6 * τ + 4) A L u R a)
    (h' : D.LongOcc r (6 * τ + 4) A L' u' R' a') (hlt : L.length < L'.length) :
    cutPos L a < L'.length ∧ L'.length < cutPos L' a' := by
  have ha0' : 0 < a'.length := List.length_pos_iff.mpr (hR.primitive a' h'.root).2.1
  obtain ⟨hov, -⟩ := h.overlap hr hn hsc hR (by simp [τ]) h' hlt
  have hlong := h.long
  have f1 : (6 * τ + 4) * a.length = 6 * (τ * a.length) + 4 * a.length := by ring
  have f2 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
  have f3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  have : 0 < (3 * τ + 2) * a'.length := Nat.mul_pos (by omega) ha0'
  simp only [cutPos]
  omega

/- A long occurrence ends inside the word, after its cut. -/
private theorem LongOcc.cutPos_le {θ : ℕ} (hθ : 3 * τ + 2 ≤ θ) {A L u R a : Word}
    (h : D.LongOcc r θ A L u R a) : cutPos L a ≤ A.length := by
  have := h.long
  have h2 : (3 * τ + 2) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ
  have h3 : A.length = L.length + u.length + R.length := by
    rw [h.eq]; simp only [List.length_append]
  simp only [cutPos]
  omega

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal

/-!
### The ladder of a word

Every canonical word of rank `r - 1` whose fractional powers of rank `r` are not too long is the
word of a good ladder whose sites are exactly its maximal occurrences of measure at least `6 τ + 4`
(compare Section 4.7 of Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
-/

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

private theorem catB_snoc (Ab : ℕ → Word) : ∀ (a k : ℕ), catB Ab a (k + 1) = catB Ab a k ++ Ab
    (a + k)
  | a, 0 => by simp [catB]
  | a, k + 1 => by
    rw [catB, catB_snoc Ab (a + 1) k, catB, List.append_assoc,
      show a + 1 + k = a + (k + 1) by omega]

private theorem catB_add (Ab : ℕ → Word) : ∀ (a k m : ℕ),
    catB Ab a (k + m) = catB Ab a k ++ catB Ab (a + k) m
  | a, 0, m => by simp [catB]
  | a, k + 1, m => by
    rw [show k + 1 + m = (k + m) + 1 by omega, catB, catB_add Ab (a + 1) k m, catB,
      show a + 1 + k = a + (k + 1) by omega, List.append_assoc]

/- The occurrence `u` of `A = L u R` in terms of positions. -/
private theorem occ_positions {A L u R : Word} (h : A = L ++ u ++ R) :
    A.take L.length = L ∧ (A.drop L.length).take u.length = u ∧
      A.drop (L.length + u.length) = R := by
  subst h
  refine ⟨by simp, by simp, ?_⟩
  rw [List.append_assoc, ← List.length_append, ← List.append_assoc, List.drop_left]

/- **The ladder of a word.** Let `D.RootData n r` hold with `r ≥ 2` and `n ≥ 584`, let
`B₀ + 2 τ ≤ 2 K₀` and `K₀ + 7 τ + 4 ≤ n`, and let `A` be canonical of rank `r - 1` such that every
maximal occurrence `u` of rank `r` with root `a` and `|u| ≥ (6 τ + 4) |a|` in `A` has
`2 |u| ≤ B₀ |a|`. Then there is a good ladder with the word `A` without turned sites and `K j = K₀`
for all sites, whose sites are exactly these occurrences, each cut `3 τ + 2` periods behind its
start. -/
theorem RootData.exists_cut_ladder_of (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {K₀ B₀ : ℕ} (hKB : B₀ + 2 * τ ≤ 2 * K₀) (hKn : K₀ + (7 * τ + 4) ≤ n) {A : Word}
    (hA : A ∈ D.Can (r - 1))
    (hbd : ∀ L u R a, D.LongOcc r (6 * τ + 4) A L u R a → 2 * u.length ≤ B₀ * a.length) :
    ∃ Λ : Ladder, Λ.Good D n r ∧ Λ.word (fun _ => false) = A ∧
      (∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j = K₀) ∧
      (∀ j, 1 ≤ j → j ≤ Λ.t → ∃ L u R, D.LongOcc r (6 * τ + 4) A L u R (Λ.b j) ∧
        Λ.pre (fun _ => false) (j - 1) = A.take (cutPos L (Λ.b j))) ∧
      (∀ L u R b, D.LongOcc r (6 * τ + 4) A L u R b → ∃ j, 1 ≤ j ∧ j ≤ Λ.t ∧ Λ.b j = b ∧
        Λ.pre (fun _ => false) (j - 1) = A.take (cutPos L b)) := by
  classical
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  -- the starts of the long occurrences
  let P : ℕ → Prop := fun i => ∃ ℓ a, D.LongOcc r (6 * τ + 4) A (A.take i) ((A.drop i).take ℓ)
    (A.drop (i + ℓ)) a
  let S : List ℕ := (List.range A.length).filter (fun i => decide (P i))
  have hSmem : ∀ i, i ∈ S ↔ i < A.length ∧ P i := by
    intro i; simp [S, List.mem_filter, List.mem_range]
  have hSsort : S.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨t, ht⟩ : ∃ t, S.length = t := ⟨_, rfl⟩
  let st : ℕ → ℕ := fun k => S.getD k 0
  have hst : ∀ k (hk : k < t), st k = S[k]'(by omega) := fun k hk => by
    simp only [st, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < S.length by omega), Option.getD_some]
  have hstmem : ∀ k, k < t → st k < A.length ∧ P (st k) := fun k hk =>
    (hSmem _).mp (by rw [hst k hk]; exact List.getElem_mem _)
  have hstlt : ∀ k k', k < k' → k' < t → st k < st k' := fun k k' h1 h2 => by
    rw [hst k (by omega), hst k' h2]
    exact List.pairwise_iff_getElem.mp hSsort k k' _ _ h1
  -- the chosen occurrences
  let ℓf : ℕ → ℕ := fun i => if h : P i then h.choose else 0
  let af : ℕ → Word := fun i => if h : P i then h.choose_spec.choose else []
  have hocc : ∀ i, P i → D.LongOcc r (6 * τ + 4) A (A.take i) ((A.drop i).take (ℓf i))
      (A.drop (i + ℓf i)) (af i) := by
    intro i hi; simp only [ℓf, af, hi, dite_true]; exact hi.choose_spec.choose_spec
  -- the sites
  let b : ℕ → Word := fun j => af (st (j - 1))
  let pos : ℕ → ℕ := fun j => cutPos (A.take (st (j - 1))) (b j)
  have hoccj : ∀ j, 1 ≤ j → j ≤ t → D.LongOcc r (6 * τ + 4) A (A.take (st (j - 1)))
      ((A.drop (st (j - 1))).take (ℓf (st (j - 1))))
      (A.drop (st (j - 1) + ℓf (st (j - 1)))) (b j) :=
    fun j h1 h2 => hocc _ (hstmem (j - 1) (by omega)).2
  have hLlen : ∀ j, 1 ≤ j → j ≤ t → (A.take (st (j - 1))).length = st (j - 1) := fun j h1 h2 => by
    rw [List.length_take]; exact min_eq_left (hstmem (j - 1) (by omega)).1.le
  have hposlt : ∀ j, 1 ≤ j → j < t → pos j < pos (j + 1) := by
    intro j h1 h2
    have hlt : (A.take (st (j - 1))).length < (A.take (st (j + 1 - 1))).length := by
      rw [hLlen j h1 h2.le, hLlen (j + 1) (by omega) h2]
      exact hstlt _ _ (by omega) (by omega)
    obtain ⟨h3, h4⟩ := (hoccj j h1 h2.le).cutPos_lt (by omega) (by simp only [τ]; omega) hsc hR
      (hoccj (j + 1) (by omega) h2) hlt
    exact h3.trans h4
  have hposA : ∀ j, 1 ≤ j → j ≤ t → pos j ≤ A.length := fun j h1 h2 =>
    (hoccj j h1 h2).cutPos_le (by omega)
  -- the blocks
  let Ab : ℕ → Word := fun j => if t = 0 then A else if j = 0 then A.take (pos 1) else
    if j < t then (A.drop (pos j)).take (pos (j + 1) - pos j) else A.drop (pos t)
  have hAb0 : 1 ≤ t → Ab 0 = A.take (pos 1) := fun h => by
    simp only [Ab, show t ≠ 0 by omega, ite_false, ite_true]
  have hAbj : ∀ j, 1 ≤ j → j < t → Ab j = (A.drop (pos j)).take (pos (j + 1) - pos j) :=
    fun j h1 h2 => by
      simp only [Ab, show t ≠ 0 by omega, show j ≠ 0 by omega, h2, ite_false, ite_true]
  have hAbt : 1 ≤ t → Ab t = A.drop (pos t) := fun h => by
    simp only [Ab, show t ≠ 0 by omega, lt_irrefl, ite_false]
  have hcatL : ∀ k, 1 ≤ k → k ≤ t → catB Ab 0 k = A.take (pos k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro h; rw [catB, catB, List.append_nil, hAb0 h]
    | succ k hk ih =>
      intro hkt
      rw [catB_snoc, ih (by omega), Nat.zero_add, hAbj k hk (by omega), ← List.take_add,
        Nat.add_sub_cancel' (hposlt k hk (by omega)).le]
  have hcatA : catB Ab 0 (t + 1) = A := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp [catB, Ab]
    · rw [catB_snoc, hcatL t hpos le_rfl, Nat.zero_add, hAbt hpos, List.take_append_drop]
  have hcatR : ∀ k, 1 ≤ k → k ≤ t → catB Ab k (t + 1 - k) = A.drop (pos k) := by
    intro k h1 h2
    have e := catB_add Ab 0 k (t + 1 - k)
    rw [Nat.add_sub_cancel' (by omega), hcatA, hcatL k h1 h2, Nat.zero_add] at e
    refine List.append_cancel_left (as := A.take (pos k)) ?_
    rw [← e, List.take_append_drop]
  -- the ladder
  have hK : ∀ j, 1 ≤ j → j ≤ t → (fun _ : ℕ => K₀) j ≤ n := fun _ _ _ => by
    change K₀ ≤ n; omega
  obtain ⟨Λ, hΛ, hΛt, hΛb, hΛK, hΛW, hΛword⟩ := H.exists_ladder hr (A := A) t b
    (fun _ => K₀) Ab hcatA.symm hA (fun j h1 h2 => (hoccj j h1 h2).root) hK
    (fun h => by
      obtain ⟨B, hB0, hB⟩ := H.longOcc_block0 hr hKn (hoccj 1 le_rfl h) hA
      refine ⟨B, by rw [hB0, hAb0 h], ?_⟩
      have := hcatR 1 le_rfl h
      rw [show t + 1 - 1 = t by omega] at this
      rw [this]; exact hB)
    (fun h => by
      obtain ⟨B, hB0, hB⟩ := H.longOcc_blockT hr hKB (hoccj t h le_rfl) hA
        (hbd _ _ _ _ (hoccj t h le_rfl))
      refine ⟨B, by rw [hB0, hAbt h], ?_⟩
      rw [hcatL t h le_rfl]; exact hB)
    (fun j h1 h2 => by
      have hlt : (A.take (st (j - 1))).length < (A.take (st (j + 1 - 1))).length := by
        rw [hLlen j h1 h2.le, hLlen (j + 1) (by omega) h2]
        exact hstlt _ _ (by omega) (by omega)
      obtain ⟨B, hB0, hB⟩ := H.longOcc_block4 hr hn hKB hKn (hoccj j h1 h2.le)
        (hoccj (j + 1) (by omega) h2)
        hlt hA (hbd _ _ _ _ (hoccj j h1 h2.le))
      refine ⟨B, by rw [hB0, hAbj j h1 h2], ?_⟩
      have hR' := hcatR (j + 1) (by omega) h2
      rw [show t + 1 - (j + 1) = t - j by omega] at hR'
      rw [hcatL j h1 h2.le, hR']
      exact hB)
  subst hΛt
  have hpre : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.pre (fun _ => false) (j - 1) = A.take (pos j) := by
    intro j h1 h2
    rw [Ladder.pre_eq_seg, seg_eq_catB, Nat.sub_add_cancel h1, ← hcatL j h1 h2]
    exact catB_congr 0 j fun i _ hi => hΛW i (by omega)
  refine ⟨Λ, hΛ, hΛword, fun j _ _ => by rw [hΛK], fun j h1 h2 => ?_, fun L u R b' h => ?_⟩
  · refine ⟨_, _, _, by rw [hΛb]; exact hoccj j h1 h2, ?_⟩
    rw [hpre j h1 h2, hΛb]
  · -- every long occurrence is a site
    obtain ⟨hL, hu, hRR⟩ := occ_positions h.eq
    have hu0 : 0 < u.length := by
      have := h.long
      have : 0 < (6 * τ + 4) * b'.length :=
        Nat.mul_pos (by omega) (List.length_pos_iff.mpr (hR.primitive b' h.root).2.1)
      omega
    have hAlen : A.length = L.length + u.length + R.length := by
      rw [h.eq]; simp only [List.length_append]
    have hP : P L.length := ⟨u.length, b', by rw [hL, hu, hRR]; exact h⟩
    obtain ⟨k, hk, hkS⟩ := List.mem_iff_getElem.mp ((hSmem L.length).mpr ⟨by omega, hP⟩)
    rw [ht] at hk
    have hstk : st k = L.length := by rw [hst k hk]; exact hkS
    have hj := hoccj (k + 1) (by omega) (by omega)
    rw [show k + 1 - 1 = k by omega, hstk] at hj
    obtain ⟨hLeq, -, hbeq⟩ := LongOcc.eq_of_start (by omega) (by simp only [τ]; omega) hsc hR
      (by simp [τ]) hj h (by rw [List.length_take]; omega)
    refine ⟨k + 1, by omega, by omega, by rw [hΛb]; exact hbeq, ?_⟩
    have hposk : pos (k + 1) = cutPos L b' := by
      change cutPos (A.take (st (k + 1 - 1))) (b (k + 1)) = cutPos L b'
      rw [hbeq, show k + 1 - 1 = k by omega, hstk, hL]
    rw [hpre (k + 1) (by omega) (by omega), hposk]

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
