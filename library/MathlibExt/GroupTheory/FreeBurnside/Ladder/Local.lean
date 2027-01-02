/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Basic
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Marker
import Mathlib.Tactic

/-!
# The blocks of a ladder are determined locally

The word of a ladder determines the states of its sites (`Valid.word_injective`), and the four
blocks between two sites are determined by one of them (`Valid.block_eq`). So two ladders that cut
two words with a common prefix at the same places agree there. This replaces the contexts of
Section 5 of Atkarskaya, Rips and Tent (arXiv:2303.15997v5).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- A canonical word cannot arrive at a line `… c c c …` in both directions with a gap `g` that is
the missing power of `c`. -/
private theorem no_two_ends {i : ℕ} (h : D.IH n i) {c P₀ g T₁ T₂ : Word} {M : ℕ} (hcp : Primitive c)
    (hcnot : ∀ j, 1 ≤ j → j ≤ i → c ∉ D.Root j)
    (hC : P₀ ++ wpow c τ ++ (wpow c τ ++ T₁) ∈ D.Can i)
    (hT : wpow c τ ++ T₁ = g ++ (wpow (FreeGroup.invRev c) τ ++ T₂))
    (hg : FreeGroup.mk g * FreeGroup.mk c ^ M ∈ D.N n i) : False := by
  have h1 : (P₀ ++ wpow c τ) ++ wpow c τ ++ T₁ ∈ D.Can i := by
    simpa only [List.append_assoc] using hC
  have h2 := h.periodic c P₀ (wpow c τ ++ T₁) (P₀ ++ wpow c τ) T₁ hcp hcnot hC h1 (τ + M + τ)
    (by omega)
  refine h.nontrivial _ h2 (wpow c τ ++ wpow c M ++ g ++ wpow (FreeGroup.invRev c) τ)
    ⟨P₀, T₂, ?_⟩ ?_ ?_
  · rw [wpow_add, wpow_add]
    have : P₀ ++ (wpow c τ ++ wpow c M ++ wpow c τ) ++ T₁ =
        P₀ ++ (wpow c τ ++ wpow c M) ++ (wpow c τ ++ T₁) := by simp only [List.append_assoc]
    rw [this, hT]; simp only [List.append_assoc]
  · intro h0
    have h3 := congrArg List.length h0
    simp only [List.length_append, wpow_length, List.length_nil, FreeGroup.invRev_length] at h3
    have : 0 < τ * c.length := Nat.mul_pos (by simp [τ]) (List.length_pos_iff.mpr hcp.2.1)
    omega
  · have h3 := (N_normal i).conj_mem _ hg (FreeGroup.mk c ^ τ * FreeGroup.mk c ^ M)
    have e : FreeGroup.mk (wpow (FreeGroup.invRev c) τ) = (FreeGroup.mk c ^ τ)⁻¹ := by
      rw [mk_wpow, ← FreeGroup.inv_mk, inv_pow]
    simp only [← FreeGroup.mul_mk, mk_wpow] at e ⊢
    rw [e]
    convert h3 using 1
    group

namespace Ladder

variable {Λ : Ladder}

/- The first block does not depend on the state before the first site. -/
theorem Valid.block_zero (V : Λ.Valid D n r) (a s' : Bool) : Λ.W 0 a s' = Λ.W 0 false s' := by
  cases a
  · rfl
  · exact V.first s'

/- The beginning of the word depends only on the states of the sites from `1` on. -/
theorem Valid.seg_congr (V : Λ.Valid D n r) {s s' : ℕ → Bool} {k : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ k → s i = s' i) : Λ.seg s 0 k = Λ.seg s' 0 k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [seg, seg, V.block_zero (s 0), V.block_zero (s' 0), h (0 + 1) (by omega) (by omega),
      Ladder.seg_congr (0 + 1) k fun i h1 h2 => h i (by omega) (by omega)]

/- The first difference in the states shows in the word. -/
private theorem Valid.word_ne (V : Λ.Valid D n r) (H : D.RootData n r) (hr : 2 ≤ r)
    {s s' : ℕ → Bool} {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) (hs : s j = false) (hs' : s' j = true)
    (heq : ∀ i, 1 ≤ i → i < j → s i = s' i) : Λ.word s ≠ Λ.word s' := by
  intro hw
  have h := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  set b := Λ.b j with hb
  have hbR : b ∈ D.Root r := V.root j hj1 hj
  have hnot : ∀ {c : Word}, c ∈ D.Root r → ∀ k, 1 ≤ k → k ≤ r - 1 → c ∉ D.Root k :=
    fun hc k _ hk hck => Set.disjoint_left.mp (hR.disjoint k (by omega)) hck hc
  have hmem := V.word_mem h hR (by omega) s
  have hinv : FreeGroup.invRev (FreeGroup.invRev b) = b := FreeGroup.invRev_invRev
  -- the two prefixes
  have hW : Λ.W (j - 1) (s' (j - 1)) true = Λ.W (j - 1) (s (j - 1)) true := by
    rcases Nat.eq_or_lt_of_le hj1 with h1 | h1
    · rw [← h1, Nat.sub_self, V.block_zero (s' 0), V.block_zero (s 0)]
    · rw [heq (j - 1) (by omega) (by omega)]
  have hflip := V.flip_stop (j - 1) (by omega) (s (j - 1))
  rw [show j - 1 + 1 = j by omega] at hflip
  rw [word_split s hj1 hj, word_split s' hj1 hj, hs, hs', hW,
    V.seg_congr (s := s) (s' := s') (k := j - 1) fun i h1 h2 => heq i h1 (by omega)] at hw
  rw [word_split s hj1 hj, hs,
    V.seg_congr (s := s) (s' := s') (k := j - 1) fun i h1 h2 => heq i h1 (by omega)] at hmem
  set X := Λ.seg s' 0 (j - 1)
  obtain ⟨X₀, hX₀⟩ := V.stop (j - 1) (by omega) (s (j - 1)) false
  obtain ⟨X₁, hX₁⟩ := V.stop (j - 1) (by omega) (s (j - 1)) true
  obtain ⟨Y₀, hY₀⟩ := V.start j hj1 hj false (s (j + 1))
  obtain ⟨Y₁, hY₁⟩ := V.start j hj1 hj true (s' (j + 1))
  rw [show j - 1 + 1 = j by omega] at hX₀ hX₁
  simp only [sideRoot, Bool.false_eq_true, ↓reduceIte, ← hb] at hX₀ hX₁ hY₀ hY₁
  set P := Λ.W (j - 1) (s (j - 1)) false
  set P' := Λ.W (j - 1) (s (j - 1)) true
  rw [hY₀, hY₁] at hw
  rw [hY₀] at hmem
  set T := Y₀ ++ Λ.seg s (j + 1) (Λ.t - j)
  set T' := Y₁ ++ Λ.seg s' (j + 1) (Λ.t - j)
  have hw' : P ++ (wpow b τ ++ T) = P' ++ (wpow (FreeGroup.invRev b) τ ++ T') := by
    refine List.append_cancel_left (as := X) ?_
    simpa only [T, T', List.append_assoc] using hw
  have hmem' : X ++ P ++ (wpow b τ ++ T) ∈ D.Can (r - 1) := by
    simpa only [T, List.append_assoc] using hmem
  unfold Equiv at hflip
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_wpow, ← hb] at hflip
  rcases List.append_eq_append_iff.mp hw' with ⟨g, hg1, hg2⟩ | ⟨g, hg1, hg2⟩
  · -- `P' = P g`
    refine no_two_ends h (c := b) (P₀ := X ++ X₀) (g := g) (T₁ := T) (T₂ := T')
      (M := n - Λ.K j) (hR.primitive b hbR) (hnot hbR) ?_ hg2 ?_
    · rw [hX₀] at hmem'; simpa only [List.append_assoc] using hmem'
    · rw [hg1, ← FreeGroup.mul_mk] at hflip
      have := (N_normal (D := D) (n := n) (r - 1)).conj_mem _ hflip (FreeGroup.mk P)⁻¹
      convert this using 1
      group
  · -- `P = P' g`
    refine no_two_ends h (c := FreeGroup.invRev b) (P₀ := X ++ X₁) (g := g) (T₁ := T') (T₂ := T)
      (M := n - Λ.K j) (hR.primitive _ (hR.inv b hbR)) (hnot (hR.inv b hbR)) ?_
      (by rw [hinv]; exact hg2) ?_
    · rw [List.append_assoc, hw', hX₁] at hmem'; simpa only [List.append_assoc] using hmem'
    · rw [hg1, ← FreeGroup.mul_mk] at hflip
      have h3 := (N_normal (D := D) (n := n) (r - 1)).conj_mem _
        ((D.N n (r - 1)).inv_mem hflip) (FreeGroup.mk P')⁻¹
      rw [← FreeGroup.inv_mk]
      convert h3 using 1
      group

/- **The word of a ladder determines the states of its sites.** -/
theorem Valid.word_injective (V : Λ.Valid D n r) (H : D.RootData n r) (hr : 2 ≤ r)
    {s s' : ℕ → Bool} (hw : Λ.word s = Λ.word s') : ∀ j, 1 ≤ j → j ≤ Λ.t → s j = s' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj1 hj
    have heq : ∀ i, 1 ≤ i → i < j → s i = s' i := fun i h1 h2 => ih i h2 h1 (by omega)
    cases hs : s j <;> cases hs' : s' j
    · rfl
    · exact absurd hw (V.word_ne H hr hj1 hj hs hs' heq)
    · exact absurd hw.symm (V.word_ne H hr hj1 hj hs' hs fun i h1 h2 => (heq i h1 h2).symm)
    · rfl

/- What the turn of the site before a block (`s = true`) multiplies the block with. -/
def turnStart (b : Word) (K : ℕ) (s : Bool) : Word := if s then FreeGroup.invRev (wpow b K) else []

/- The four blocks between two sites from one of them. -/
theorem Valid.block_equiv (V : Λ.Valid D n r) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < Λ.t) (s s' : Bool) :
    D.Equiv n (r - 1) (Λ.W j s s') (turnStart (Λ.b j) (Λ.K j) s ++ Λ.W j false false ++
      turnStart (Λ.b (j + 1)) (n - Λ.K (j + 1)) s') := by
  have h1 := V.flip_start j hj1 hj.le
  have h2 := V.flip_stop j hj
  cases s <;> cases s' <;>
    simp only [turnStart, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  · exact equiv_of_mk_eq rfl
  · exact h2 false
  · exact h1 false
  · refine equiv_trans (h1 true) ?_
    have h3 := h2 false
    unfold Equiv at h3 ⊢
    simp only [← FreeGroup.mul_mk] at h3 ⊢
    have h4 := (N_normal (D := D) (n := n) (r - 1)).conj_mem _ h3
      (FreeGroup.mk (FreeGroup.invRev (wpow (Λ.b j) (Λ.K j))))
    convert h4 using 1
    group

/- The blocks before the first site from one of them. -/
theorem Valid.block_equiv_zero (V : Λ.Valid D n r) (ht : 1 ≤ Λ.t) (s s' : Bool) :
    D.Equiv n (r - 1) (Λ.W 0 s s') (Λ.W 0 false false ++
      turnStart (Λ.b 1) (n - Λ.K 1) s') := by
  rw [V.block_zero s]
  cases s' <;> simp only [turnStart, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · exact equiv_of_mk_eq rfl
  · exact V.flip_stop 0 ht false

/- **The blocks between two sites are determined by one of them.** -/
theorem Valid.block_eq {Λ' : Ladder} (V : Λ.Valid D n r) (V' : Λ'.Valid D n r)
    (H : D.RootData n r) (hr : 2 ≤ r) {j j' : ℕ} (hj1 : 1 ≤ j) (hj : j < Λ.t) (hj1' : 1 ≤ j')
    (hj' : j' < Λ'.t) (hb : Λ.b j = Λ'.b j') (hb1 : Λ.b (j + 1) = Λ'.b (j' + 1))
    (hK : Λ.K j = Λ'.K j') (hK1 : Λ.K (j + 1) = Λ'.K (j' + 1))
    (h0 : Λ.W j false false = Λ'.W j' false false) (s s' : Bool) :
    Λ.W j s s' = Λ'.W j' s s' := by
  have h := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hnot : ∀ {c : Word}, c ∈ D.Root r → ∀ k, 1 ≤ k → k ≤ r - 1 → c ∉ D.Root k :=
    fun hc k _ hk hck => Set.disjoint_left.mp (hR.disjoint k (by omega)) hck hc
  have hbR := sideRoot_mem hR (V.root j hj1 hj.le) s
  have hcR := sideRoot_mem hR (V.root (j + 1) (by omega) hj) s'
  obtain ⟨L, R, hLR, -, -⟩ := V.factor j hj.le s s'
  obtain ⟨L', R', hLR', -, -⟩ := V'.factor j' hj'.le s s'
  obtain ⟨Y, hY⟩ := V.start j hj1 hj.le s s'
  obtain ⟨Y', hY'⟩ := V'.start j' hj1' hj'.le s s'
  obtain ⟨X, hX⟩ := V.stop j hj s s'
  obtain ⟨X', hX'⟩ := V'.stop j' hj' s s'
  rw [← hb] at hY'
  rw [← hb1] at hX'
  refine factor_unique h (hR.primitive _ hbR) (hnot hbR) (hR.primitive _ hcR) (hnot hcR) hLR hLR'
    hY hY' hX hX' (equiv_trans (V.block_equiv hj1 hj s s') ?_)
  rw [hb, hb1, hK, hK1, h0]
  exact equiv_symm (V'.block_equiv hj1' hj' s s')

/- The blocks before the first site are determined by one of them. -/
theorem Valid.block_eq_zero {Λ' : Ladder} (V : Λ.Valid D n r) (V' : Λ'.Valid D n r)
    (H : D.RootData n r) (hr : 2 ≤ r) (ht : 1 ≤ Λ.t) (ht' : 1 ≤ Λ'.t) (hb1 : Λ.b 1 = Λ'.b 1)
    (hK1 : Λ.K 1 = Λ'.K 1) (h0 : Λ.W 0 false false = Λ'.W 0 false false) (s s' : Bool) :
    Λ.W 0 s s' = Λ'.W 0 s s' := by
  have h := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hnot : ∀ {c : Word}, c ∈ D.Root r → ∀ k, 1 ≤ k → k ≤ r - 1 → c ∉ D.Root k :=
    fun hc k _ hk hck => Set.disjoint_left.mp (hR.disjoint k (by omega)) hck hc
  have hcR := sideRoot_mem hR (V.root 1 le_rfl ht) s'
  obtain ⟨L, R, hLR, hL, -⟩ := V.factor 0 (by omega) s s'
  obtain ⟨L', R', hLR', hL', -⟩ := V'.factor 0 (by omega) s s'
  rw [hL rfl, List.nil_append] at hLR
  rw [hL' rfl, List.nil_append] at hLR'
  obtain ⟨X, hX⟩ := V.stop 0 (by omega) s s'
  obtain ⟨X', hX'⟩ := V'.stop 0 (by omega) s s'
  simp only [Nat.zero_add] at hX hX'
  rw [← hb1] at hX'
  refine prefix_unique h (hR.primitive _ hcR) (hnot hcR) hLR hLR' hX hX'
    (equiv_trans (V.block_equiv_zero ht s s') ?_)
  rw [hb1, hK1, h0]
  exact equiv_symm (V'.block_equiv_zero ht' s s')

/- Two sites with the same blocks around them have the same measures. -/
theorem site_congr {Λ' : Ladder} {j j' : ℕ} (hb : Λ.b j = Λ'.b j')
    (h1 : ∀ s s', Λ.W (j - 1) s s' = Λ'.W (j' - 1) s s') (h2 : ∀ s s', Λ.W j s s' = Λ'.W j' s s') :
    Λ.site j = Λ'.site j' := by
  unfold site
  simp only [hb, h1, h2]

/- The state in which no site is turned. -/
abbrev present : ℕ → Bool := fun _ => false

/- The present word up to block `j` is the present segment of the blocks before it, followed by the
present block `j`. -/
theorem pre_present_eq (Λ : Ladder) (j : ℕ) :
    Λ.pre present j = Λ.seg present 0 j ++ Λ.W j false false := Λ.pre_eq_append present j

/- The word of the ladder with only site `j` turned, cut at that site. -/
theorem word_update_split {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    Λ.word (Function.update present j true) = Λ.seg present 0 (j - 1) ++
      Λ.W (j - 1) false true ++ Λ.W j true false ++ Λ.seg present (j + 1) (Λ.t - j) := by
  rw [word_split _ hj1 hj, Ladder.seg_congr 0 (j - 1) fun i _ h2 =>
      Function.update_of_ne (by omega) _ _,
    Ladder.seg_congr (j + 1) (Λ.t - j) fun i h1 _ => Function.update_of_ne (by omega) _ _,
    Function.update_of_ne (by omega : j - 1 ≠ j), Function.update_self,
    Function.update_of_ne (by omega : j + 1 ≠ j)]

/- **The ladder of a word with the local cut rule**: the sites are the maximal occurrences of
measure at least `6 τ + 4`, each is cut `3 τ + 2` periods after its start, and all `K j` are the
same number `K₀`. -/
structure IsCut (D : Data) (n r K₀ : ℕ) (A : Word) (Λ : Ladder) : Prop where
  good : Λ.Good D n r
  word : Λ.word present = A
  K_eq : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j = K₀
  cut : ∀ j, 1 ≤ j → j ≤ Λ.t → ∃ L u R, A = L ++ (wpow (Λ.b j) (3 * τ + 2) ++ u) ++ R ∧
    D.MaxOcc r L (wpow (Λ.b j) (3 * τ + 2) ++ u) R ∧
    IsFracPowOf (wpow (Λ.b j) (3 * τ + 2) ++ u) (Λ.b j) ∧
    (6 * τ + 4) * (Λ.b j).length ≤ (wpow (Λ.b j) (3 * τ + 2) ++ u).length ∧
    Λ.pre present (j - 1) = L ++ wpow (Λ.b j) (3 * τ + 2)
  all : ∀ L u R b, A = L ++ u ++ R → D.MaxOcc r L u R → b ∈ D.Root r → IsFracPowOf u b →
    (6 * τ + 4) * b.length ≤ u.length → ∃ j, 1 ≤ j ∧ j ≤ Λ.t ∧ Λ.b j = b ∧
      Λ.pre present (j - 1) = L ++ wpow b (3 * τ + 2)

/- The cuts of a ladder follow each other. -/
theorem Valid.pre_length_lt (V : Λ.Valid D n r) (hR : D.RootsOK r) (s : ℕ → Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) : (Λ.pre s (j - 1)).length < (Λ.pre s j).length := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [Nat.add_sub_cancel, pre, List.length_append]
  obtain ⟨Y, hY⟩ := V.start (i + 1) hj1 hj (s (i + 1)) (s (i + 2))
  have h1 := List.length_pos_iff.mpr
    (hR.primitive _ (sideRoot_mem hR (V.root (i + 1) hj1 hj) (s (i + 1)))).2.1
  rw [hY, List.length_append, wpow_length]
  have := Nat.mul_pos (show 0 < τ by simp [τ]) h1
  omega

/- The beginnings of the word at later sites are longer. -/
theorem Valid.pre_length_strictMono (V : Λ.Valid D n r) (hR : D.RootsOK r) (s : ℕ → Bool) :
    ∀ {i j : ℕ}, i < j → j ≤ Λ.t → (Λ.pre s i).length < (Λ.pre s j).length := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun hj => V.pre_length_lt hR s (Nat.succ_pos i) hj
  | succ j hij ih =>
    exact fun hj => (ih (by omega)).trans (V.pre_length_lt hR s (Nat.succ_pos j) hj)

/- The beginnings of the word at earlier sites are beginnings of those at later ones. -/
theorem pre_prefix (s : ℕ → Bool) : ∀ {i j : ℕ}, i ≤ j → Λ.pre s i <+: Λ.pre s j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (by rw [pre]; exact List.prefix_append _ _)

/- The sites after site `j`, the nearest one first. -/
noncomputable def rights (Λ : Ladder) (j : ℕ) : List Site :=
  (List.range' (j + 1) (Λ.t - j)).map fun i => (Λ.site i).toSite

/- The sites before site `j`, the nearest one first and with the roles of left and right
exchanged. -/
noncomputable def lefts (Λ : Ladder) (j : ℕ) : List Site :=
  ((List.range' 1 (j - 1)).map fun i => (Λ.site i).toSite.mirror).reverse

/- **What the choice of winner sides has to satisfy to be local**: `st Λ j` is the winner state of
site `j` of the ladder `Λ`. It is a side that is not longer than the other one, and it depends only
on the root, the cut and the measures of the site and on the certified states of its neighbours. -/
structure LocalRule (lam₁ lam₂ : ℚ) (st : Ladder → ℕ → Bool) : Prop where
  notLonger : ∀ Λ j, NotLonger lam₁ lam₂ (Λ.lefts j) (Λ.site j).toSite (Λ.rights j) (st Λ j)
  congr : ∀ Λ Λ' j j', Λ.b j = Λ'.b j' → Λ.K j = Λ'.K j' → Λ.site j = Λ'.site j' →
    (∀ s, Certified lam₁ lam₂ (Λ.lefts j) s ↔ Certified lam₁ lam₂ (Λ'.lefts j') s) →
    (∀ s, Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j') s) →
      st Λ j = st Λ' j'
  /-- A site that ignores its right neighbour does not depend on the sites after it. -/
  congr_rightFree : ∀ Λ Λ' j j', RightFree (Λ.site j).toSite → Λ.b j = Λ'.b j' →
    Λ.K j = Λ'.K j' → Λ.site j = Λ'.site j' →
    (∀ s, Certified lam₁ lam₂ (Λ.lefts j) s ↔ Certified lam₁ lam₂ (Λ'.lefts j') s) →
      st Λ j = st Λ' j'
  /-- A site that ignores its left neighbour does not depend on the sites before it. -/
  congr_leftFree : ∀ Λ Λ' j j', RightFree (Λ.site j).toSite.mirror → Λ.b j = Λ'.b j' →
    Λ.K j = Λ'.K j' → Λ.site j = Λ'.site j' →
    (∀ s, Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j') s) →
      st Λ j = st Λ' j'

end Ladder

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
