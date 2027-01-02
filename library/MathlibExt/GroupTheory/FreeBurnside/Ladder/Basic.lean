/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Flip
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Chain
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.AroundPower
import Mathlib.Tactic

/-!
# Ladders of long occurrences

A ladder describes all words obtained from one canonical word of rank `r - 1` by turning any set of
its long occurrences of rank `r` (compare Section 4.7 of Atkarskaya, Rips and Tent,
arXiv:2303.15997v5). Each long occurrence is a site, cut at a point inside its power; a second cut
on the other side of its relator carries the inverse power. Between two consecutive sites there are
four blocks, one for each pair of states of the two sites, and the word for given states is the
concatenation of the blocks. Turning a site changes the two blocks next to it and nothing else.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- The root on side `s` of a site with root `b`: `b` itself, or `b⁻¹` on the other side of its
relator. -/
def sideRoot (b : Word) (s : Bool) : Word := if s then FreeGroup.invRev b else b

/- A ladder: `t` sites `1, …, t` with roots `b j` and integers `K j`, and blocks `W j s s'`
(`j ≤ t`) between site `j` in the state `s` and site `j + 1` in the state `s'`. -/
structure Ladder where
  t : ℕ
  b : ℕ → Word
  K : ℕ → ℕ
  W : ℕ → Bool → Bool → Word

namespace Ladder

variable (Λ : Ladder)

/- The word up to block `j` for the states `s` of the sites. -/
def pre (s : ℕ → Bool) : ℕ → Word
  | 0 => Λ.W 0 (s 0) (s 1)
  | j + 1 => pre s j ++ Λ.W (j + 1) (s (j + 1)) (s (j + 2))

/- The word for the states `s` of the sites. -/
def word (s : ℕ → Bool) : Word := Λ.pre s Λ.t

/- What a ladder of rank `r` needs: roots of rank `r`; blocks that start and end with `τ`-th powers
of the roots of their sites, are factors of canonical words of rank `r - 1` (the first a prefix, the
last a suffix), and change by `b ^ (-K)` and `b ^ (-(n - K))` when a site turns, with `K ≤ n`. The
first and the last block do not depend on the states `0` and `t + 1`. -/
structure Valid (D : Data) (n r : ℕ) (Λ : Ladder) : Prop where
  root : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.b j ∈ D.Root r
  start : ∀ j, 1 ≤ j → j ≤ Λ.t → ∀ s s', ∃ Y, Λ.W j s s' = wpow (sideRoot (Λ.b j) s) τ ++ Y
  stop : ∀ j, j < Λ.t → ∀ s s', ∃ X, Λ.W j s s' = X ++ wpow (sideRoot (Λ.b (j + 1)) s') τ
  factor : ∀ j ≤ Λ.t, ∀ s s', ∃ L R, L ++ Λ.W j s s' ++ R ∈ D.Can (r - 1) ∧ (j = 0 → L = []) ∧
    (j = Λ.t → R = [])
  K_le : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j ≤ n
  first : ∀ s', Λ.W 0 true s' = Λ.W 0 false s'
  last : ∀ s, Λ.W Λ.t s true = Λ.W Λ.t s false
  flip_start : ∀ j, 1 ≤ j → j ≤ Λ.t → ∀ s', D.Equiv n (r - 1) (Λ.W j true s')
    (FreeGroup.invRev (wpow (Λ.b j) (Λ.K j)) ++ Λ.W j false s')
  flip_stop : ∀ j, j < Λ.t → ∀ s, D.Equiv n (r - 1) (Λ.W j s true)
    (Λ.W j s false ++ FreeGroup.invRev (wpow (Λ.b (j + 1)) (n - Λ.K (j + 1))))

variable {Λ}

/- Both side roots of a root are roots. -/
theorem sideRoot_mem (hR : D.RootsOK r) {b : Word} (hb : b ∈ D.Root r) (s : Bool) :
    sideRoot b s ∈ D.Root r := by
  cases s
  · exact hb
  · exact hR.inv b hb

/- The words of a ladder are canonical of rank `r - 1`. -/
private theorem Valid.pre_mem (V : Λ.Valid D n r) (h : D.IH n (r - 1)) (hR : D.RootsOK r)
    (hr : 1 ≤ r)
    (s : ℕ → Bool) : ∀ j ≤ Λ.t, ∃ R, Λ.pre s j ++ R ∈ D.Can (r - 1) ∧ (j = Λ.t → R = []) := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨L, R, hLR, hL, hR'⟩ := V.factor 0 hj (s 0) (s 1)
    rw [hL rfl, List.nil_append] at hLR
    exact ⟨R, hLR, hR'⟩
  | succ j ih =>
    intro hj
    obtain ⟨R, hpre, -⟩ := ih (by omega)
    set c := sideRoot (Λ.b (j + 1)) (s (j + 1)) with hc
    have hcR : c ∈ D.Root r := sideRoot_mem hR (V.root (j + 1) (by omega) hj) _
    have hcp : Primitive c := hR.primitive c hcR
    have hcnot : ∀ k, 1 ≤ k → k ≤ r - 1 → c ∉ D.Root k := fun k _ hk hck =>
      Set.disjoint_left.mp (hR.disjoint k (by omega)) hck hcR
    obtain ⟨L', R', hLR', -, hR''⟩ := V.factor (j + 1) hj (s (j + 1)) (s (j + 2))
    obtain ⟨Y, hY⟩ := V.start (j + 1) (by omega) hj (s (j + 1)) (s (j + 2))
    -- the word up to block `j` ends with `c ^ τ`
    obtain ⟨X, hX⟩ : ∃ X, Λ.pre s j = X ++ wpow c τ := by
      obtain ⟨X₀, hX₀⟩ := V.stop j (by omega) (s j) (s (j + 1))
      cases j with
      | zero => exact ⟨X₀, by rw [pre, hX₀]⟩
      | succ j => exact ⟨pre Λ s j ++ X₀, by rw [pre, hX₀, List.append_assoc]⟩
    have h1 : X ++ wpow c τ ++ R ∈ D.Can (r - 1) := by rwa [← hX]
    have h2 : L' ++ wpow c τ ++ (Y ++ R') ∈ D.Can (r - 1) := by
      rw [hY] at hLR'; simpa only [List.append_assoc] using hLR'
    have h3 := h.periodic c X R L' (Y ++ R') hcp hcnot h1 h2 (τ + τ) (by omega)
    refine ⟨R', ?_, fun ht => hR'' ht⟩
    rw [pre, hX, hY, ← hc]
    rw [wpow_add] at h3
    simpa only [List.append_assoc] using h3

/- The blocks `a, …, a + k - 1` for the states `s`. -/
def seg (s : ℕ → Bool) (a : ℕ) : ℕ → Word
  | 0 => []
  | k + 1 => Λ.W a (s a) (s (a + 1)) ++ seg s (a + 1) k

/- A segment of the word of a ladder is cut into two segments. -/
theorem seg_add (s : ℕ → Bool) : ∀ (a k m : ℕ), Λ.seg s a (k + m) = Λ.seg s a k ++ Λ.seg s (a + k) m
  | a, 0, m => by simp [seg]
  | a, k + 1, m => by
    rw [show k + 1 + m = (k + m) + 1 by omega, seg, seg_add s (a + 1) k m, seg,
      show a + 1 + k = a + (k + 1) by omega, List.append_assoc]

/- A segment depends only on the states of its sites. -/
theorem seg_congr {s s' : ℕ → Bool} : ∀ (a k : ℕ), (∀ i, a ≤ i → i ≤ a + k → s i = s' i) →
    Λ.seg s a k = Λ.seg s' a k
  | a, 0, _ => rfl
  | a, k + 1, h => by
    rw [seg, seg, h a le_rfl (by omega), h (a + 1) (by omega) (by omega),
      seg_congr (a + 1) k fun i h1 h2 => h i (by omega) (by omega)]

/- The beginnings of the word of a ladder are segments. -/
theorem pre_eq_seg (s : ℕ → Bool) : ∀ j, Λ.pre s j = Λ.seg s 0 (j + 1)
  | 0 => by simp [pre, seg]
  | j + 1 => by
    rw [pre, pre_eq_seg s j, seg_add s 0 (j + 1) 1]
    simp [seg]

/- The word up to block `j` is the segment of the blocks before it, followed by block `j`. -/
theorem pre_eq_append (Λ : Ladder) (s : ℕ → Bool) (j : ℕ) :
    Λ.pre s j = Λ.seg s 0 j ++ Λ.W j (s j) (s (j + 1)) := by
  rw [pre_eq_seg, seg_add]
  simp only [seg, List.append_nil, Nat.zero_add]

/- The word for the states `s`, cut at site `j`: the blocks before it, the two blocks next to it,
and the blocks after it. -/
theorem word_split (s : ℕ → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    Λ.word s = Λ.seg s 0 (j - 1) ++ Λ.W (j - 1) (s (j - 1)) (s j) ++ Λ.W j (s j) (s (j + 1)) ++
      Λ.seg s (j + 1) (Λ.t - j) := by
  rw [word, pre_eq_seg, show Λ.t + 1 = (j - 1) + (1 + 1 + (Λ.t - j)) by omega, seg_add, seg_add,
    seg_add]
  simp only [seg, List.append_nil, List.append_assoc, show 0 + (j - 1) = j - 1 by omega,
    show j - 1 + 1 = j by omega, show j - 1 + 1 + 1 = j + 1 by omega]

/- The word of a ladder is the word up to a cut followed by the rest. -/
theorem word_eq_pre_append (s : ℕ → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    Λ.word s = Λ.pre s (j - 1) ++ (Λ.W j (s j) (s (j + 1)) ++ Λ.seg s (j + 1) (Λ.t - j)) := by
  rw [word_split s hj1 hj, pre_eq_append, Nat.sub_add_cancel hj1]
  simp only [List.append_assoc]

/- **The words of a ladder are canonical** of rank `r - 1`. -/
theorem Valid.word_mem (V : Λ.Valid D n r) (h : D.IH n (r - 1)) (hR : D.RootsOK r) (hr : 1 ≤ r)
    (s : ℕ → Bool) : Λ.word s ∈ D.Can (r - 1) := by
  obtain ⟨R, hR', hnil⟩ := V.pre_mem h hR hr s Λ.t le_rfl
  rw [hnil rfl, List.append_nil] at hR'
  exact hR'

private theorem mem_of_two {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    {P Q X X₀ Y Y₀ c₁ c₂ : G} (h₁ : X * (X₀ * c₁)⁻¹ ∈ N) (h₂ : Y * (c₂ * Y₀)⁻¹ ∈ N) :
    P * X * Y * Q * (P * X₀ * (c₁ * c₂) * Y₀ * Q)⁻¹ ∈ N := by
  have g1 := hN.conj_mem _ h₂ (P * X)
  have g2 := hN.conj_mem _ h₁ P
  convert N.mul_mem g1 g2 using 1
  group

/- **Turning a site.** Changing the state of site `j` inserts the inverse `n`-th power of its root
at its cut, modulo the relators of ranks at most `r - 1`. -/
theorem Valid.equiv_flip (V : Λ.Valid D n r) (s : ℕ → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    D.Equiv n (r - 1) (Λ.word (Function.update s j (!s j)))
      (Λ.seg s 0 (j - 1) ++ Λ.W (j - 1) (s (j - 1)) (s j) ++
        FreeGroup.invRev (wpow (sideRoot (Λ.b j) (s j)) n) ++ Λ.W j (s j) (s (j + 1)) ++
          Λ.seg s (j + 1) (Λ.t - j)) := by
  set s' := Function.update s j (!s j) with hs'
  have e1 : Λ.seg s' 0 (j - 1) = Λ.seg s 0 (j - 1) :=
    seg_congr _ _ fun i _ h2 => Function.update_of_ne (by omega) _ _
  have e2 : Λ.seg s' (j + 1) (Λ.t - j) = Λ.seg s (j + 1) (Λ.t - j) :=
    seg_congr _ _ fun i h1 _ => Function.update_of_ne (by omega) _ _
  have e3 : s' (j - 1) = s (j - 1) := Function.update_of_ne (by omega) _ _
  have e4 : s' (j + 1) = s (j + 1) := Function.update_of_ne (by omega) _ _
  have e5 : s' j = !s j := Function.update_self ..
  rw [word_split s' hj1 hj, e1, e2, e3, e4, e5]
  have hl := V.flip_stop (j - 1) (by omega) (s (j - 1))
  have hr := V.flip_start j hj1 hj (s (j + 1))
  rw [show j - 1 + 1 = j by omega] at hl
  have hK := V.K_le j hj1 hj
  have hNn := N_normal (D := D) (n := n) (r - 1)
  unfold Equiv at hl hr ⊢
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_wpow] at hl hr ⊢
  have hpow : FreeGroup.mk (Λ.b j) ^ n =
      FreeGroup.mk (Λ.b j) ^ (n - Λ.K j) * FreeGroup.mk (Λ.b j) ^ Λ.K j := by
    rw [← pow_add, Nat.sub_add_cancel hK]
  cases hsj : s j
  · -- from `false` to `true`
    have := mem_of_two hNn (P := FreeGroup.mk (Λ.seg s 0 (j - 1)))
      (Q := FreeGroup.mk (Λ.seg s (j + 1) (Λ.t - j))) hl hr
    simp only [Bool.not_false, sideRoot, Bool.false_eq_true, ↓reduceIte]
    convert this using 2
    rw [hpow]
    group
  · -- from `true` to `false`
    have h1 := (D.N n (r - 1)).inv_mem hl
    have h2 := (hNn.conj_mem _ ((D.N n (r - 1)).inv_mem hr) (FreeGroup.mk (Λ.b j) ^ Λ.K j))
    have := mem_of_two hNn (P := FreeGroup.mk (Λ.seg s 0 (j - 1)))
      (Q := FreeGroup.mk (Λ.seg s (j + 1) (Λ.t - j)))
      (X := FreeGroup.mk (Λ.W (j - 1) (s (j - 1)) false))
      (X₀ := FreeGroup.mk (Λ.W (j - 1) (s (j - 1)) true))
      (c₁ := FreeGroup.mk (Λ.b j) ^ (n - Λ.K j))
      (Y := FreeGroup.mk (Λ.W j false (s (j + 1))))
      (Y₀ := FreeGroup.mk (Λ.W j true (s (j + 1))))
      (c₂ := FreeGroup.mk (Λ.b j) ^ Λ.K j) (by convert h1 using 1; group)
      (by convert h2 using 1; group)
    simp only [Bool.not_true, sideRoot, ↓reduceIte, ← FreeGroup.inv_mk, inv_pow, inv_inv]
    convert this using 2
    rw [hpow]

/- **Turning a site is a turn**: the words of a ladder for states that differ at one site are
connected by a turn of rank `r` of measure at least `τ`. -/
theorem Valid.turnStep_flip (V : Λ.Valid D n r) (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r)
    (s : ℕ → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    D.TurnStep n r τ (Λ.word s) (Λ.word (Function.update s j (!s j))) := by
  have h := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  set c := sideRoot (Λ.b j) (s j) with hc
  have hcR : c ∈ D.Root r := sideRoot_mem hR (V.root j hj1 hj) _
  obtain ⟨X₀, hX₀⟩ := V.stop (j - 1) (by omega) (s (j - 1)) (s j)
  rw [show j - 1 + 1 = j by omega] at hX₀
  obtain ⟨Y₀, hY₀⟩ := V.start j hj1 hj (s j) (s (j + 1))
  rw [← hc] at hX₀ hY₀
  have hw : IsFracPowOf (wpow c τ ++ wpow c τ) c := ⟨τ + τ, by rw [wpow_add]⟩
  have hlen : (τ + 1) * c.length ≤ (wpow c τ ++ wpow c τ).length := by
    rw [List.length_append, wpow_length]; simp only [τ]; omega
  have hX : FreeGroup.mk (wpow c τ ++ FreeGroup.invRev (wpow c n) ++ wpow c τ) =
      (FreeGroup.mk c ^ n)⁻¹ * FreeGroup.mk (wpow c τ ++ wpow c τ) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_wpow, ← zpow_natCast]
    group
  have hstep := H.turnStep_of_occurrence hn hr (P := Λ.seg s 0 (j - 1) ++ X₀)
    (Q := Y₀ ++ Λ.seg s (j + 1) (Λ.t - j)) hcR hw hlen (q := τ)
    (by rw [List.length_append, wpow_length]; push_cast; nlinarith) hX
  have e1 : Λ.seg s 0 (j - 1) ++ X₀ ++ (wpow c τ ++ wpow c τ) ++
      (Y₀ ++ Λ.seg s (j + 1) (Λ.t - j)) = Λ.word s := by
    rw [word_split s hj1 hj, hX₀, hY₀]; simp only [List.append_assoc]
  have e2 : D.can (r - 1) (Λ.seg s 0 (j - 1) ++ X₀ ++
      (wpow c τ ++ FreeGroup.invRev (wpow c n) ++ wpow c τ) ++
        (Y₀ ++ Λ.seg s (j + 1) (Λ.t - j))) = Λ.word (Function.update s j (!s j)) := by
    have e3 : Λ.seg s 0 (j - 1) ++ X₀ ++ (wpow c τ ++ FreeGroup.invRev (wpow c n) ++ wpow c τ) ++
        (Y₀ ++ Λ.seg s (j + 1) (Λ.t - j)) = Λ.seg s 0 (j - 1) ++ Λ.W (j - 1) (s (j - 1)) (s j) ++
          FreeGroup.invRev (wpow c n) ++ Λ.W j (s j) (s (j + 1)) ++ Λ.seg s (j + 1) (Λ.t - j) := by
      rw [hX₀, hY₀]; simp only [List.append_assoc]
    rw [e3, ← h.idempotent _ (V.word_mem h hR (by omega) _)]
    exact (h.equiv_iff _ _).mp (equiv_symm (V.equiv_flip s hj1 hj))
  rwa [e1, e2] at hstep

/- The data of site `j` for the chain lemmas: the lengths of the periodic parts on the two sides of
its cut, for the states of the site and its neighbours, and the length of its root. -/
noncomputable def site (Λ : Ladder) (j : ℕ) : SplitSite where
  y := fun l s => lext (sideRoot (Λ.b j) s) (Λ.W (j - 1) l s)
  x := fun s r => rext (sideRoot (Λ.b j) s) (Λ.W j s r)
  p := (Λ.b j).length

/- A good ladder: valid, with the bounds of the chain lemmas at each site, and such that neither
periodic end covers a block between two sites. -/
structure Good (D : Data) (n r : ℕ) (Λ : Ladder) : Prop extends Λ.Valid D n r where
  bounds : ∀ j, 1 ≤ j → j ≤ Λ.t → (Λ.site j).Bounds n τ (Λ.K j)
  separate : ∀ j, 1 ≤ j → j < Λ.t → ∀ s s',
    lext (sideRoot (Λ.b (j + 1)) s') (Λ.W j s s') < (Λ.W j s s').length ∧
      rext (sideRoot (Λ.b j) s) (Λ.W j s s') < (Λ.W j s s').length

end Ladder

/- A prefix of a power of `b` is a suffix of a power of the cyclic shift of `b` by its length. -/
private theorem suffix_wpow_rotate_of_prefix {b P : Word} (hb : b ≠ []) {N : ℕ}
    (hP : P <+: wpow b N) : ∃ M, P <:+ wpow (b.rotate P.length) M := by
  obtain ⟨k, b₁, b₂, hb12, -, rfl⟩ := exists_form_of_prefix_wpow hb hP
  have hrot : b.rotate (wpow b k ++ b₁).length = b₂ ++ b₁ := by
    rw [List.length_append, wpow_length, ← List.rotate_rotate,
      show k * b.length = b.length * k from Nat.mul_comm _ _, List.rotate_length_mul]
    conv_lhs => rw [hb12]
    rw [List.rotate_append_length_eq]
  rw [hrot]
  refine ⟨k + 1, b₂, ?_⟩
  rw [hb12, ← append_wpow_comm, wpow_succ', List.append_assoc]

namespace Ladder

variable {Λ : Ladder}

/- **The maximal occurrence at a cut.** If `P` ends and `Q` starts with `c ^ τ` for a root `c` of
rank `r`, the longest `c`-periodic suffix `v` of `P` and prefix `w` of `Q` form a maximal occurrence
`v w` in `P Q`. -/
private theorem maxOcc_cut (H : D.RootData n r) (hr : 1 ≤ r) (hn : τ + 1 ≤ n) {c P₀ v w Q₀ : Word}
    {N M : ℕ} (hc : c ∈ D.Root r) (hv : v <:+ wpow c N) (hw : w <+: wpow c M)
    (hvl : v.length = lext c (P₀ ++ v)) (hwl : w.length = rext c (w ++ Q₀))
    (hvτ : τ * c.length ≤ v.length) (hwτ : τ * c.length ≤ w.length) :
    D.MaxOcc r P₀ (v ++ w) Q₀ := by
  have hR := H.roots r hr le_rfl
  have hsc := H.small r hr le_rfl
  have hcp := hR.primitive c hc
  -- `v` ends with `c ^ τ`
  obtain ⟨v', hv'⟩ : ∃ v', v = v' ++ wpow c τ := by
    have h1 : wpow c τ <:+ wpow c N := by
      have hN : τ ≤ N := by
        by_contra h; push Not at h
        have := hv.length_le; rw [wpow_length] at this
        have : N * c.length < τ * c.length :=
          Nat.mul_lt_mul_of_pos_right h (List.length_pos_iff.mpr hcp.2.1)
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [wpow_add]; exact List.suffix_append _ _
    obtain ⟨v', hv'⟩ := List.suffix_of_suffix_length_le h1 hv (by rw [wpow_length]; exact hvτ)
    exact ⟨v', hv'.symm⟩
  have hfp : IsFracPowOf (wpow c τ ++ w) c := by
    obtain ⟨t, ht⟩ := hw
    exact ⟨τ + M, ⟨t, by rw [wpow_add, ← ht, List.append_assoc]⟩⟩
  have hlen : (τ + 1) * c.length ≤ (wpow c τ ++ w).length := by
    rw [List.length_append, wpow_length]
    have : τ ≥ 1 := by simp [τ]
    nlinarith
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hv
    obtain ⟨t, ht⟩ := hw
    obtain ⟨k, hk⟩ := exists_rotate_of_infix_wpow (a := c) (u := v ++ w) (m := N + M)
      ⟨s, t, by rw [wpow_add, ← hs, ← ht]; simp only [List.append_assoc]⟩
    exact ⟨c.rotate k, hR.rotate c hc k, hk⟩
  · rintro L₁ L₂ R₁ R₂ hL hQ hne ⟨b, hb, K, hK⟩
    have hb0 : b ≠ [] := (hR.primitive b hb).2.1
    have hpre : (L₂ ++ v') ++ (wpow c τ ++ w ++ R₂) <+: wpow b K := by
      rw [hv'] at hK; simpa only [List.append_assoc] using hK
    have h1 := isFracPowOf_rotate_of_prefix hpre
    have hcb : c = b.rotate (L₂ ++ v').length :=
      root_unique hr hn hsc hc (hR.rotate b hb _) hfp (h1.prefix (List.prefix_append _ _)) hlen
    have hlcb : c.length = b.length := by rw [hcb, List.length_rotate]
    rcases hne with hL2 | hR2
    · -- `L₂ v` would be a longer periodic suffix
      have h3 : L₂ ++ v <+: wpow b K := (List.prefix_append _ (w ++ R₂)).trans (by
        simpa only [List.append_assoc] using hK)
      obtain ⟨M', hM'⟩ := suffix_wpow_rotate_of_prefix hb0 h3
      have hrot : b.rotate (L₂ ++ v).length = c := by
        rw [hcb, hv', List.length_append, List.length_append, wpow_length, hlcb,
          List.length_append, ← Nat.add_assoc, Nat.add_comm _ (τ * b.length), ← List.rotate_rotate,
          show τ * b.length = b.length * τ from Nat.mul_comm _ _, List.rotate_length_mul]
      rw [hrot] at hM'
      have h4 := le_lext (P := P₀ ++ v) (v := L₂ ++ v)
        ⟨L₁, by rw [hL, List.append_assoc]⟩ hM'
      rw [← hvl, List.length_append] at h4
      exact hL2 (List.length_eq_zero_iff.mp (by omega))
    · -- `w R₂` would be a longer periodic prefix
      rw [← hcb] at h1
      obtain ⟨K', hK'⟩ := h1
      have hτK : τ ≤ K' := by
        by_contra h; push Not at h
        have h5 := hK'.length_le
        rw [wpow_length, List.length_append, List.length_append, wpow_length] at h5
        have : K' * c.length < τ * c.length :=
          Nat.mul_lt_mul_of_pos_right h (List.length_pos_iff.mpr hcp.2.1)
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hτK
      rw [wpow_add, List.append_assoc] at hK'
      have h6 := le_rext (Q := w ++ Q₀) (v := w ++ R₂)
        ((List.prefix_append_right_inj w).mpr ⟨R₁, hQ.symm⟩)
        ((List.prefix_append_right_inj _).mp hK')
      rw [← hwl, List.length_append] at h6
      exact hR2 (List.length_eq_zero_iff.mp (by omega))

/- **The occurrence at a site** (the split of its measure): in the word for the states `s`, the
maximal occurrence through the cut of site `j` has length `y + x`, the periodic parts of the two
blocks next to the cut. -/
theorem Good.site_occ (G : Λ.Good D n r) (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    (s : ℕ → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    ∃ L u R, Λ.word s = L ++ u ++ R ∧ D.MaxOcc r L u R ∧
      u.length = (Λ.site j).y (s (j - 1)) (s j) + (Λ.site j).x (s j) (s (j + 1)) ∧
        (∃ k, IsFracPowOf u ((sideRoot (Λ.b j) (s j)).rotate k)) ∧
          L.length + (Λ.site j).y (s (j - 1)) (s j) = (Λ.pre s (j - 1)).length := by
  have hR := H.roots r (by omega) le_rfl
  set c := sideRoot (Λ.b j) (s j) with hc
  have hcR : c ∈ D.Root r := sideRoot_mem hR (G.root j hj1 hj) _
  set Pb := Λ.W (j - 1) (s (j - 1)) (s j) with hPb
  set Qb := Λ.W j (s j) (s (j + 1)) with hQb
  have hlP : lext c (Λ.seg s 0 (j - 1) ++ Pb) = lext c Pb := by
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · rw [← h]; rfl
    · refine lext_append ?_
      have := (G.separate (j - 1) (by omega) (by omega) (s (j - 1)) (s j)).1
      rwa [show j - 1 + 1 = j by omega] at this
  have hrQ : rext c (Qb ++ Λ.seg s (j + 1) (Λ.t - j)) = rext c Qb := by
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h, Nat.sub_self]; simp [seg]
    · exact rext_append (G.separate j hj1 h (s j) (s (j + 1))).2
  obtain ⟨P₀, v, N, hP, hv, hvN⟩ := lext_spec c (Λ.seg s 0 (j - 1) ++ Pb)
  obtain ⟨w, Q₀, M, hQ, hw, hwM⟩ := rext_spec c (Qb ++ Λ.seg s (j + 1) (Λ.t - j))
  obtain ⟨X₀, hX₀⟩ := G.stop (j - 1) (by omega) (s (j - 1)) (s j)
  rw [show j - 1 + 1 = j by omega, ← hc, ← hPb] at hX₀
  obtain ⟨Y₀, hY₀⟩ := G.start j hj1 hj (s j) (s (j + 1))
  rw [← hc, ← hQb] at hY₀
  have hvτ : τ * c.length ≤ v.length := by
    have := le_lext (P := Λ.seg s 0 (j - 1) ++ Pb) (v := wpow c τ) (N := τ)
      ⟨Λ.seg s 0 (j - 1) ++ X₀, by rw [hX₀, List.append_assoc]⟩ (List.suffix_refl _)
    rw [wpow_length] at this; omega
  have hwτ : τ * c.length ≤ w.length := by
    have := le_rext (Q := Qb ++ Λ.seg s (j + 1) (Λ.t - j)) (v := wpow c τ) (N := τ)
      ⟨Y₀ ++ Λ.seg s (j + 1) (Λ.t - j), by rw [hY₀, List.append_assoc]⟩ (List.prefix_refl _)
    rw [wpow_length] at this; omega
  refine ⟨P₀, v ++ w, Q₀, ?_, maxOcc_cut H (by omega) (by simp only [τ]; omega) hcR hvN hwM
    (by rw [← hP]; exact hv) (by rw [← hQ]; exact hw) hvτ hwτ, ?_⟩
  · rw [word_split s hj1 hj, ← hPb, ← hQb]
    have e : Λ.seg s 0 (j - 1) ++ Pb ++ Qb ++ Λ.seg s (j + 1) (Λ.t - j) =
        (Λ.seg s 0 (j - 1) ++ Pb) ++ (Qb ++ Λ.seg s (j + 1) (Λ.t - j)) := by
      simp only [List.append_assoc]
    rw [e, hP, hQ]; simp only [List.append_assoc]
  · refine ⟨by rw [List.length_append, hv, hw, hlP, hrQ]; rfl, ?_, ?_⟩
    · obtain ⟨s₁, hs₁⟩ := hvN
      obtain ⟨t₁, ht₁⟩ := hwM
      exact exists_rotate_of_infix_wpow (m := N + M)
        ⟨s₁, t₁, by rw [wpow_add, ← hs₁, ← ht₁]; simp only [List.append_assoc]⟩
    · have e1 : Λ.pre s (j - 1) = Λ.seg s 0 (j - 1) ++ Pb := by
        rw [pre_eq_seg, show j - 1 + 1 = (j - 1) + 1 from rfl, seg_add]
        simp [seg, hPb, show 0 + (j - 1) = j - 1 by omega, show j - 1 + 1 = j by omega]
      have e2 := congrArg List.length hP
      rw [e1, e2, List.length_append, hv, hlP]
      rfl

end Ladder

/- Extending a word to the left does not shorten its periodic end. -/
theorem lext_le_lext_append (a L W : Word) : lext a W ≤ lext a (L ++ W) := by
  obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec a W
  rw [← hv]
  exact le_lext ⟨L ++ P₀, by rw [hP, List.append_assoc]⟩ hN

/- A factor `W[i, i + k)` of `W` as a word. -/
theorem infix_drop_take (W : Word) (i k : ℕ) : (W.drop i).take k <:+: W :=
  ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

/- **A periodic start does not reach far past a `τ`-free side** (for the far end of a flip): if
`W = Y₀ E u` with `E` free of `τ`-th powers modulo rank `r - 1` and `u` a periodic suffix of a root
`c'` of rank `r`, and the `c'`-periodic suffix of `W` is not all of `W`, then the periodic prefix
of `W` for a root `d` of rank `r` is shorter than `|Y₀| + (2 τ + 1) |d|`. -/
private theorem RootData.rext_lt_of_side (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {d c' Y₀ E u W : Word} {N : ℕ} (hd : d ∈ D.Root r) (hc' : c' ∈ D.Root r)
    (hW : W = Y₀ ++ E ++ u) (hE : D.FreeModRank τ (r - 1) E) (hu : u <:+ wpow c' N)
    (hul : c'.length ≤ u.length) (hlt : lext c' W < u.length + τ * c'.length)
    (hY₀ : τ * d.length ≤ Y₀.length) :
    rext d W < Y₀.length + (τ + τ + 1) * d.length := by
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have hdp := hR.primitive d hd
  have hd0 : 0 < d.length := List.length_pos_iff.mpr hdp.2.1
  have h2 : (τ + τ + 1) * d.length = τ * d.length + τ * d.length + d.length := by
    rw [add_mul, add_mul, one_mul]
  have h3 : (τ + 1) * d.length = τ * d.length + d.length := by rw [add_mul, one_mul]
  by_contra hge
  push Not at hge
  obtain ⟨z, W₀, M, hz, hzl, hzM⟩ := rext_spec d W
  have hWlen : W.length = Y₀.length + E.length + u.length := by
    rw [hW]; simp only [List.length_append]
  have hzle : z.length ≤ W.length := by rw [hz, List.length_append]; omega
  have hzW : z = W.take z.length := by rw [hz, List.take_left]
  -- `E` is short
  have hE' : E.length < τ * d.length := by
    by_contra hc
    push Not at hc
    set f := (W.drop Y₀.length).take (τ * d.length) with hf
    have hfE : f <:+: E := by
      have : W.drop Y₀.length = E ++ u := by rw [hW, List.append_assoc, List.drop_left]
      rw [hf, this, List.take_append_of_le_length hc]
      exact (List.take_prefix _ _).isInfix
    have hfz : f <:+: z := by
      have : f = (z.drop Y₀.length).take (τ * d.length) := by
        rw [hf, hzW, List.drop_take, List.take_take]
        congr 1
        omega
      rw [this]; exact infix_drop_take z _ _
    have hflen : f.length = τ * d.length := by
      rw [hf, List.length_take, List.length_drop]; omega
    obtain ⟨k, hk⟩ := eq_wpow_rotate_of_infix (by simp [τ]) (hfz.trans hzM.isInfix) hflen
    refine hE (d.rotate k) (hdp.rotate k) (fun j hj1 hj2 hj => ?_) (hk ▸ hfE)
    exact Set.disjoint_left.mp (hR.disjoint j (by omega)) (mem_root_of_rotate_mem
      (H.ih j hj1 hj2) hj) hd
  -- a long common part of `z` and `u`
  set g := (W.drop (Y₀.length + E.length)).take ((τ + 1) * d.length) with hg
  have hglen : g.length = (τ + 1) * d.length := by
    rw [hg, List.length_take, List.length_drop]
    omega
  have hgu : g <:+: u := by
    have : W.drop (Y₀.length + E.length) = u := by
      rw [hW, ← List.length_append, List.drop_left]
    rw [hg, this]; exact (List.take_prefix _ _).isInfix
  have hgz : g <:+: z := by
    have : g = (z.drop (Y₀.length + E.length)).take ((τ + 1) * d.length) := by
      rw [hg, hzW, List.drop_take, List.take_take]
      congr 1
      omega
    rw [this]; exact infix_drop_take z _ _
  obtain ⟨k₁, hk₁⟩ := exists_rotate_of_infix_wpow (hgu.trans hu.isInfix)
  obtain ⟨k₂, hk₂⟩ := exists_rotate_of_infix_wpow (hgz.trans hzM.isInfix)
  obtain ⟨k, hk⟩ := eq_rotate_of_common (by omega) (by simp only [τ]; omega) hsc hR hd hc' hk₁ hk₂
    (Or.inl hglen.ge)
  have hclen : c'.length = d.length := by rw [hk, List.length_rotate]
  -- then the two periodic ends merge
  have hlu : u.length ≤ lext c' W := le_lext (by rw [hW]; exact List.suffix_append _ _) hu
  have hlt' : lext c' W < W.length := by rw [hclen] at hlt; omega
  refine absurd (lext_eq_length_of_overlap (List.ne_nil_of_length_pos (by omega)) hzle ?_
    (hul.trans hlu) ?_) (Nat.ne_of_lt hlt')
  · rw [← hzW, hclen]
    exact (hasPeriod_flatten_replicate d M).infix hzM.isInfix
  · omega

/- **A periodic start stops before a periodic end of another root**: if `W = Y E u` with `u` a
periodic suffix of a root `c'` of rank `r` whose `c'`-periodic suffix in `W` is controlled, then the
periodic prefix of `W` for a root `d` of rank `r` with `τ |d| ≤ |Y|` is shorter than
`|Y| + |E| + (τ + 1) |c'|`. -/
private theorem RootData.rext_lt_of_run (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {d c' Y E u W : Word} {N : ℕ} (hd : d ∈ D.Root r) (hc' : c' ∈ D.Root r)
    (hW : W = Y ++ E ++ u) (hu : u <:+ wpow c' N) (hul : c'.length ≤ u.length)
    (hlt : lext c' W < u.length + τ * c'.length) (hY : τ * d.length ≤ Y.length) :
    rext d W < Y.length + E.length + (τ + 1) * c'.length := by
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have hc0 : 0 < c'.length := List.length_pos_iff.mpr (hR.primitive c' hc').2.1
  by_contra hge
  push Not at hge
  obtain ⟨z, W₀, M, hz, hzl, hzM⟩ := rext_spec d W
  have hWlen : W.length = Y.length + E.length + u.length := by
    rw [hW]; simp only [List.length_append]
  have hzle : z.length ≤ W.length := by rw [hz, List.length_append]; omega
  have hzW : z = W.take z.length := by rw [hz, List.take_left]
  set g := (W.drop (Y.length + E.length)).take ((τ + 1) * c'.length) with hg
  have hglen : g.length = (τ + 1) * c'.length := by
    rw [hg, List.length_take, List.length_drop]; omega
  have hgu : g <:+: u := by
    have : W.drop (Y.length + E.length) = u := by
      rw [hW, ← List.length_append, List.drop_left]
    rw [hg, this]; exact (List.take_prefix _ _).isInfix
  have hgz : g <:+: z := by
    have : g = (z.drop (Y.length + E.length)).take ((τ + 1) * c'.length) := by
      rw [hg, hzW, List.drop_take, List.take_take]
      congr 1
      omega
    rw [this]; exact infix_drop_take z _ _
  obtain ⟨k₁, hk₁⟩ := exists_rotate_of_infix_wpow (hgu.trans hu.isInfix)
  obtain ⟨k₂, hk₂⟩ := exists_rotate_of_infix_wpow (hgz.trans hzM.isInfix)
  obtain ⟨k, hk⟩ := eq_rotate_of_common (by omega) (by simp only [τ]; omega) hsc hR hd hc' hk₁ hk₂
    (Or.inr hglen.ge)
  have hclen : c'.length = d.length := by rw [hk, List.length_rotate]
  have hlu : u.length ≤ lext c' W := le_lext (by rw [hW]; exact List.suffix_append _ _) hu
  have hlt' : lext c' W < W.length := by rw [hclen] at hlt; omega
  refine absurd (lext_eq_length_of_overlap (List.ne_nil_of_length_pos hc0) hzle ?_
    (hul.trans hlu) ?_) (Nat.ne_of_lt hlt')
  · rw [← hzW, hclen]
    exact (hasPeriod_flatten_replicate d M).infix hzM.isInfix
  · have : (τ + 1) * c'.length = τ * c'.length + c'.length := by rw [add_mul, one_mul]
    omega

/- **Flipping the right end of a block.** Let `L W R` be canonical of rank `r - 1`, where `W`
starts with `d ^ (2 τ)` for a primitive word `d` that is no root of rank `< r`, and ends with a
periodic part of a root `c` of rank `r` that is at least `c ^ τ` and leaves `d ^ (2 τ)` alone. Then
`W` has a partner `W'` with `L W' R'` canonical: it starts with `d ^ τ`, ends with `(c⁻¹) ^ τ`, is
`W c ^ (-K)` modulo the relators of ranks `< r`, and the two periodic ends at the cut have together
length `K |c|`, up to less than `τ |c|`. -/
theorem RootData.flip_block_right (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {L W R c d Y : Word} {K : ℕ} (hc : c ∈ D.Root r) (hdR : d ∈ D.Root r)
    (hW : L ++ W ++ R ∈ D.Can (r - 1)) (hWd : W = wpow d (τ + τ) ++ Y)
    (hcτ : τ * c.length ≤ lext c W) (hsep : lext c W + (τ + τ) * d.length ≤ W.length)
    (hK : lext c W + (τ + τ) * c.length ≤ K * c.length) :
    ∃ W' R', L ++ W' ++ R' ∈ D.Can (r - 1) ∧ (∃ Y', W' = wpow d τ ++ Y') ∧
      (∃ X', W' = X' ++ wpow (FreeGroup.invRev c) τ) ∧
        D.Equiv n (r - 1) W' (W ++ FreeGroup.invRev (wpow c K)) ∧
          K * c.length < lext (FreeGroup.invRev c) W' + lext c W + τ * c.length ∧
            lext (FreeGroup.invRev c) W' + lext c W < K * c.length + τ * c.length ∧
              rext d W' < rext d W + (τ + τ + 1) * d.length ∧
                rext d W < rext d W' + (τ + τ + 1) * d.length ∧
                  rext d W' + K * c.length < W'.length + lext c W + (τ + τ + 1) * c.length ∧
                    ∃ Y₀ D₁ D₂ D₃ v β, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ W = Y₀ ++ D₁ ++ v ∧
                      W' = Y₀ ++ D₃ ++ β ∧ (∃ N, v <:+ wpow c N) ∧
                        D₂ ++ β <:+ wpow (FreeGroup.invRev c) K ∧ τ * d.length ≤ Y₀.length ∧
                          v.length = lext c W := by
  have hR := H.roots r (by omega) le_rfl
  have hd : Primitive d := hR.primitive d hdR
  have hdnot : ∀ k, 1 ≤ k → k ≤ r - 1 → d ∉ D.Root k := fun k _ hk hdk =>
    Set.disjoint_left.mp (hR.disjoint k (by omega)) hdk hdR
  have hcp := hR.primitive c hc
  have hc0 : 0 < c.length := List.length_pos_iff.mpr hcp.2.1
  have hd0 : 0 < d.length := List.length_pos_iff.mpr hd.2.1
  have hlt : lext c W < W.length := by
    have : 0 < (τ + τ) * d.length := Nat.mul_pos (by simp [τ]) hd0
    omega
  have hle : lext c (L ++ W) = lext c W := lext_append hlt
  obtain ⟨Lt, D₁, D₂, D₃, v, β, R', htri, hsplit, hv, ⟨Nv, hvN⟩, hD₂, hcan, hDβ, hlen, hmk, hβ1,
      hβ2⟩ := H.flip_end hr hc (P := L ++ W) (T := R) (K := K) hW (by rw [hle]; exact hcτ)
      (by
        rw [hle]
        have : (τ + 1) * c.length ≤ (τ + τ) * c.length :=
          Nat.mul_le_mul_right _ (by simp [τ])
        omega)
  rw [hle] at hv
  -- the triangle does not reach the first `τ` periods of `d`
  have hpW : Lt <+: L ++ W := ⟨D₁ ++ v, by rw [hsplit]; simp only [List.append_assoc]⟩
  have hdW : L ++ wpow d τ <+: L ++ W :=
    ⟨wpow d τ ++ Y, by rw [hWd, wpow_add]; simp only [List.append_assoc]⟩
  have hLtlen : Lt.length + D₁.length + v.length = L.length + W.length := by
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    omega
  have hLt : L.length + τ * d.length ≤ Lt.length := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := List.prefix_of_prefix_length_le hpW hdW
      (by rw [List.length_append, wpow_length]; omega)
    have h2 : L ++ wpow d (τ + τ) <+: Lt ++ D₁ :=
      List.prefix_of_prefix_length_le (l₃ := L ++ W)
        ⟨Y, by rw [hWd, List.append_assoc]⟩ ⟨v, by rw [hsplit]⟩
        (by rw [List.length_append, List.length_append, wpow_length]; omega)
    rw [wpow_add, ← List.append_assoc, ← hm, List.append_assoc] at h2
    have h3 : m ++ wpow d τ <+: D₁ := (List.prefix_append_right_inj Lt).mp h2
    exact htri.1 d hd hdnot ((List.suffix_append m _).isInfix.trans h3.isInfix)
  obtain ⟨Y₀, hY₀⟩ : L <+: Lt :=
    List.prefix_of_prefix_length_le (List.prefix_append L W) hpW (by omega)
  subst hY₀
  have hWsplit : W = Y₀ ++ D₁ ++ v := by
    refine List.append_cancel_left (as := L) ?_
    rw [hsplit]; simp only [List.append_assoc]
  have hdY : wpow d τ <+: Y₀ := by
    refine List.prefix_of_prefix_length_le
      (show wpow d τ <+: W from ⟨wpow d τ ++ Y, by rw [hWd, wpow_add, List.append_assoc]⟩)
      (show Y₀ <+: W from ⟨D₁ ++ v, by rw [hWsplit, List.append_assoc]⟩) ?_
    rw [wpow_length]; simp only [List.length_append] at hLt; omega
  obtain ⟨Y₁, hY₁⟩ := hdY
  have h2c : (τ + τ) * c.length = τ * c.length + τ * c.length := add_mul _ _ _
  have hβτ : τ * c.length < β.length := by omega
  have hβs : β <:+ wpow (FreeGroup.invRev c) K := (List.suffix_append D₂ β).trans hDβ
  have hτK : τ ≤ K := by
    by_contra h; push Not at h
    have : K * c.length < τ * c.length := Nat.mul_lt_mul_of_pos_right h hc0
    omega
  have hβend : wpow (FreeGroup.invRev c) τ <:+ β := by
    refine List.suffix_of_suffix_length_le ?_ hβs ?_
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hτK
      rw [wpow_add]; exact List.suffix_append _ _
    · rw [wpow_length, FreeGroup.invRev_length]; exact hβτ.le
  obtain ⟨X', hX'⟩ := hβend
  have hlow : β.length ≤ lext (FreeGroup.invRev c) (Y₀ ++ D₃ ++ β) :=
    le_lext (List.suffix_append _ _) hβs
  have hhigh : lext (FreeGroup.invRev c) (Y₀ ++ D₃ ++ β) < β.length + τ * c.length := by
    refine lt_of_le_of_lt ?_ hβ2
    have := lext_le_lext_append (FreeGroup.invRev c) L (Y₀ ++ D₃ ++ β)
    simpa only [List.append_assoc] using this
  -- the far end changes little
  have hτc : c.length ≤ τ * c.length := Nat.le_mul_of_pos_left _ (by simp [τ])
  have hY₀len : τ * d.length ≤ Y₀.length := by
    rw [← hY₁, List.length_append, wpow_length]; omega
  have hb1 := H.rext_lt_of_side hr hn (Y₀ := Y₀) (E := D₁) (u := v) (W := W) hdR hc hWsplit
    htri.1 hvN (by omega) (by rw [← hv]; omega) hY₀len
  have hb2 := H.rext_lt_of_side hr hn (Y₀ := Y₀) (E := D₃) (u := β) (W := Y₀ ++ D₃ ++ β) hdR
    (hR.inv c hc) rfl htri.2.2.1 hβs (by rw [FreeGroup.invRev_length]; omega)
    (by rw [FreeGroup.invRev_length]; exact hhigh) hY₀len
  have hfar : (rext d W < Y₀.length ∧ rext d (Y₀ ++ D₃ ++ β) = rext d W) ∨
      (Y₀.length ≤ rext d W ∧ Y₀.length ≤ rext d (Y₀ ++ D₃ ++ β)) := by
    rcases Nat.lt_or_ge (rext d Y₀) Y₀.length with h | h
    · left
      have e1 : rext d W = rext d Y₀ := by
        rw [hWsplit, List.append_assoc]; exact rext_append h
      have e2 : rext d (Y₀ ++ D₃ ++ β) = rext d Y₀ := by
        rw [List.append_assoc]; exact rext_append h
      exact ⟨by omega, by omega⟩
    · right
      obtain ⟨z, Q₀, M, hz, hzl, hzM⟩ := rext_spec d Y₀
      have hzY : z = Y₀ := by
        have := congrArg List.length hz
        rw [List.length_append] at this
        have h0 : Q₀ = [] := List.length_eq_zero_iff.mp (by have := rext_le d Y₀; omega)
        rw [hz, h0, List.append_nil]
      rw [hzY] at hzM
      exact ⟨le_rext ⟨D₁ ++ v, by rw [hWsplit, List.append_assoc]⟩ hzM,
        le_rext ⟨D₃ ++ β, by rw [List.append_assoc]⟩ hzM⟩
  have hpos : 0 < (τ + τ + 1) * d.length :=
    Nat.mul_pos (by simp [τ]) (List.length_pos_iff.mpr hd.2.1)
  -- the start stays away from the new end
  have hsepS := H.rext_lt_of_run hr hn (d := d) (c' := FreeGroup.invRev c) (Y := Y₀) (E := D₃)
    (u := β) (W := Y₀ ++ D₃ ++ β) hdR (hR.inv c hc) rfl hβs
    (by rw [FreeGroup.invRev_length]; omega) (by rw [FreeGroup.invRev_length]; exact hhigh) hY₀len
  rw [FreeGroup.invRev_length] at hsepS
  have h1c : (τ + 1) * c.length = τ * c.length + c.length := by rw [add_mul, one_mul]
  have hW'len : (Y₀ ++ D₃ ++ β).length = Y₀.length + D₃.length + β.length := by
    simp only [List.length_append]
  have hgen : rext d (Y₀ ++ D₃ ++ β) + K * c.length <
      (Y₀ ++ D₃ ++ β).length + lext c W + (τ + τ + 1) * c.length := by
    have e1 : (τ + τ + 1) * c.length = τ * c.length + τ * c.length + c.length := by ring
    rw [hW'len, e1]
    have h5 := hsepS
    rw [h1c] at h5
    omega
  refine ⟨Y₀ ++ D₃ ++ β, R', by simpa only [List.append_assoc] using hcan,
    ⟨Y₁ ++ D₃ ++ β, by rw [← hY₁]; simp only [List.append_assoc]⟩,
    ⟨Y₀ ++ D₃ ++ X', by rw [← hX']; simp only [List.append_assoc]⟩, ?_, by omega, by omega,
    by omega, by omega, hgen, ⟨Y₀, D₁, D₂, D₃, v, β, htri, hWsplit, rfl, ⟨Nv, hvN⟩, hDβ,
      hY₀len, hv⟩⟩
  -- the equivalence
  have hD := htri.2.2.2.1
  unfold Equiv at hD ⊢
  rw [hWsplit]
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_wpow] at hD hmk ⊢
  have hβ : FreeGroup.mk β = (FreeGroup.mk D₂)⁻¹ * (FreeGroup.mk v * (FreeGroup.mk c ^ K)⁻¹) := by
    rw [← hmk]; group
  rw [hβ]
  have := (N_normal (D := D) (n := n) (r - 1)).conj_mem _ ((D.N n (r - 1)).inv_mem hD)
    (FreeGroup.mk Y₀)
  convert this using 1
  group

/- **Flipping the left end of a block**, from the right end of the inverse block: `W` ends with
`e ^ (2 τ)` and starts with a periodic part of a root `b` of rank `r`. Its partner `W'` is
`b ^ (-K) W` modulo the relators of ranks `< r`, starts with `(b⁻¹) ^ τ` and ends with `e ^ τ`. -/
theorem RootData.flip_block_left (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {L W R b e X : Word} {K : ℕ} (hb : b ∈ D.Root r) (heR : e ∈ D.Root r)
    (hW : L ++ W ++ R ∈ D.Can (r - 1)) (hWe : W = X ++ wpow e (τ + τ))
    (hbτ : τ * b.length ≤ rext b W) (hsep : rext b W + (τ + τ) * e.length ≤ W.length)
    (hK : rext b W + (τ + τ) * b.length ≤ K * b.length) :
    ∃ W' L', L' ++ W' ++ R ∈ D.Can (r - 1) ∧ (∃ X', W' = X' ++ wpow e τ) ∧
      (∃ Y', W' = wpow (FreeGroup.invRev b) τ ++ Y') ∧
        D.Equiv n (r - 1) W' (FreeGroup.invRev (wpow b K) ++ W) ∧
          K * b.length < rext (FreeGroup.invRev b) W' + rext b W + τ * b.length ∧
            rext (FreeGroup.invRev b) W' + rext b W < K * b.length + τ * b.length ∧
              lext e W' < lext e W + (τ + τ + 1) * e.length ∧
                lext e W < lext e W' + (τ + τ + 1) * e.length ∧
                  lext e W' + K * b.length < W'.length + rext b W + (τ + τ + 1) * b.length ∧
                    ∃ Y₀ D₁ D₂ D₃ v β, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
                      W = FreeGroup.invRev (Y₀ ++ D₁ ++ v) ∧ W' = FreeGroup.invRev (Y₀ ++ D₃ ++ β) ∧
                        (∃ N, v <:+ wpow (FreeGroup.invRev b) N) ∧ D₂ ++ β <:+ wpow b K ∧
                          τ * e.length ≤ Y₀.length ∧ v.length = rext b W := by
  have hih := H.ih
  have h := hih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have henot : ∀ k, 1 ≤ k → k ≤ r - 1 → e ∉ D.Root k := fun k _ hk hek =>
    Set.disjoint_left.mp (hR.disjoint k (by omega)) hek heR
  have hinvW : FreeGroup.invRev R ++ FreeGroup.invRev W ++ FreeGroup.invRev L ∈ D.Can (r - 1) := by
    have := invRev_mem_Can H.base hih h hW
    simpa only [FreeGroup.invRev_append, List.append_assoc] using this
  have hWe' : FreeGroup.invRev W = wpow (FreeGroup.invRev e) (τ + τ) ++ FreeGroup.invRev X := by
    rw [hWe, FreeGroup.invRev_append, invRev_wpow]
  have henot' : ∀ k, 1 ≤ k → k ≤ r - 1 → FreeGroup.invRev e ∉ D.Root k := fun k hk1 hk2 hk =>
    henot k hk1 hk2 (by
      have := (hih k hk1 hk2).root_inv _ hk
      rwa [FreeGroup.invRev_invRev] at this)
  have hblen : (FreeGroup.invRev b).length = b.length := FreeGroup.invRev_length
  have helen : (FreeGroup.invRev e).length = e.length := FreeGroup.invRev_length
  obtain ⟨W'', R'', hcan, ⟨Y', hY'⟩, ⟨X', hX'⟩, hequiv, hb1, hb2, he1, he2, hsepW,
      ⟨Y₀, D₁, D₂, D₃, v, β, htri, hsplit, hsplit', hvN, hDβ, hY₀, hvl⟩⟩ :=
    H.flip_block_right hr hn (hR.inv b hb) (hR.inv e heR) hinvW hWe'
      (by rw [hblen]; exact hbτ) (by rw [helen, FreeGroup.invRev_length]; exact hsep)
      (by rw [hblen]; exact hK)
  rw [FreeGroup.invRev_invRev, hblen] at hb1 hb2
  rw [FreeGroup.invRev_invRev] at hX'
  have hrext : rext (FreeGroup.invRev b) (FreeGroup.invRev W'') = lext b W'' := by
    rw [rext, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
  have hl1 : rext (FreeGroup.invRev e) W'' = lext e (FreeGroup.invRev W'') := by
    rw [← rext_invRev, FreeGroup.invRev_invRev]
  have hl2 : rext (FreeGroup.invRev e) (FreeGroup.invRev W) = lext e W := rext_invRev e W
  have hl2' : lext (FreeGroup.invRev b) (FreeGroup.invRev W) = rext b W := rfl
  rw [hl1, hl2, helen] at he1 he2
  rw [hl1, hblen, ← FreeGroup.invRev_length (L₁ := W''), hl2'] at hsepW
  refine ⟨FreeGroup.invRev W'', FreeGroup.invRev R'', ?_, ⟨FreeGroup.invRev Y', ?_⟩,
    ⟨FreeGroup.invRev X', ?_⟩, ?_, ?_, ?_, he1, he2, hsepW, ⟨Y₀, D₁, D₂, D₃, v, β, htri,
      by rw [← hsplit, FreeGroup.invRev_invRev], by rw [← hsplit'], hvN,
      by rwa [FreeGroup.invRev_invRev] at hDβ, by rwa [helen] at hY₀, hvl⟩⟩
  · have := invRev_mem_Can H.base hih h hcan
    simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using this
  · rw [hY', FreeGroup.invRev_append, invRev_wpow, FreeGroup.invRev_invRev]
  · rw [hX', FreeGroup.invRev_append, invRev_wpow]
  · have := equiv_invRev hequiv
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at this
    rw [invRev_wpow]
    exact this
  · rw [hrext]; exact hb1
  · rw [hrext]; exact hb2

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
