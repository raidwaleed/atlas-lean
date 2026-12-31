/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.PowerFreeWalk
public import MathlibExt.GroupTheory.FreeBurnside.FineWilf
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# The iterated small cancellation induction for free Burnside groups

The induction of Atkarskaya, Rips and Tent (arXiv:2303.15997v5, Sections 3–7) for `B(2, n)`, `n`
odd: for every rank `i` a set `Root i` of roots of relators `a ^ n`, a canonical form `can i` and
the set `Can i` of canonical words of rank `i`, subject to the induction hypotheses IH 1–13 of their
Section 3. This file states these hypotheses (`Data.IH`) and lists the few facts that the rest of
the proof uses (`Data.Used`). With them, a canonical word of rank `i - 1` without a
`((n - 154) / 2)`-th power is canonical of rank `i` (`Data.mem_Can_of_powerFree`).

## A map of this part

The files `FineWilf`, `CyclicFreeProduct` and `PowerFreeWalk` and the folders `Canonical/` and
`Ladder/` are Part 1 of a proof in three parts that the free Burnside group `B(m, n)` is not
amenable for `m ≥ 2` and odd `n ≥ 665`. Files are given relative to
`MathlibExt/GroupTheory/FreeBurnside/`, and names without their namespaces, which all begin with
`MathlibExt.GroupTheory.FreeBurnside.Internal`. Words are words in two letters and their inverses,
and `τ = 15`.

**The aim.** `not_isAmenable_of_powerFree_ne_one` (`PowerFreeWalk`): a group `G` is not amenable if
a homomorphism from the free group of rank two to `G` kills no nonempty reduced word without a
`(2 q + 1)`-th power, for some `q ≥ 6`. So the proof comes down to words: for odd `n ≥ 665`, no
nonempty reduced word without a `13`-th power is trivial in `B(2, n)`.

**The induction.** The relators are sorted by ranks: those of rank `i ≥ 1` are the `n`-th powers of
the *roots* of rank `i`, and `N r` is the normal closure of the relators of the ranks `1, …, r`.
Every rank has a set of *canonical* words, and every word has a canonical form of every rank.
`Data.IH` (`Canonical/Induction`) lists what has to hold in a rank, after IH 1–13 of Atkarskaya,
Rips and Tent. In rank one the roots are the letters and their inverses, and all of it holds for odd
`n` (`Canonical/RankOneInduction`; that the normal forms there are unique rests on
`CyclicFreeProduct`). Before the step to a rank `r ≥ 2`, `D.RootData n r` (`Canonical/Relators`)
collects what is known: the induction hypotheses of the ranks from `1` to `r - 1`, free reduction as
the canonical form of rank `0`, which words are canonical of rank `0` and of rank `1`, and the facts
on the roots of the ranks up to `r`, such as small cancellation, which rests on `FineWilf`. A *turn*
replaces a maximal fractional power `u` of a root `a` of rank `r` in a word, of at least `τ`
periods, by `a⁻ⁿ u`, and brings the result to canonical form of rank `r - 1`. A word is
*semicanonical* of rank `r` with the bound `κ` if it is canonical of rank `r - 1` and its fractional
powers of a root `a` of rank `r` have length at most `κ |a|`.

`inductionStep_of_winnerData` (`Canonical/Step`, `n ≥ 584`) reduces the step to a map `win` that
sends a semicanonical word to its *winner form*. `WinnerData` lists, besides inequalities between
the bounds, what `win` has to satisfy. Four facts are about semicanonical words, each time with a
suitable bound (`WinnerRule`): a turn from one of them to another does not change the winner form,
turns lead from a word to its winner form, the winner form is semicanonical with a smaller bound
`κ₀`, and it commutes with inversion. To these come IH 4, and what IH 10–13 say about the new
canonical form. The canonical form of rank `r` of a word is then the winner form of any word that is
semicanonical with the bound `κ₀ + 4 τ` and equal to it modulo `N r` (`RootData.can_eq_win`). From
all the steps, `exists_data_of_step` (`Canonical/Assembly`, odd `n ≥ 584`) makes data of all ranks,
such that every `n`-th power lies in some `N r` (`Canonical/Covering`). So a map `win` with
`WinnerData` is needed in every rank `r ≥ 2`; Parts 2 and 3 provide it for odd `n ≥ 665`.

**Ladders.** A turn at one long power of a word changes the lengths of its neighbours, so all long
powers have to be treated together. A `Ladder` (`Ladder/Basic`) holds one word for every choice of
which long powers, the *sites*, are turned. If it is valid, all these words are canonical of rank
`r - 1` (`Valid.word_mem`), and to change the state of one site is a turn (`Valid.turnStep_flip`,
`n ≥ 584`). Every canonical word of rank `r - 1` whose long powers are not too long has a *good*
ladder, that is a valid one with bounds on the lengths at its sites, and its sites are exactly these
long powers (`RootData.exists_cut_ladder_of`, `Ladder/Cut`, `n ≥ 584`). The *winner state* of a site
(`Ladder/WinnerState`) is the side, turned or not, whose least measure is smaller when the
neighbours run through their *certified* sides. These are found along the chain of the sites, with
thresholds that follow the differences of the Thue–Morse sequence (`Ladder/Chain`). Therefore, in
good ladders and with thresholds that satisfy `ThresholdOK` (those of the proof do for `n ≥ 652`), a
winner state does not depend on what stands behind a later site that ignores its right neighbour,
nor, as these differences are square-free, on what stands behind a later block of at least `2 p + 1`
sites with a period of `p ≥ 1` sites (`certified_rights_cut`, `certified_rights_periodic`,
`Ladder/Certified`). For words `A` and `B` that are semicanonical with the bound `κ₀`,
`RootData.seam_product` (`Ladder/Seam`, `n ≥ 584`) finds a word `L Q S` that is semicanonical with
the larger bound `κ₀ + 4 τ` and equal to `A B` modulo `N r`, with a beginning `L` of `A` and an end
`S` of `B`.

**How the parts fit.** Part 2 needs the ladders, since the winner form of a semicanonical word is
the word of its ladder in which every site has its winner state. It gives the map `win`, proves
`WinnerRule`, IH 4 and IH 11 for it, and derives IH 13 from IH 10 and IH 11. Part 3 proves what
IH 10 and IH 12 say about the new canonical form. It then applies the criterion above to `B(m, n)`,
by the retraction to `B(2, n)`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- Letters `xᵢ^{±1}` of the free group of rank two. -/
abbrev Letter := Fin 2 × Bool

/- Words in the letters. -/
abbrev Word := List Letter

/- The inverse of a letter. -/
def invLetter {α : Type*} (x : α × Bool) : α × Bool := (x.1, !x.2)

/- Inverting a letter twice gives the letter. -/
theorem invLetter_invLetter {α : Type*} (x : α × Bool) : invLetter (invLetter x) = x := by
  simp [invLetter]

/- The nesting constant `τ = 15`. -/
def τ : ℕ := 15

/- The power `a ^ k` of a word, as a word. -/
def wpow (a : Word) (k : ℕ) : Word := (List.replicate k a).flatten

/- `u` is a fractional power of `a`: a prefix of some power of `a`. -/
def IsFracPowOf (u a : Word) : Prop := ∃ N, u <+: wpow a N

/- A primitive word: nonempty, cyclically reduced and not a proper power in the free group. -/
def Primitive (a : Word) : Prop :=
  FreeGroup.IsCyclicallyReduced a ∧ a ≠ [] ∧
    ∀ (g : FreeGroup (Fin 2)) (k : ℕ), FreeGroup.mk a = g ^ k → k = 1

/- The element of a power of a word is the power of its element. -/
theorem mk_wpow (a : Word) (k : ℕ) : FreeGroup.mk (wpow a k) = FreeGroup.mk a ^ k := by
  induction k with
  | zero => simp [wpow, FreeGroup.one_eq_mk]
  | succ k ih =>
    rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow, ← FreeGroup.mul_mk, ih, pow_succ']

/- Two distinct primitive words are not powers of one word. -/
theorem eq_of_primitive_of_eq_wpow {x y z : Word} {k l : ℕ} (hx : Primitive x) (hy : Primitive y)
    (hxz : x = wpow z k) (hyz : y = wpow z l) : x = y := by
  have hk : k = 1 := hx.2.2 (FreeGroup.mk z) k (by rw [hxz, mk_wpow])
  have hl : l = 1 := hy.2.2 (FreeGroup.mk z) l (by rw [hyz, mk_wpow])
  subst hk hl
  rw [hxz, hyz]

/- **Common prefixes of powers of two primitive words** (from Fine and Wilf): a common prefix of
powers of two distinct primitive words `x` and `y` is shorter than `|x| + |y| - gcd(|x|, |y|)`. -/
theorem length_common_prefix_lt {x y c : Word} {N M : ℕ} (hx : Primitive x) (hy : Primitive y)
    (hxy : x ≠ y) (hcx : c <+: wpow x N) (hcy : c <+: wpow y M) :
    c.length < x.length + y.length - x.length.gcd y.length := by
  by_contra hle
  push Not at hle
  obtain ⟨z, hxz, hyz⟩ :=
    exists_eq_flatten_replicate_of_common_prefix hx.2.1 hy.2.1 hcx hcy hle
  exact hxy (eq_of_primitive_of_eq_wpow hx hy hxz hyz)

/- The data of the induction: roots of relators, canonical forms and canonical words, by rank. -/
structure Data where
  /-- The roots of rank `i`: the relators of rank `i` are their `n`-th powers. -/
  Root : ℕ → Set Word
  /-- The canonical form of rank `i`. -/
  can : ℕ → Word → Word
  /-- The canonical words of rank `i`. -/
  Can : ℕ → Set Word

namespace Data

variable (D : Data) (n : ℕ)

/- The normal subgroup generated by the relators of ranks `1, …, i`. -/
def N (i : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.normalClosure
    {g | ∃ j, 1 ≤ j ∧ j ≤ i ∧ ∃ a ∈ D.Root j, g = FreeGroup.mk (wpow a n)}

/- Two words are equivalent modulo the relators of ranks at most `i`. -/
def Equiv (i : ℕ) (A B : Word) : Prop := FreeGroup.mk A * (FreeGroup.mk B)⁻¹ ∈ D.N n i

/- `u` is a fractional power of rank `i` of measure `> m`. -/
def FracPowAbove (i : ℕ) (m : ℚ) (u : Word) : Prop :=
  ∃ a ∈ D.Root i, IsFracPowOf u a ∧ m * a.length < u.length

/- `α`-free modulo rank `i`: no factor `a ^ α` with `a` primitive and `a ^ n` of no rank `≤ i`. -/
def FreeModRank (α i : ℕ) (w : Word) : Prop :=
  ∀ a, Primitive a → (∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j) → ¬ wpow a α <:+: w

/- A power of one letter. -/
def LetterPower (W : Word) : Prop := ∃ k l, W = List.replicate k l

/- A canonical triangle of rank `i`: three words without `τ`-th powers of primitive words other
than roots of rank at most `i`, with `D₁ D₂ ≡ D₃` modulo the relators of rank at most `i`; in rank
one, powers of letters. (The source's definition names rank `i + 1` here, while its proofs use rank
`i`; this file follows the proofs. The clause on rank one is not in the source.) -/
def CanTriangle (i : ℕ) (D₁ D₂ D₃ : Word) : Prop :=
  D.FreeModRank τ i D₁ ∧ D.FreeModRank τ i D₂ ∧ D.FreeModRank τ i D₃ ∧
    D.Equiv n i (D₁ ++ D₂) D₃ ∧ (i = 1 → LetterPower D₁ ∧ LetterPower D₂ ∧ LetterPower D₃)

/- Rank `0`: the canonical form is free reduction, the canonical words are the reduced words, and
there are no roots. -/
structure Base : Prop where
  can_zero : D.can 0 = FreeGroup.reduce
  Can_zero : D.Can 0 = {w | FreeGroup.IsReduced w}
  Root_zero : D.Root 0 = ∅

/- The induction hypotheses of rank `i ≥ 1`, after IH 1–13 of the source: `can_eq` and `Can_eq` (IH
1), `Can_subset` (IH 2), the facts on the roots (IH 3), `immediate` (IH 4), `small_cancellation` (IH
5), `idempotent` (IH 6), `can_inv` (IH 7), `equiv_iff` (IH 8), `nontrivial` (IH 9), `triangle` (IH
10, without its comparison of the triangles of ranks `i - 1` and `i`), `periodic` (IH 11),
`prefix_triangle` (IH 12) and `power` (IH 13). -/
structure IH (i : ℕ) : Prop where
  can_eq : ∀ A, D.can i A = D.can i (D.can (i - 1) A)
  Can_eq : D.Can i = D.can i '' D.Can (i - 1)
  Can_subset : D.Can i ⊆ D.Can (i - 1)
  root_primitive : ∀ a ∈ D.Root i, Primitive a
  root_rotate : ∀ a ∈ D.Root i, ∀ k, a.rotate k ∈ D.Root i
  root_inv : ∀ a ∈ D.Root i, FreeGroup.invRev a ∈ D.Root i
  root_disjoint : ∀ j < i, Disjoint (D.Root j) (D.Root i)
  immediate : ∀ A ∈ D.Can (i - 1),
    (∀ u, u <:+: A → ¬ D.FracPowAbove i ((n : ℚ) / 2 - 5 * τ - 2) u) → A ∈ D.Can i
  small_cancellation : ∀ j, 1 ≤ j → j ≤ i → ∀ a ∈ D.Root j, ∀ b ∈ D.Root i, a ≠ b →
    ∀ c, c <+: wpow a n → c <+: wpow b n →
      (j < i → c.length < 2 * b.length) ∧
      (j = i → a.length ≤ b.length → c.length < min ((τ + 1) * a.length) (2 * b.length))
  idempotent : ∀ A ∈ D.Can i, D.can i A = A
  can_inv : ∀ A, D.can i (FreeGroup.invRev A) = FreeGroup.invRev (D.can i A)
  equiv_iff : ∀ A B, D.Equiv n i A B ↔ D.can i A = D.can i B
  nontrivial : ∀ A ∈ D.Can i, ∀ u, u <:+: A → u ≠ [] → FreeGroup.mk u ∉ D.N n i
  triangle : ∀ A ∈ D.Can i, ∀ B ∈ D.Can i, ∃ A' B' X D₁ D₂ D₃,
    D.CanTriangle n i D₁ D₂ D₃ ∧ A = A' ++ D₁ ++ X ∧ B = FreeGroup.invRev X ++ D₂ ++ B' ∧
    FreeGroup.reduce (A ++ B) = A' ++ D₁ ++ D₂ ++ B' ∧ D.can i (A ++ B) = A' ++ D₃ ++ B'
  periodic : ∀ A L₁ R₁ L₂ R₂, Primitive A → (∀ j, 1 ≤ j → j ≤ i → A ∉ D.Root j) →
    L₁ ++ wpow A τ ++ R₁ ∈ D.Can i → L₂ ++ wpow A τ ++ R₂ ∈ D.Can i →
    ∀ M, τ ≤ M → L₁ ++ wpow A M ++ R₂ ∈ D.Can i
  prefix_triangle : ∀ A ∈ D.Can i, ∀ A₁, A₁ <+: A → ∃ A₁' D₁ D₃,
    D.CanTriangle n i D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧ D.can i A₁ = A₁' ++ D₃
  power : ∀ A, FreeGroup.mk (wpow A n) ∉ D.N n i → ∃ (K M₀ : ℕ) (W Z Ã : Word),
    (∀ M, M₀ ≤ M → D.can i (wpow A M) = W ++ wpow Ã (M - K) ++ Z) ∧
    ∃ g, FreeGroup.mk Ã * (g * FreeGroup.mk A * g⁻¹)⁻¹ ∈ D.N n i

end Data

/- The facts of rank `i ≥ 1` that the rest of the proof uses: roots of rank `i` are primitive
(IH 3), a canonical word of rank `i - 1` without long fractional powers of rank `i` is canonical of
rank `i` (IH 4), and no nonempty factor of a canonical word of rank `i` is trivial modulo the
relators of ranks at most `i` (IH 9). -/
structure Data.Used (D : Data) (n i : ℕ) : Prop where
  root_primitive : ∀ a ∈ D.Root i, Primitive a
  immediate : ∀ A ∈ D.Can (i - 1),
    (∀ u, u <:+: A → ¬ D.FracPowAbove i ((n : ℚ) / 2 - 5 * τ - 2) u) → A ∈ D.Can i
  nontrivial : ∀ A ∈ D.Can i, ∀ u, u <:+: A → u ≠ [] → FreeGroup.mk u ∉ D.N n i

/- The full induction hypotheses give the facts used. -/
theorem Data.IH.used {D : Data} {n i : ℕ} (h : D.IH n i) : D.Used n i :=
  ⟨h.root_primitive, h.immediate, h.nontrivial⟩

namespace Data

variable {D : Data} {n : ℕ}

/- The subgroups generated by the relators of ranks at most `i` grow with `i`. -/
theorem N_mono : Monotone (D.N n) := by
  intro i j hij
  refine Subgroup.normalClosure_mono ?_
  rintro g ⟨k, hk1, hk2, a, ha, rfl⟩
  exact ⟨k, hk1, hk2.trans hij, a, ha, rfl⟩

/- The subgroup generated by the relators of ranks at most `i` is normal. -/
theorem N_normal (i : ℕ) : (D.N n i).Normal := Subgroup.normalClosure_normal

/- The length of `a ^ k` is `k |a|`. -/
theorem wpow_length (a : Word) (k : ℕ) : (wpow a k).length = k * a.length := by
  induction k with
  | zero => simp [wpow]
  | succ k ih =>
    rw [wpow, List.replicate_succ, List.flatten_cons, List.length_append, ← wpow, ih]; ring

/- `a ^ k` is a prefix of `a ^ l` for `k ≤ l`. -/
theorem wpow_prefix (a : Word) {k l : ℕ} (h : k ≤ l) : wpow a k <+: wpow a l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wpow, wpow, List.replicate_add, List.flatten_append]
  exact List.prefix_append _ _

/- A canonical word of rank `i - 1` without a `((n - 154) / 2)`-th power is canonical of rank
`i` (from IH 4). -/
theorem mem_Can_of_powerFree {i : ℕ} (hn : 154 ≤ n) (h : D.Used n i) {A : Word}
    (hA : A ∈ D.Can (i - 1)) (hp : PowerFree ((n - 154) / 2) A) : A ∈ D.Can i := by
  refine h.immediate A hA fun u hu ⟨a, ha, ⟨N, hN⟩, hlt⟩ => ?_
  have ha0 : a ≠ [] := (h.root_primitive a ha).2.1
  set K := (n - 154) / 2 with hK
  have hKq : (K : ℚ) ≤ (n : ℚ) / 2 - 5 * τ - 2 := by
    have : 2 * K ≤ n - 154 := Nat.mul_div_le (n - 154) 2
    have h2 : ((2 * K : ℕ) : ℚ) ≤ ((n - 154 : ℕ) : ℚ) := by exact_mod_cast this
    push_cast [Nat.cast_sub hn] at h2
    simp only [τ]; push_cast; linarith
  have hlen : K * a.length < u.length := by
    have : (K : ℚ) * a.length < u.length :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKq (by positivity)) hlt
    exact_mod_cast this
  have hNK : K ≤ N := by
    have h1 := hN.length_le
    rw [wpow_length] at h1
    by_contra hc
    push Not at hc
    have : N * a.length ≤ K * a.length := Nat.mul_le_mul_right _ hc.le
    omega
  have hpre : wpow a K <+: u :=
    List.prefix_of_prefix_length_le (wpow_prefix a hNK) hN (by rw [wpow_length]; omega)
  exact ha0 (hp a (hpre.isInfix.trans hu))

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
