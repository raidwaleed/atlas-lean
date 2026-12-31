/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Asymmetric
public import Mathlib.Data.Set.Card

/-!
# The deterministic richness lemma

Let `X` and `Y` be finite types and `u v a b` natural numbers with `0 < v`. If at least `v`
columns of `f : X → Y → Bool` each contain at least `u` entries equal to `true`, and a
deterministic `[a, b]`-protocol computes `f`, then there are sets `A` of rows and `B` of columns
with `f x y = true` for all `x ∈ A` and `y ∈ B` (a `1`-rectangle), `u ≤ |A| * 2 ^ a` and
`v ≤ |B| * 2 ^ (a + b)`.

The proof runs down the protocol tree. It keeps a rectangle `X' × Y'` on which the protocol
computes `f` with at most `a'` bits from Alice and at most `b'` bits from Bob, a rational
threshold `u'` and a rational `v' > 0` such that at least `v'` columns `y ∈ Y'` have at least `u'`
rows `x ∈ X'` with `f x y = true`. When `u' ≤ 0`, the empty set of rows with all of `Y'` serves.
Otherwise, at a node of Alice, `X'` is split by her bit: each such column keeps at least `u' / 2`
entries `true` on one side, so on one of the two sides at least `v' / 2` columns do. That side
holds an input pair, on which Alice sends a bit, so `1 ≤ a'`, and the search goes on there with
`u' / 2`, `v' / 2` and `a' - 1`. At a node of Bob, `Y'` is split by his bit, one side keeps at
least `v' / 2` of these columns, and the search goes on there with `u'`, `v' / 2` and `b' - 1`.
At a leaf, `0 < u'` and `0 < v'` give an entry `true` in `X' × Y'`, so the leaf is labelled
`true` and `X' × Y'` is a `1`-rectangle.

Source: Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson, *On Data Structures and
Asymmetric Communication Complexity*, Journal of Computer and System Sciences 57(1) (1998),
37–49; BRICS Report RS-94-41 (1994), Appendix, *Proof of the Richness Lemma* (not read;
unverified).
-/

@[expose] public section

namespace MathlibExt.TheoryOfComputation.RichnessLemmaWanted

open MathlibExt.Computability.CommunicationComplexity

def IsRich {X Y : Type*} (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ {y : Y | u ≤ {x : X | f x y = true}.ncard}.ncard

section Proof

variable {X Y : Type*}

/-- The number of rows `x ∈ X'` with `f x y = true`. -/
private def ones (f : X → Y → Bool) (X' : Finset X) (y : Y) : ℕ :=
  (X'.filter fun x => f x y = true).card

/-- There are `A ⊆ X'` and `B ⊆ Y'` with `f x y = true` for all `x ∈ A` and `y ∈ B`,
`u ≤ |A| * 2 ^ a` and `v ≤ |B| * 2 ^ (a + b)`, for rational `u` and `v`. -/
private def Concl (f : X → Y → Bool) (X' : Finset X) (Y' : Finset Y) (u v : ℚ) (a b : ℕ) :
    Prop :=
  ∃ A ⊆ X', ∃ B ⊆ Y', (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
    u ≤ (A.card : ℚ) * 2 ^ a ∧ v ≤ (B.card : ℚ) * 2 ^ (a + b)

/-- `0 < v`; at least `v` columns `y ∈ Y'` have at least `u` rows `x ∈ X'` with `f x y = true`;
on every pair of `X' × Y'` the protocol `p` outputs `f x y`, Alice sends at most `a` bits and Bob
at most `b` bits. Here `u` and `v` are rational. -/
private def Hyp (f : X → Y → Bool) (p : Protocol X Y) (X' : Finset X) (Y' : Finset Y)
    (u v : ℚ) (a b : ℕ) : Prop :=
  0 < v ∧ v ≤ ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) ∧
    (∀ x ∈ X', ∀ y ∈ Y', p.eval x y = f x y) ∧
    (∀ x ∈ X', ∀ y ∈ Y', (p.bitsSent x y).1 ≤ a ∧ (p.bitsSent x y).2 ≤ b)

private theorem concl_of_nonpos {f : X → Y → Bool} {X' : Finset X} {Y' : Finset Y} {u v : ℚ}
    {a b : ℕ} (hu : u ≤ 0) (hv : v ≤ ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ)) :
    Concl f X' Y' u v a b := by
  refine ⟨∅, Finset.empty_subset _, Y', subset_rfl, by simp, by simpa using hu, ?_⟩
  have h1 : ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) ≤ Y'.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have h2 : (1 : ℚ) ≤ 2 ^ (a + b) := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℚ) ≤ Y'.card := Nat.cast_nonneg _
  nlinarith

private theorem exists_mem_of_le_card {s : Finset Y} {v : ℚ} (hv : 0 < v)
    (h : v ≤ (s.card : ℚ)) : ∃ y, y ∈ s := by
  have : 0 < s.card := by exact_mod_cast hv.trans_le h
  exact Finset.card_pos.mp this

private theorem exists_row {f : X → Y → Bool} {X' : Finset X} {y : Y} {u : ℚ} (hu : 0 < u)
    (h : u ≤ (ones f X' y : ℚ)) : ∃ x ∈ X', f x y = true := by
  obtain ⟨x, hx⟩ := exists_mem_of_le_card hu h
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

private theorem ones_split (f : X → Y → Bool) (X' : Finset X) (P : X → Prop) [DecidablePred P]
    (y : Y) :
    ones f X' y = ones f (X'.filter P) y + ones f (X'.filter fun x => ¬ P x) y := by
  have := Finset.card_filter_add_card_filter_not
    (s := X'.filter fun x => f x y = true) P
  simp only [ones, Finset.filter_filter] at this ⊢
  rw [← this]
  congr 2 <;> ext x <;> simp [and_comm]

private theorem alice_branch {f : X → Y → Bool} {q : Protocol X Y}
    (ih : ∀ X' Y' u v a b, Hyp f q X' Y' u v a b → Concl f X' Y' u v a b)
    {X' X₁ : Finset X} {Y' : Finset Y} {u v : ℚ} {a b : ℕ} (hsub : X₁ ⊆ X') (hu : 0 < u)
    (hv : 0 < v) (hG : v / 2 ≤ ((Y'.filter fun y => u / 2 ≤ (ones f X₁ y : ℚ)).card : ℚ))
    (heval : ∀ x ∈ X₁, ∀ y ∈ Y', q.eval x y = f x y)
    (hbits : ∀ x ∈ X₁, ∀ y ∈ Y', (q.bitsSent x y).1 + 1 ≤ a ∧ (q.bitsSent x y).2 ≤ b) :
    Concl f X' Y' u v a b := by
  obtain ⟨y, hy⟩ := exists_mem_of_le_card (by positivity) hG
  obtain ⟨hyY, hyu⟩ := Finset.mem_filter.mp hy
  obtain ⟨x, hx, -⟩ := exists_row (by positivity) hyu
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := (hbits x hx y hyY).1; omega⟩
  obtain ⟨A, hA, B, hB, hf, h1, h2⟩ := ih X₁ Y' (u / 2) (v / 2) a' b
    ⟨by positivity, hG, heval, fun x hx y hy => by
      have := hbits x hx y hy; exact ⟨by omega, this.2⟩⟩
  refine ⟨A, hA.trans hsub, B, hB, hf, ?_, ?_⟩
  · have e : (A.card : ℚ) * 2 ^ (a' + 1) = 2 * ((A.card : ℚ) * 2 ^ a') := by ring
    rw [e]; linarith
  · have e : (B.card : ℚ) * 2 ^ (a' + 1 + b) = 2 * ((B.card : ℚ) * 2 ^ (a' + b)) := by ring
    rw [e]; linarith

private theorem bob_branch {f : X → Y → Bool} {q : Protocol X Y}
    (ih : ∀ X' Y' u v a b, Hyp f q X' Y' u v a b → Concl f X' Y' u v a b)
    {X' : Finset X} {Y' Y₁ : Finset Y} {u v : ℚ} {a b : ℕ} (hsub : Y₁ ⊆ Y') (hu : 0 < u)
    (hv : 0 < v) (hG : v / 2 ≤ ((Y₁.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ))
    (heval : ∀ x ∈ X', ∀ y ∈ Y₁, q.eval x y = f x y)
    (hbits : ∀ x ∈ X', ∀ y ∈ Y₁, (q.bitsSent x y).1 ≤ a ∧ (q.bitsSent x y).2 + 1 ≤ b) :
    Concl f X' Y' u v a b := by
  obtain ⟨y, hy⟩ := exists_mem_of_le_card (by positivity) hG
  obtain ⟨hyY, hyu⟩ := Finset.mem_filter.mp hy
  obtain ⟨x, hx, -⟩ := exists_row hu hyu
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := (hbits x hx y hyY).2; omega⟩
  obtain ⟨A, hA, B, hB, hf, h1, h2⟩ := ih X' Y₁ u (v / 2) a b'
    ⟨by positivity, hG, heval, fun x hx y hy => by
      have := hbits x hx y hy; exact ⟨this.1, by omega⟩⟩
  refine ⟨A, hA, B, hB.trans hsub, hf, h1, ?_⟩
  have e : (B.card : ℚ) * 2 ^ (a + (b' + 1)) = 2 * ((B.card : ℚ) * 2 ^ (a + b')) := by ring
  rw [e]; linarith

/-- For every rectangle `X' × Y'`, rationals `u`, `v` and natural numbers `a`, `b`, `Hyp`
implies `Concl`. -/
private theorem richness_aux (f : X → Y → Bool) (p : Protocol X Y) :
    ∀ X' Y' u v a b, Hyp f p X' Y' u v a b → Concl f X' Y' u v a b := by
  induction p with
  | output c =>
    rintro X' Y' u v a b ⟨hv, hG, heval, -⟩
    rcases le_or_gt u 0 with hu | hu
    · exact concl_of_nonpos hu hG
    obtain ⟨y, hy⟩ := exists_mem_of_le_card hv hG
    obtain ⟨hyY, hyu⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, hfx⟩ := exists_row hu hyu
    have hc : c = true := by
      have := heval x hx y hyY
      simp only [Protocol.eval] at this
      rw [this, hfx]
    subst hc
    refine ⟨X', subset_rfl, Y', subset_rfl, fun x hx y hy => ?_, ?_, ?_⟩
    · have := heval x hx y hy
      simp only [Protocol.eval] at this
      exact this.symm
    · have h1 : (ones f X' y : ℚ) ≤ X'.card := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : (1 : ℚ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℚ) ≤ X'.card := Nat.cast_nonneg _
      nlinarith
    · have h1 : ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) ≤ Y'.card := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : (1 : ℚ) ≤ 2 ^ (a + b) := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℚ) ≤ Y'.card := Nat.cast_nonneg _
      nlinarith
  | alice g p₀ p₁ ih₀ ih₁ =>
    rintro X' Y' u v a b ⟨hv, hG, heval, hbits⟩
    rcases le_or_gt u 0 with hu | hu
    · exact concl_of_nonpos hu hG
    set X₁ := X'.filter fun x => g x = true with hX₁
    set X₀ := X'.filter fun x => ¬ g x = true with hX₀
    have hcard : ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) ≤
        ((Y'.filter fun y => u / 2 ≤ (ones f X₁ y : ℚ)).card : ℚ) +
          ((Y'.filter fun y => u / 2 ≤ (ones f X₀ y : ℚ)).card : ℚ) := by
      classical
      have hsub : (Y'.filter fun y => u ≤ (ones f X' y : ℚ)) ⊆
          (Y'.filter fun y => u / 2 ≤ (ones f X₁ y : ℚ)) ∪
            (Y'.filter fun y => u / 2 ≤ (ones f X₀ y : ℚ)) := by
        intro y hy
        obtain ⟨hyY, hyu⟩ := Finset.mem_filter.mp hy
        rw [ones_split f X' (fun x => g x = true) y] at hyu
        push_cast at hyu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases le_or_gt (u / 2) (ones f X₁ y : ℚ) with h | h
        · exact Or.inl ⟨hyY, h⟩
        · exact Or.inr ⟨hyY, by linarith⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases h₁ : v / 2 ≤ ((Y'.filter fun y => u / 2 ≤ (ones f X₁ y : ℚ)).card : ℚ)
    · refine alice_branch ih₁ (Finset.filter_subset _ _) hu hv h₁ ?_ ?_
      · intro x hx y hy
        have hg : g x = true := (Finset.mem_filter.mp hx).2
        have := heval x (Finset.mem_filter.mp hx).1 y hy
        simpa [Protocol.eval, hg] using this
      · intro x hx y hy
        have hg : g x = true := (Finset.mem_filter.mp hx).2
        have := hbits x (Finset.mem_filter.mp hx).1 y hy
        simpa [Protocol.bitsSent, hg] using this
    · refine alice_branch ih₀ (X₁ := X₀) (Finset.filter_subset _ _) hu hv (by linarith) ?_ ?_
      · intro x hx y hy
        have hg : g x = false := by simpa using (Finset.mem_filter.mp hx).2
        have := heval x (Finset.mem_filter.mp hx).1 y hy
        simpa [Protocol.eval, hg] using this
      · intro x hx y hy
        have hg : g x = false := by simpa using (Finset.mem_filter.mp hx).2
        have := hbits x (Finset.mem_filter.mp hx).1 y hy
        simpa [Protocol.bitsSent, hg] using this
  | bob g p₀ p₁ ih₀ ih₁ =>
    rintro X' Y' u v a b ⟨hv, hG, heval, hbits⟩
    rcases le_or_gt u 0 with hu | hu
    · exact concl_of_nonpos hu hG
    set Y₁ := Y'.filter fun y => g y = true with hY₁
    set Y₀ := Y'.filter fun y => ¬ g y = true with hY₀
    have hcard : ((Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) =
        ((Y₁.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) +
          ((Y₀.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ) := by
      have hnat : (Y'.filter fun y => u ≤ (ones f X' y : ℚ)).card =
          (Y₁.filter fun y => u ≤ (ones f X' y : ℚ)).card +
            (Y₀.filter fun y => u ≤ (ones f X' y : ℚ)).card := by
        rw [← Finset.card_filter_add_card_filter_not
          (s := Y'.filter fun y => u ≤ (ones f X' y : ℚ)) (fun y => g y = true), hY₁, hY₀]
        simp only [Finset.filter_filter]
        congr 1 <;> congr 1 <;> ext y <;> simp [and_comm]
      exact_mod_cast hnat
    by_cases h₁ : v / 2 ≤ ((Y₁.filter fun y => u ≤ (ones f X' y : ℚ)).card : ℚ)
    · refine bob_branch ih₁ (Finset.filter_subset _ _) hu hv h₁ ?_ ?_
      · intro x hx y hy
        have hg : g y = true := (Finset.mem_filter.mp hy).2
        have := heval x hx y (Finset.mem_filter.mp hy).1
        simpa [Protocol.eval, hg] using this
      · intro x hx y hy
        have hg : g y = true := (Finset.mem_filter.mp hy).2
        have := hbits x hx y (Finset.mem_filter.mp hy).1
        simpa [Protocol.bitsSent, hg] using this
    · refine bob_branch ih₀ (Y₁ := Y₀) (Finset.filter_subset _ _) hu hv (by linarith) ?_ ?_
      · intro x hx y hy
        have hg : g y = false := by simpa using (Finset.mem_filter.mp hy).2
        have := heval x hx y (Finset.mem_filter.mp hy).1
        simpa [Protocol.eval, hg] using this
      · intro x hx y hy
        have hg : g y = false := by simpa using (Finset.mem_filter.mp hy).2
        have := hbits x hx y (Finset.mem_filter.mp hy).1
        simpa [Protocol.bitsSent, hg] using this

end Proof

/-- **Deterministic richness lemma.** Let `X` and `Y` be finite types and `u v a b` be
natural numbers with `0 < v`. If at least `v` columns of `f : X → Y → Bool` each
contain at least `u` entries equal to `true`, and a deterministic `[a, b]`-protocol
computes `f`, then `f` has a `1`-rectangle `A × B` with `|A| ≥ u / 2^a` and
`|B| ≥ v / 2^(a+b)`. The bounds are expressed without rounding as
`u ≤ |A| * 2^a` and `v ≤ |B| * 2^(a+b)`.

Source: Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson,
"On Data Structures and Asymmetric Communication Complexity", Journal of Computer
and System Sciences 57(1) (1998), 37–49; BRICS Report RS-94-41 (1994), Appendix,
"Proof of the Richness Lemma" (deterministic statement), and Lemma 5. -/
theorem richness_lemma_wanted {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (u v a b : ℕ) (hv : 0 < v) (hRich : IsRich f u v)
    (p : Protocol X Y) (hp : p.Computes f) (hab : p.IsABProtocol a b) :
    ∃ (A : Set X) (B : Set Y),
      IsOneRectangle f A B ∧ u ≤ A.ncard * 2 ^ a ∧ v ≤ B.ncard * 2 ^ (a + b) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hcol : ∀ y : Y, {x : X | f x y = true}.ncard = ones f Finset.univ y := by
    intro y
    rw [ones, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hrows : {y : Y | u ≤ {x : X | f x y = true}.ncard}.ncard =
      (Finset.univ.filter fun y => ((u : ℕ) : ℚ) ≤ (ones f Finset.univ y : ℚ)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hcol]
  have hRich' : (v : ℚ) ≤
      ((Finset.univ.filter fun y => ((u : ℕ) : ℚ) ≤ (ones f Finset.univ y : ℚ)).card : ℚ) := by
    have : v ≤ (Finset.univ.filter fun y => ((u : ℕ) : ℚ) ≤ (ones f Finset.univ y : ℚ)).card := by
      rw [← hrows]; exact hRich
    exact_mod_cast this
  obtain ⟨A, -, B, -, hf, h1, h2⟩ := richness_aux f p Finset.univ Finset.univ u v a b
    ⟨by exact_mod_cast hv, hRich', fun x _ y _ => hp x y, fun x _ y _ => hab x y⟩
  refine ⟨(A : Set X), (B : Set Y), ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    rw [Set.mem_prod] at hxy
    exact hf x hxy.1 y hxy.2
  · rw [Set.ncard_coe_finset]; exact_mod_cast h1
  · rw [Set.ncard_coe_finset]; exact_mod_cast h2

end MathlibExt.TheoryOfComputation.RichnessLemmaWanted
