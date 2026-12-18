/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Asymmetric
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.TheoryOfComputation.RichnessLemmaWanted

open MathlibExt.Computability.CommunicationComplexity

def IsRich {X Y : Type*} (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ {y : Y | u ≤ {x : X | f x y = true}.ncard}.ncard

private lemma ncard_filter_union_le {α : Type*} [Finite α] (S : Set α) (P : α → Bool) :
    S.ncard ≤ {x ∈ S | P x = false}.ncard + {x ∈ S | P x = true}.ncard := by
  have hsub : S ⊆ {x ∈ S | P x = false} ∪ {x ∈ S | P x = true} := by
    intro x hx
    cases hP : P x
    · exact Or.inl ⟨hx, hP⟩
    · exact Or.inr ⟨hx, hP⟩
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)

private lemma richness_ind {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (p : Protocol X Y) :
    ∀ (S : Set X) (T : Set Y) (u v a b : ℕ),
      0 < v →
      (∀ x ∈ S, ∀ y ∈ T, p.eval x y = f x y) →
      (∀ x ∈ S, ∀ y ∈ T, (p.bitsSent x y).1 ≤ a ∧ (p.bitsSent x y).2 ≤ b) →
      v ≤ {y ∈ T | u ≤ {x ∈ S | f x y = true}.ncard}.ncard →
      ∃ (A : Set X) (B : Set Y),
        A ⊆ S ∧ B ⊆ T ∧ IsOneRectangle f A B ∧ u ≤ A.ncard * 2 ^ a ∧ v ≤ B.ncard * 2 ^ (a + b) := by
  induction p with
  | output c =>
    intro S T u v a b hv heval _ hrich
    by_cases hu : u = 0
    · subst hu
      refine ⟨∅, T, Set.empty_subset _, Set.Subset.rfl, ?_, by simp, ?_⟩
      · intro z hz
        simp at hz
      · have hT : {y ∈ T | 0 ≤ {x ∈ S | f x y = true}.ncard} ⊆ T := fun _ hy => hy.1
        calc v ≤ T.ncard := hrich.trans (Set.ncard_le_ncard hT)
          _ ≤ T.ncard * 2 ^ (a + b) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · obtain ⟨y₀, hy₀⟩ := ((Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le hv hrich))
      have hxpos : 0 < {x ∈ S | f x y₀ = true}.ncard := by
        have := hy₀.2
        omega
      obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hxpos
      have hc : c = true := by
        simpa [Protocol.eval] using (heval x₀ hx₀.1 y₀ hy₀.1).trans hx₀.2
      subst hc
      refine ⟨S, T, Set.Subset.rfl, Set.Subset.rfl, ?_, ?_, ?_⟩
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        simpa [Protocol.eval] using (heval x hx y hy).symm
      · have hS : {x ∈ S | f x y₀ = true} ⊆ S := fun _ hx => hx.1
        calc u ≤ S.ncard := hy₀.2.trans (Set.ncard_le_ncard hS)
          _ ≤ S.ncard * 2 ^ a := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      · have hT : {y ∈ T | u ≤ {x ∈ S | f x y = true}.ncard} ⊆ T := fun _ hy => hy.1
        calc v ≤ T.ncard := hrich.trans (Set.ncard_le_ncard hT)
          _ ≤ T.ncard * 2 ^ (a + b) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  | alice g p₀ p₁ ih₀ ih₁ =>
    intro S T u v a b hv heval hbits hrich
    by_cases hu : u = 0
    · subst hu
      refine ⟨∅, T, Set.empty_subset _, Set.Subset.rfl, ?_, by simp, ?_⟩
      · intro z hz
        simp at hz
      · have hT : {y ∈ T | 0 ≤ {x ∈ S | f x y = true}.ncard} ⊆ T := fun _ hy => hy.1
        calc v ≤ T.ncard := hrich.trans (Set.ncard_le_ncard hT)
          _ ≤ T.ncard * 2 ^ (a + b) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · set u' := (u + 1) / 2
      have hu'pos : 0 < u' := by omega
      have hu'2 : u ≤ 2 * u' := by omega
      let S₀ : Set X := {x ∈ S | g x = false}
      let S₁ : Set X := {x ∈ S | g x = true}
      let G₀ : Set Y := {y ∈ T | u' ≤ {x ∈ S₀ | f x y = true}.ncard}
      let G₁ : Set Y := {y ∈ T | u' ≤ {x ∈ S₁ | f x y = true}.ncard}
      have hG : {y ∈ T | u ≤ {x ∈ S | f x y = true}.ncard} ⊆ G₀ ∪ G₁ := by
        intro y ⟨hyT, hyu⟩
        have hsplit := ncard_filter_union_le {x ∈ S | f x y = true} g
        have heq₀ : {x ∈ {x ∈ S | f x y = true} | g x = false} = {x ∈ S₀ | f x y = true} := by
          ext x; simp [S₀, and_left_comm, and_comm]
        have heq₁ : {x ∈ {x ∈ S | f x y = true} | g x = true} = {x ∈ S₁ | f x y = true} := by
          ext x; simp [S₁, and_left_comm, and_comm]
        rw [heq₀, heq₁] at hsplit
        by_cases h0 : u' ≤ {x ∈ S₀ | f x y = true}.ncard
        · exact Or.inl ⟨hyT, h0⟩
        · refine Or.inr ⟨hyT, ?_⟩
          omega
      have hvsum : v ≤ G₀.ncard + G₁.ncard :=
        hrich.trans ((Set.ncard_le_ncard hG).trans (Set.ncard_union_le _ _))
      by_cases hcase : G₁.ncard ≤ G₀.ncard
      · have hv0 : 0 < G₀.ncard := by omega
        obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hv0
        obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le hu'pos hy₀.2)
        have ha : 1 ≤ a := by
          have hb := (hbits x₀ hx₀.1.1 y₀ hy₀.1).1
          simp [Protocol.bitsSent, hx₀.1.2] at hb
          omega
        have heval₀ : ∀ x ∈ S₀, ∀ y ∈ T, p₀.eval x y = f x y := fun x hx y hy => by
          simpa [Protocol.eval, hx.2] using heval x hx.1 y hy
        have hbits₀ : ∀ x ∈ S₀, ∀ y ∈ T,
            (p₀.bitsSent x y).1 ≤ a - 1 ∧ (p₀.bitsSent x y).2 ≤ b := fun x hx y hy => by
          have hb := hbits x hx.1 y hy
          simp [Protocol.bitsSent, hx.2] at hb
          omega
        obtain ⟨A, B, hAS₀, hBT, hrect, hA, hB⟩ :=
          ih₀ S₀ T u' G₀.ncard (a - 1) b hv0 heval₀ hbits₀ le_rfl
        refine ⟨A, B, hAS₀.trans fun _ h => h.1, hBT, hrect, ?_, ?_⟩
        · calc u ≤ 2 * u' := hu'2
            _ ≤ 2 * (A.ncard * 2 ^ (a - 1)) := Nat.mul_le_mul_left 2 hA
            _ = A.ncard * (2 ^ (a - 1) * 2) := by ring
            _ = A.ncard * 2 ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
        · calc v ≤ 2 * G₀.ncard := by omega
            _ ≤ 2 * (B.ncard * 2 ^ (a - 1 + b)) := Nat.mul_le_mul_left 2 hB
            _ = B.ncard * (2 ^ (a - 1 + b) * 2) := by ring
            _ = B.ncard * 2 ^ (a + b) := by
                rw [← pow_succ, show a - 1 + b + 1 = a + b by omega]
      · have hv1 : 0 < G₁.ncard := by omega
        obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hv1
        obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le hu'pos hy₀.2)
        have ha : 1 ≤ a := by
          have hb := (hbits x₀ hx₀.1.1 y₀ hy₀.1).1
          simp [Protocol.bitsSent, hx₀.1.2] at hb
          omega
        have heval₁ : ∀ x ∈ S₁, ∀ y ∈ T, p₁.eval x y = f x y := fun x hx y hy => by
          simpa [Protocol.eval, hx.2] using heval x hx.1 y hy
        have hbits₁ : ∀ x ∈ S₁, ∀ y ∈ T,
            (p₁.bitsSent x y).1 ≤ a - 1 ∧ (p₁.bitsSent x y).2 ≤ b := fun x hx y hy => by
          have hb := hbits x hx.1 y hy
          simp [Protocol.bitsSent, hx.2] at hb
          omega
        obtain ⟨A, B, hAS₁, hBT, hrect, hA, hB⟩ :=
          ih₁ S₁ T u' G₁.ncard (a - 1) b hv1 heval₁ hbits₁ le_rfl
        refine ⟨A, B, hAS₁.trans fun _ h => h.1, hBT, hrect, ?_, ?_⟩
        · calc u ≤ 2 * u' := hu'2
            _ ≤ 2 * (A.ncard * 2 ^ (a - 1)) := Nat.mul_le_mul_left 2 hA
            _ = A.ncard * (2 ^ (a - 1) * 2) := by ring
            _ = A.ncard * 2 ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha]
        · calc v ≤ 2 * G₁.ncard := by omega
            _ ≤ 2 * (B.ncard * 2 ^ (a - 1 + b)) := Nat.mul_le_mul_left 2 hB
            _ = B.ncard * (2 ^ (a - 1 + b) * 2) := by ring
            _ = B.ncard * 2 ^ (a + b) := by
                rw [← pow_succ, show a - 1 + b + 1 = a + b by omega]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro S T u v a b hv heval hbits hrich
    by_cases hu : u = 0
    · subst hu
      refine ⟨∅, T, Set.empty_subset _, Set.Subset.rfl, ?_, by simp, ?_⟩
      · intro z hz
        simp at hz
      · have hT : {y ∈ T | 0 ≤ {x ∈ S | f x y = true}.ncard} ⊆ T := fun _ hy => hy.1
        calc v ≤ T.ncard := hrich.trans (Set.ncard_le_ncard hT)
          _ ≤ T.ncard * 2 ^ (a + b) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · let T₀ : Set Y := {y ∈ T | g y = false}
      let T₁ : Set Y := {y ∈ T | g y = true}
      let G : Set Y := {y ∈ T | u ≤ {x ∈ S | f x y = true}.ncard}
      let G₀ : Set Y := {y ∈ G | g y = false}
      let G₁ : Set Y := {y ∈ G | g y = true}
      have hvsum : v ≤ G₀.ncard + G₁.ncard :=
        hrich.trans (ncard_filter_union_le G g)
      have hG₀ : G₀ ⊆ {y ∈ T₀ | u ≤ {x ∈ S | f x y = true}.ncard} := fun _ hy =>
        ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
      have hG₁ : G₁ ⊆ {y ∈ T₁ | u ≤ {x ∈ S | f x y = true}.ncard} := fun _ hy =>
        ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
      by_cases hcase : G₁.ncard ≤ G₀.ncard
      · have hv0 : 0 < G₀.ncard := by omega
        obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hv0
        obtain ⟨x₀, hx₀⟩ :=
          (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hu) hy₀.1.2)
        have hb : 1 ≤ b := by
          have hb' := (hbits x₀ hx₀.1 y₀ hy₀.1.1).2
          simp [Protocol.bitsSent, hy₀.2] at hb'
          omega
        have heval₀ : ∀ x ∈ S, ∀ y ∈ T₀, p₀.eval x y = f x y := fun x hx y hy => by
          simpa [Protocol.eval, hy.2] using heval x hx y hy.1
        have hbits₀ : ∀ x ∈ S, ∀ y ∈ T₀,
            (p₀.bitsSent x y).1 ≤ a ∧ (p₀.bitsSent x y).2 ≤ b - 1 := fun x hx y hy => by
          have hb' := hbits x hx y hy.1
          simp [Protocol.bitsSent, hy.2] at hb'
          omega
        obtain ⟨A, B, hAS, hBT₀, hrect, hA, hB⟩ :=
          ih₀ S T₀ u G₀.ncard a (b - 1) hv0 heval₀ hbits₀ (Set.ncard_le_ncard hG₀)
        refine ⟨A, B, hAS, hBT₀.trans fun _ h => h.1, hrect, hA, ?_⟩
        calc v ≤ 2 * G₀.ncard := by omega
          _ ≤ 2 * (B.ncard * 2 ^ (a + (b - 1))) := Nat.mul_le_mul_left 2 hB
          _ = B.ncard * (2 ^ (a + (b - 1)) * 2) := by ring
          _ = B.ncard * 2 ^ (a + b) := by
              rw [← pow_succ, show a + (b - 1) + 1 = a + b by omega]
      · have hv1 : 0 < G₁.ncard := by omega
        obtain ⟨y₀, hy₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hv1
        obtain ⟨x₀, hx₀⟩ :=
          (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hu) hy₀.1.2)
        have hb : 1 ≤ b := by
          have hb' := (hbits x₀ hx₀.1 y₀ hy₀.1.1).2
          simp [Protocol.bitsSent, hy₀.2] at hb'
          omega
        have heval₁ : ∀ x ∈ S, ∀ y ∈ T₁, p₁.eval x y = f x y := fun x hx y hy => by
          simpa [Protocol.eval, hy.2] using heval x hx y hy.1
        have hbits₁ : ∀ x ∈ S, ∀ y ∈ T₁,
            (p₁.bitsSent x y).1 ≤ a ∧ (p₁.bitsSent x y).2 ≤ b - 1 := fun x hx y hy => by
          have hb' := hbits x hx y hy.1
          simp [Protocol.bitsSent, hy.2] at hb'
          omega
        obtain ⟨A, B, hAS, hBT₁, hrect, hA, hB⟩ :=
          ih₁ S T₁ u G₁.ncard a (b - 1) hv1 heval₁ hbits₁ (Set.ncard_le_ncard hG₁)
        refine ⟨A, B, hAS, hBT₁.trans fun _ h => h.1, hrect, hA, ?_⟩
        calc v ≤ 2 * G₁.ncard := by omega
          _ ≤ 2 * (B.ncard * 2 ^ (a + (b - 1))) := Nat.mul_le_mul_left 2 hB
          _ = B.ncard * (2 ^ (a + (b - 1)) * 2) := by ring
          _ = B.ncard * 2 ^ (a + b) := by
              rw [← pow_succ, show a + (b - 1) + 1 = a + b by omega]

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
public theorem richness_lemma_wanted {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (u v a b : ℕ) (hv : 0 < v) (hRich : IsRich f u v)
    (p : Protocol X Y) (hp : p.Computes f) (hab : p.IsABProtocol a b) :
    ∃ (A : Set X) (B : Set Y),
      IsOneRectangle f A B ∧ u ≤ A.ncard * 2 ^ a ∧ v ≤ B.ncard * 2 ^ (a + b) := by
  have hrich : v ≤ {y ∈ (Set.univ : Set Y) |
      u ≤ {x ∈ (Set.univ : Set X) | f x y = true}.ncard}.ncard := by
    simpa [IsRich] using hRich
  obtain ⟨A, B, -, -, hrect, hA, hB⟩ := richness_ind f p Set.univ Set.univ u v a b hv
    (fun x _ y _ => hp x y) (fun x _ y _ => hab x y) hrich
  exact ⟨A, B, hrect, hA, hB⟩

end MathlibExt.TheoryOfComputation.RichnessLemmaWanted
