/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.FilteredTensorSums

/-! # Tests for adapted bases and tensor products of filtered ideals -/

open Algebra.TensorProduct FilteredTensorSums Set Submodule
open scoped TensorProduct

variable {k : Type*} [Field k]

-- A repeated subspace need not have finite dimension or finite codimension.
example {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V) :
    ∃ E : Set V, LinearIndepOn k id E ∧ span k E = ⊤ ∧ span k (E ∩ (W : Set V)) = W := by
  let U (i : Fin 3) := if i = 0 then ⊤ else W
  have hU : Antitone U := by
    intro i j hij
    by_cases hi : i = 0
    · simp [U, hi]
    · have hj : j ≠ 0 := fun h => hi (Fin.le_zero_iff.mp (h ▸ hij))
      simp [U, hi, hj]
  obtain ⟨E, hE, hspan, h⟩ := (exists_adapted_set U hU (by simp [U])).1
  exact ⟨E, hE, hspan, by simpa [U] using h 2⟩

-- At length zero the given basis itself works.
example {V : Type*} [AddCommGroup V] [Module k V] (E : Set V)
    (hli : LinearIndepOn k id E) (hspan : span k E = ⊤) :
    IsAdapted (fun _ : Fin 1 => (⊤ : Submodule k V)) E :=
  (exists_adapted_set _ antitone_const rfl).2 rfl E hli hspan

variable (k) {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

-- Membership of a tensor basis vector detects both ideal memberships.
example {s : ℕ} (P : Fin (s + 1) → Ideal A) (Q : Fin (s + 1) → Ideal B)
    (hP : Antitone P) (hP₀ : P 0 = ⊤) (hQ : Antitone Q) (hQ₀ : Q 0 = ⊤)
    {E : Set A} {F : Set B} (hE : IsAdapted (fun i => (P i).restrictScalars k) E)
    (hF : IsAdapted (fun i => (Q i).restrictScalars k) F) (x : E) (y : F) (i j : Fin (s + 1)) :
    let L := (includeLeftRingHom : A →+* A ⊗[k] B)
    let R := (includeRightRingHom : B →+* A ⊗[k] B)
    (x : A) ⊗ₜ[k] (y : B) ∈ (P i).map L * (Q j).map R ↔ (x : A) ∈ P i ∧ (y : B) ∈ Q j := by
  intro L R
  obtain ⟨a, b, d, ha, hb, hd, h⟩ :=
    (extended_product_eq_span k P Q hP hP₀ hQ hQ₀).2 E F ⟨hE, hF⟩
  change _ ∈ ((P i).map L * (Q j).map R).restrictScalars k ↔ _
  rw [h, ← hd x y, d.self_mem_span_image]
  exact and_congr ⟨fun hi => hP hi (ha x).1, fun hx => (ha x).2 hx⟩
    ⟨fun hj => hQ hj (hb y).1, fun hy => (hb y).2 hy⟩

-- At length zero a single product equals the empty intersection.
example : (⊤ : Ideal A).map (includeLeftRingHom : A →+* A ⊗[k] B) *
    (⊤ : Ideal B).map (includeRightRingHom : B →+* A ⊗[k] B) = ⊤ := by
  simpa only [iSup_const, iInf_of_empty] using antidiagonal_eq_inter k
    (fun _ : Fin 1 => (⊤ : Ideal A)) (fun _ : Fin 1 => (⊤ : Ideal B))
    antitone_const rfl antitone_const rfl

-- At length two the sums have indices (1, 2) and (2, 1), not (1, 1) and (2, 0).
example (P : Fin 3 → Ideal A) (Q : Fin 3 → Ideal B)
    (hP : Antitone P) (hP₀ : P 0 = ⊤) (hQ : Antitone Q) (hQ₀ : Q 0 = ⊤) (z : A ⊗[k] B) :
    let L := (includeLeftRingHom : A →+* A ⊗[k] B)
    let R := (includeRightRingHom : B →+* A ⊗[k] B)
    z ∈ (⨆ i, (P i).map L * (Q i.rev).map R) ↔
      z ∈ (P 1).map L ⊔ (Q 2).map R ∧ z ∈ (P 2).map L ⊔ (Q 1).map R := by
  intro L R
  rw [antidiagonal_eq_inter k P Q hP hP₀ hQ hQ₀, Ideal.mem_iInf, Fin.forall_fin_two]
  rfl
