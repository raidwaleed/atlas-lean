/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Clouds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The port graph for preprocessing

Each port is one of a global expander step, a step in the local equality graph, the matching
between the two occurrences of an original constraint, or an unrestricted loop. The matching
fixes every unused site, and local steps fix every site outside the enumerated clouds.
-/

@[expose] public section
noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
open MathlibExt.Combinatorics DinurGraphPowering

variable (S : Seed) (I : CSPInstance)

abbrev Port := Fin S.degree
abbrev Extra := Port S ⊕ Bool
abbrev Tag := Port S ⊕ Extra S

def arity := Fintype.card (Tag S)

def tag : Tag S ≃ Fin (arity S) := Fintype.equivFin (Tag S)

def place? (x : ℕ) := decide (x < (names S I).length)

def used (x : ℕ) := decide ((readOcc S I x).1 < I.2.2.length) &&
  decide (number S I (readOcc S I x) = x)

def partner (x : ℕ) := if used S I x then number S I (flip (readOcc S I x)) else x

def jump (x i : ℕ) : ℕ × ℕ :=
  let p := address S I x
  let y := turn (localNet S I p.1) p.2 i
  if place? S I x then (place S I p.1 y.1, y.2) else (x, i)

variable {S I}

private theorem position_val (S : Seed) {o : Occ} (ho : o ∈ sides I) :
    (position S ho).val = number S I o := rfl

theorem used_position (S : Seed) {o : Occ} (ho : o ∈ sides I) : used S I (position S ho) := by
  rw [used, read_position, position_val]
  simp [side_iff.mp ho]

private theorem partner_position (S : Seed) {o : Occ} (ho : o ∈ sides I) :
    partner S I (position S ho) = (position S (flip_mem ho)).val := by
  rw [partner, ite_eq_left (used_position S ho), read_position]; rfl

theorem used_iff (x : Site S I) : used S I x ↔ ∃ o, ∃ ho : o ∈ sides I, position S ho = x := by
  constructor
  · intro h
    rw [used, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨_, side_iff.mpr h.1, Fin.ext h.2⟩
  · rintro ⟨o, ho, rfl⟩
    exact used_position S ho

theorem partner_lt (x : Site S I) : partner S I x < (network S I).length := by
  by_cases h : used S I x
  · obtain ⟨o, ho, rfl⟩ := (used_iff x).mp h
    rw [partner_position]
    exact Fin.isLt _
  · rw [partner, ite_eq_right h]; exact x.isLt

def mate (x : Site S I) : Site S I := ⟨_, partner_lt x⟩

theorem mate_position (S : Seed) {o : Occ} (ho : o ∈ sides I) :
    mate (position S ho) = position S (flip_mem ho) := Fin.ext (partner_position S ho)

private theorem mate_mate (x : Site S I) : mate (mate x) = x := by
  by_cases h : used S I x
  · obtain ⟨o, ho, rfl⟩ := (used_iff x).mp h
    rw [mate_position, mate_position]
    have he : flip (flip o) = o := by simp [flip]
    exact Fin.ext (congrArg (number S I) he)
  · have he : mate x = x := Fin.ext (ite_eq_right h)
    rw [he, he]

private theorem place_embed {v : ℕ} (hv : v ∈ active I) (i : Copy S I v) :
    place? S I (embed hv i) :=
  decide_eq_true (List.idxOf_lt_length_of_mem (names_iff.mpr ⟨hv, i.isLt⟩))

theorem locate (x : Site S I) (h : place? S I x) :
    ∃ v, ∃ hv : v ∈ active I, ∃ i : Copy S I v, embed hv i = x := by
  have hx : x.val < (names S I).length := of_decide_eq_true h
  obtain ⟨v, i, he⟩ : ∃ v i, (names S I)[x.val] = (v, i) := ⟨_, _, rfl⟩
  obtain ⟨hv, hi⟩ := names_iff.mp (show (v, i) ∈ names S I from he ▸ List.getElem_mem hx)
  refine ⟨v, hv, ⟨i, hi⟩, Fin.ext ?_⟩
  change (names S I).idxOf (v, i) = _
  rw [← he]
  exact (List.nodup_dedup _).idxOf_getElem _ _

def netOf (S : Seed) (xs : List Unit) : RotationMap (Fin (S.build xs).length) (Port S) :=
  (S.construction xs).2.2.2.choose

theorem net_spec (S : Seed) (xs : List Unit) :
    (netOf S xs).IsNDLambdaGraph (2 / 5) ∧
    ∀ (x : Fin (S.build xs).length) (i : Port S), turn (S.build xs) x i =
      (((netOf S xs).rot (x, i)).1.val, ((netOf S xs).rot (x, i)).2.val) :=
  (S.construction xs).2.2.2.choose_spec

def localGraph (S : Seed) (I : CSPInstance) (v : ℕ) : RotationMap (Copy S I v) (Port S) :=
  netOf S ((incidence I v).map fun _ => ())

def globalGraph (S : Seed) (I : CSPInstance) : RotationMap (Site S I) (Port S) :=
  netOf S ((names S I).map fun _ => ())

private theorem jump_embed {v : ℕ} (hv : v ∈ active I) (x : Copy S I v) (j : Port S) :
    jump S I (embed hv x) j =
      (embed hv ((localGraph S I v).rot (x, j)).1 |>.val,
        ((localGraph S I v).rot (x, j)).2.val) := by
  have ht : turn (localNet S I v) x j =
      (((localGraph S I v).rot (x, j)).1.val, ((localGraph S I v).rot (x, j)).2.val) :=
    (net_spec S _).2 x j
  simp only [jump, address_embed, place_embed, ite_true, ht]
  rfl

theorem jump_lt (x : Site S I) (i : Port S) :
    (jump S I x i).1 < (network S I).length ∧ (jump S I x i).2 < S.degree := by
  by_cases h : place? S I x
  · obtain ⟨v, hv, y, rfl⟩ := locate x h
    rw [jump_embed]
    exact ⟨Fin.isLt _, Fin.isLt _⟩
  · simp only [jump, ite_eq_right h]; exact ⟨x.isLt, i.isLt⟩

def localTurn (x : Site S I) (i : Port S) : Site S I × Port S :=
  (⟨_, (jump_lt x i).1⟩, ⟨_, (jump_lt x i).2⟩)

theorem localTurn_embed {v : ℕ} (hv : v ∈ active I) (x : Copy S I v) (j : Port S) :
    localTurn (embed hv x) j =
      (embed hv ((localGraph S I v).rot (x, j)).1, ((localGraph S I v).rot (x, j)).2) := by
  exact Prod.ext (Fin.ext (congrArg Prod.fst (jump_embed hv x j)))
    (Fin.ext (congrArg Prod.snd (jump_embed hv x j)))

private theorem localTurn_twice (x : Site S I) (i : Port S) :
    localTurn (localTurn x i).1 (localTurn x i).2 = (x, i) := by
  by_cases h : place? S I x
  · obtain ⟨v, hv, y, rfl⟩ := locate x h
    simp only [localTurn_embed, Prod.mk.eta, RotationMap.rot_rot]
  · have he : localTurn x i = (x, i) := by
      apply Prod.ext <;> apply Fin.ext <;> simp [localTurn, jump, h]
    rw [he]; exact he

def localWires (S : Seed) (I : CSPInstance) : RotationMap (Site S I) (Extra S) where
  rot p := match p.2 with
    | .inl j => ((localTurn p.1 j).1, .inl (localTurn p.1 j).2)
    | .inr false => (mate p.1, .inr false)
    | .inr true => (p.1, .inr true)
  rot_rot := by
    rintro ⟨x, i | b⟩
    · simp [localTurn_twice]
    · cases b <;> simp [mate_mate]

def wires (S : Seed) (I : CSPInstance) := overlay (globalGraph S I) (localWires S I)

def graph (S : Seed) (I : CSPInstance) := (wires S I).relabel (tag S)

def lamBound (S : Seed) : ℝ := 2 * S.degree + 1

theorem arity_eq (S : Seed) : arity S = 2 * S.degree + 2 := by
  simp only [arity, Tag, Extra, Port, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

theorem spectral (S : Seed) (I : CSPInstance) :
    SpectralExpander.IsSpectralBound (graph S I).adjMatrix (lamBound S) := by
  rw [graph, RotationMap.adjMatrix_relabel]
  apply overlay_bound (localWires S I) (net_spec S _).1
  · simp [Extra, Port]
  · have := Nat.mul_le_mul S.nontrivial S.nontrivial
    rw [Seed.degree, Fintype.card_prod]; exact this

theorem loop (x : Site S I) : ∃ i, ((graph S I).rot (x, i)).1 = x := by
  exact ⟨tag S (.inr (.inr true)), by simp [graph, RotationMap.relabel, wires, overlay, localWires]⟩

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
