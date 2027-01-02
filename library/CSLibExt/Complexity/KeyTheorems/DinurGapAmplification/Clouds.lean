/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.PreprocessBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Numbering copies of variables

A constraint has two occurrences, even when its endpoints coincide. Number the occurrences
of each variable consecutively in a cloud. Pad each cloud up to the size produced by the
expander generator. Concatenate those lists of vertices and pad once more for the global
expander. The construction enumerates only active variables, not the binary variable count.

Source for degree splitting: I. Dinur, *The PCP Theorem by Gap Amplification*,
ECCC TR05-046, original version of 16 April 2005, §3.1, Lemma 3.2.
-/

@[expose] public section

noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud

open Cslib.Complexity.PolynomialEncoding MathlibExt.Combinatorics

variable (S : Seed) (I : CSPInstance)

abbrev Occ := ℕ × Bool

def sides : List Occ := (List.range I.2.2.length).flatMap fun j => [(j, false), (j, true)]

def row (i : ℕ) := I.2.2.getD i (0, 0, [])

def owner (o : Occ) := if o.2 then (row I o.1).2.1 else (row I o.1).1

def flip (o : Occ) : Occ := (o.1, !o.2)

def active := ((sides I).map (owner I)).dedup

def incidence (v : ℕ) := (sides I).filter fun o => decide (owner I o = v)

def localNet (v : ℕ) := S.build ((incidence I v).map fun _ => ())

def names := ((active I).flatMap fun v =>
  (List.range (localNet S I v).length).map fun i => (v, i)).dedup

def network := S.build ((names S I).map fun _ => ())

abbrev Site := Fin (network S I).length
abbrev Copy (v : ℕ) := Fin (localNet S I v).length

def place (v i : ℕ) := (names S I).idxOf (v, i)

def address (x : ℕ) := (names S I).getD x (0, 0)

def number (o : Occ) := place S I (owner I o) ((incidence I (owner I o)).idxOf o)

def readOcc (x : ℕ) :=
  (incidence I (address S I x).1).getD (address S I x).2 (I.2.2.length, false)

variable {S I}

theorem side_iff {o : Occ} : o ∈ sides I ↔ o.1 < I.2.2.length := by
  obtain ⟨i, b⟩ := o
  cases b <;> simp [sides]

theorem flip_mem {o : Occ} (ho : o ∈ sides I) : flip o ∈ sides I := by
  rw [side_iff]; exact (side_iff (o := o)).mp ho

theorem owner_mem {o : Occ} (ho : o ∈ sides I) : owner I o ∈ active I :=
  List.mem_dedup.mpr (List.mem_map_of_mem ho)

theorem inc_mem {o : Occ} (ho : o ∈ sides I) : o ∈ incidence I (owner I o) :=
  List.mem_filter.mpr ⟨ho, by simp⟩

theorem local_length (S : Seed) (I : CSPInstance) (v : ℕ) :
    (incidence I v).length ≤ (localNet S I v).length ∧
    (localNet S I v).length ≤ S.base * ((incidence I v).length + 1) ∧
    0 < (localNet S I v).length := by
  obtain ⟨h, h', hp, -⟩ := S.construction ((incidence I v).map fun _ => ())
  simpa only [localNet, List.length_map] using And.intro h (And.intro h' hp)

theorem names_iff {v i : ℕ} : (v, i) ∈ names S I ↔ v ∈ active I ∧ i < (localNet S I v).length := by
  simp [names]

theorem global_length (S : Seed) (I : CSPInstance) :
    (names S I).length ≤ (network S I).length ∧
    (network S I).length ≤ S.base * ((names S I).length + 1) ∧ 0 < (network S I).length := by
  obtain ⟨h, h', hp, -⟩ := S.construction ((names S I).map fun _ => ())
  simpa only [network, List.length_map] using And.intro h (And.intro h' hp)

theorem place_lt {v i : ℕ} (hv : v ∈ active I) (hi : i < (localNet S I v).length) :
    place S I v i < (network S I).length :=
  (List.idxOf_lt_length_of_mem (names_iff.mpr ⟨hv, hi⟩)).trans_le (global_length S I).1

def embed {v : ℕ} (hv : v ∈ active I) (i : Copy S I v) : Site S I :=
  ⟨place S I v i, place_lt hv i.isLt⟩

theorem address_embed {v : ℕ} (hv : v ∈ active I) (i : Copy S I v) :
    address S I (embed hv i) = (v, i.val) := by
  have h : (v, i.val) ∈ names S I := names_iff.mpr ⟨hv, i.isLt⟩
  simp [address, embed, place, List.getD_eq_getElem?_getD, List.getElem?_idxOf h]

def rank (S : Seed) {o : Occ} (ho : o ∈ sides I) : Copy S I (owner I o) :=
  ⟨_, (List.idxOf_lt_length_of_mem (inc_mem ho)).trans_le (local_length S I _).1⟩

def position (S : Seed) {o : Occ} (ho : o ∈ sides I) := embed (owner_mem ho) (rank S ho)

theorem read_position (S : Seed) {o : Occ} (ho : o ∈ sides I) :
    readOcc S I (position S ho) = o := by
  rw [readOcc, position, address_embed]
  simp only [rank, List.getD_eq_getElem?_getD, List.getElem?_idxOf (inc_mem ho)]
  rfl

theorem position_inj {o p : Occ} (ho : o ∈ sides I) (hp : p ∈ sides I)
    (he : position S ho = position S hp) : o = p := by
  have := congrArg (fun x : Site S I => readOcc S I x) he
  simpa only [read_position] using this

private theorem length_sides (I : CSPInstance) : (sides I).length = 2 * I.2.2.length := by
  simp [sides, List.length_flatMap, List.map_const', smul_eq_mul, mul_comm]

private theorem length_groups (I : CSPInstance) :
    ((active I).map fun v => (incidence I v).length).sum = (sides I).length := by
  have h := List.sum_map_count_dedup_eq_length ((sides I).map (owner I))
  simp only [List.length_map, List.count_eq_countP, List.countP_map, Function.comp_def] at h
  simpa only [active, incidence, Bool.beq_eq_decide_eq, List.countP_eq_length_filter] using h

def overhead (S : Seed) := S.base * (4 * S.base + 1)

theorem network_bound (S : Seed) {I : CSPInstance} (hm : 0 < I.2.2.length) :
    (network S I).length ≤ overhead S * I.2.2.length := by
  have ha : (active I).length ≤ (sides I).length := by
    unfold active
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
  have hn : (names S I).length ≤ S.base * (4 * I.2.2.length) := by
    unfold names
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range]
    refine (List.sum_le_sum (l := active I) (f := fun v => (localNet S I v).length)
      (g := fun v => S.base * ((incidence I v).length + 1)) fun v _ =>
        (local_length S I v).2.1).trans ?_
    rw [List.sum_map_mul_left, List.sum_map_add, length_groups, List.map_const',
      List.sum_replicate, smul_eq_mul]
    apply Nat.mul_le_mul_left
    rw [length_sides] at ha ⊢
    omega
  apply (global_length S I).2.1.trans
  unfold overhead
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
