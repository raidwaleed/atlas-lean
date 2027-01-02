/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LWEWithSecretDistribution
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Distinguisher-based secret recovery for sparse LWE secrets

A trained model's predictions on test vectors, and on the same vectors with one coordinate
shifted by an offset, give each secret coordinate a distinguisher score. For each candidate
weight `h`, the procedure selects the `h` coordinates with the largest scores, breaking ties by a
fixed priority permutation, and returns the binary candidate secret on that support. This module
defines the procedure and its sampling laws: generic, SALSA VERDE and SALSA PICANTE.

## Main definitions

* `Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret.distinguisherBasedSecretRecovery`: the
  candidate-support procedure and its sampling laws, with their defining properties.

## Implementation notes

The `h` selected coordinates are those with fewer than `h` coordinates ahead of them in the
order that puts larger scores first and breaks ties by smaller priority, a strict total order
because the priority is a permutation.

## References

* C. Y. Li, E. Wenger, Z. Allen-Zhu, F. Charton and K. Lauter, *SALSA VERDE: a machine learning
  attack on Learning With Errors with sparse small secrets*, NeurIPS 36 (2023), §§2–3 (not read;
  unverified).
* C. Y. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton and K. Lauter,
  *SALSA PICANTE: a machine learning attack on LWE with binary secrets*, CCS (2023), §4.3 (not
  read; unverified).
* E. Wenger, M. Chen, F. Charton and K. Lauter, *SALSA: Attacking Lattice Cryptography with
  Transformers*, NeurIPS 35 (2022), §4.3 and Appendix C.2 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

/-- **Distinguisher score.** For a model `M` with outputs read as integers in `[0, q)`, test
vectors `a t` and offsets `K t`, the score of coordinate `i` is
`∑ t, |M(a t) - M(a t + K t eᵢ)|`, with subtraction and absolute value in `ℤ`. -/
def distinguisherScore {n q T : ℕ} (M : (Fin n → ZMod q) → Fin q)
    (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q) (i : Fin n) : ℤ :=
  ∑ t, |((M (a t)).val : ℤ) -
    ((M (Function.update (a t) i (a t i + K t))).val : ℤ)|

/-- **SALSA VERDE offset interval.** The integer representatives `k` in `[0, q)` with
`0.3 q < k < 0.7 q`. -/
def verdeInterval (q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun k => 3 * q < 10 * k.val ∧ 10 * k.val < 7 * q

/-- **SALSA VERDE offset law.** For a nonempty offset interval, `128` independent offsets, each
uniform on the integer representatives in the interval, read in `ZMod q`. -/
def verdeOffsets (q : ℕ) (hI : (verdeInterval q).Nonempty) :
    PMF (Fin 128 → ZMod q) := by
  letI : Nonempty {k : Fin q // k ∈ verdeInterval q} :=
    ⟨⟨hI.choose, hI.choose_spec⟩⟩
  exact (uniformOfFintype (Fin 128 → {k : Fin q // k ∈ verdeInterval q})).map
    fun K t => ((K t).val.val : ZMod q)

/-- **Recovery output.** A candidate support together with a candidate secret. -/
abbrev RecoveryOutput (n q : ℕ) := Finset (Fin n) × (Fin n → ZMod q)

/-- **Recovery family.** A recovery output for each weight in a finite range `H`. -/
abbrev RecoveryFamily (n q : ℕ) (H : Finset (Fin (n + 1))) :=
  {h : Fin (n + 1) // h ∈ H} → RecoveryOutput n q

/-- **Distinguisher recovery data.** A candidate-support procedure `choose` (test vectors,
offsets and a weight to a recovery output) and its generic, SALSA VERDE and SALSA PICANTE sampling
laws for a range of weights. -/
structure DistinguisherRecoveryData (n q : ℕ) where
  /-- The candidate-support procedure for `T` test vectors, offsets and a weight. -/
  choose : (T : ℕ) → (Fin T → Fin n → ZMod q) → (Fin T → ZMod q) →
    Fin (n + 1) → RecoveryOutput n q
  /-- The generic sampling law of the recovery family. -/
  sample : (T : ℕ) → PMF (Fin T → Fin n → ZMod q) → PMF (Fin T → ZMod q) →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)
  /-- The SALSA VERDE sampling law of the recovery family. -/
  verde : (μTrain : PMF (Fin n → ZMod q)) →
    (μReduced : PMF (Fin 128 → Fin n → ZMod q)) →
    (∀ t : Fin 128, μReduced.map (fun a => a t) = μTrain) →
    (verdeInterval q).Nonempty →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)
  /-- The SALSA PICANTE sampling law of the recovery family. -/
  picante : (T : ℕ) → PMF (Fin T → ZMod q) →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)

-- `hn` and `hq` belong to the wanted statement; the construction does not need them.
set_option linter.unusedVariables false in
/-- **Distinguisher-based secret recovery for sparse LWE secrets.**

For positive dimension `n`, modulus `q ≥ 2`, a supplied model
`M : (Fin n → ZMod q) → Fin q`, and a fixed priority permutation `priority`, provide
a candidate-support procedure. Model outputs are read as integers in `[0,q)`.
On `T` supplied test vectors and modular offsets `K`, coordinate `i` has score
`∑ t, |M(a t) - M(a t + K t eᵢ)|`, with subtraction and absolute value in `ℤ`.
For each weight `h ≤ n`, select exactly `h` coordinates in decreasing score order;
equal scores favor smaller `priority i`. The binary candidate is `1` on that support
and `0` elsewhere, reduced by the existing `reduceSecret`.

For a supplied finite range `H ⊆ {0, …, n}`, return the family of candidates for
every weight in `H`, using the same draws. The generic sampling law draws the test
batch and offset batch independently from supplied laws, then applies the procedure.
SALSA VERDE uses `128` held-out reduced vectors, each with the training-vector law,
and independent offsets uniform on the integer representatives in `(0.3q,0.7q)`;
this finite interval is required to be nonempty. The held-out batch law is supplied
and need not be uniform. SALSA PICANTE uses independent uniform coordinates in
`[0,q)` for its test vectors and a supplied offset law. Both compare the two model
predictions. The trained model and its data law are inputs; no accuracy hypothesis
or successful-recovery conclusion is imposed. Residual checking is external.

Sources: C. Y. Li, E. Wenger, Z. Allen-Zhu, F. Charton, and K. Lauter,
“SALSA VERDE: a machine learning attack on Learning With Errors with sparse small
secrets”, NeurIPS 36 (2023), arXiv:2306.11641v2, §§2–3;
C. Y. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton, and K. Lauter,
“SALSA PICANTE: a machine learning attack on LWE with binary secrets”, CCS (2023),
arXiv:2303.04178v3, §4.3, https://doi.org/10.1145/3576915.3623076;
E. Wenger, M. Chen, F. Charton, and K. Lauter, “SALSA: Attacking Lattice Cryptography
with Transformers”, NeurIPS 35 (2022), arXiv:2207.04785v2, §4.3 and Appendix C.2. -/
def distinguisherBasedSecretRecovery {n q : ℕ} [NeZero q]
    (hn : 1 ≤ n) (hq : 2 ≤ q) (M : (Fin n → ZMod q) → Fin q)
    (priority : Equiv.Perm (Fin n)) :
    {d : DistinguisherRecoveryData n q //
      (∀ (T : ℕ) (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q)
          (h : Fin (n + 1)),
        let S := (d.choose T a K h).1
        S.card = h.val ∧
        (∀ i ∈ S, ∀ j ∉ S,
          distinguisherScore M a K j < distinguisherScore M a K i ∨
            (distinguisherScore M a K i = distinguisherScore M a K j ∧
              priority i < priority j)) ∧
        (d.choose T a K h).2 =
          reduceSecret q (fun i => if i ∈ S then (1 : ℤ) else 0)) ∧
      (∀ (T : ℕ) (μA : PMF (Fin T → Fin n → ZMod q))
          (μK : PMF (Fin T → ZMod q)) (H : Finset (Fin (n + 1))),
        d.sample T μA μK H = μA.bind fun a =>
          μK.map fun K => fun h => d.choose T a K h.val) ∧
      (∀ (μTrain : PMF (Fin n → ZMod q))
          (μReduced : PMF (Fin 128 → Fin n → ZMod q))
          (hReduced : ∀ t : Fin 128, μReduced.map (fun a => a t) = μTrain)
          (hI : (verdeInterval q).Nonempty) (H : Finset (Fin (n + 1))),
        d.verde μTrain μReduced hReduced hI H =
          d.sample 128 μReduced (verdeOffsets q hI) H) ∧
      (∀ (T : ℕ) (μK : PMF (Fin T → ZMod q)) (H : Finset (Fin (n + 1))),
        d.picante T μK H =
          d.sample T (uniformOfFintype (Fin T → Fin n → ZMod q)) μK H)} :=
  let choose : (T : ℕ) → (Fin T → Fin n → ZMod q) → (Fin T → ZMod q) →
      Fin (n + 1) → RecoveryOutput n q := fun T a K h =>
    let key : Fin n → ℤ ×ₗ Fin n := fun i => toLex (-distinguisherScore M a K i, priority i)
    let S := Finset.univ.filter fun i =>
      (Finset.univ.filter fun j => key j < key i).card < h.val
    (S, reduceSecret q (fun i => if i ∈ S then (1 : ℤ) else 0))
  let sample : (T : ℕ) → PMF (Fin T → Fin n → ZMod q) → PMF (Fin T → ZMod q) →
      (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H) := fun T μA μK H =>
    μA.bind fun a => μK.map fun K => fun h => choose T a K h.val
  ⟨{ choose := choose
     sample := sample
     verde := fun _ μReduced _ hI H => sample 128 μReduced (verdeOffsets q hI) H
     picante := fun T μK H => sample T (uniformOfFintype (Fin T → Fin n → ZMod q)) μK H },
   fun T a K h => by
     -- Selecting by rank in a strict total order gives exactly `h` coordinates, each ahead of
     -- every unselected one.
     have main : ∀ key : Fin n → ℤ ×ₗ Fin n, Function.Injective key →
         (Finset.univ.filter fun i =>
            (Finset.univ.filter fun j => key j < key i).card < h.val).card = h.val ∧
         ∀ i ∈ Finset.univ.filter (fun i =>
            (Finset.univ.filter fun j => key j < key i).card < h.val),
         ∀ j ∉ Finset.univ.filter (fun i =>
            (Finset.univ.filter fun j => key j < key i).card < h.val),
         key i < key j := by
       intro key hkey
       have mono : ∀ i j, key j < key i →
           (Finset.univ.filter fun l => key l < key j).card <
             (Finset.univ.filter fun l => key l < key i).card := by
         intro i j hji
         apply Finset.card_lt_card
         refine ⟨fun l hl => ?_, fun hsub => ?_⟩
         · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
           exact lt_trans hl hji
         · have hj := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩)
           simp at hj
       have rinj : Function.Injective fun i =>
           (Finset.univ.filter fun l => key l < key i).card := by
         intro i j hij
         simp only at hij
         rcases lt_trichotomy (key i) (key j) with hlt | heq | hgt
         · have := mono j i hlt
           omega
         · exact hkey heq
         · have := mono i j hgt
           omega
       have rlt : ∀ i, (Finset.univ.filter fun l => key l < key i).card < n := by
         intro i
         have hss : (Finset.univ.filter fun l => key l < key i) ⊂ Finset.univ :=
           Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, lt_irrefl _⟩
         have hlt := Finset.card_lt_card hss
         rwa [Finset.card_univ, Fintype.card_fin] at hlt
       have himage : Finset.univ.image (fun i =>
           (Finset.univ.filter fun l => key l < key i).card) = Finset.range n := by
         apply Finset.eq_of_subset_of_card_le
         · intro x hx
           simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
           obtain ⟨i, rfl⟩ := hx
           exact Finset.mem_range.2 (rlt i)
         · rw [Finset.card_image_of_injective _ rinj]
           simp
       have hh : h.val ≤ n := Nat.lt_succ_iff.mp h.isLt
       refine ⟨?_, ?_⟩
       · rw [← Finset.card_image_of_injective _ rinj]
         have hS : (Finset.univ.filter fun i =>
             (Finset.univ.filter fun j => key j < key i).card < h.val).image
               (fun i => (Finset.univ.filter fun l => key l < key i).card) =
             Finset.range h.val := by
           ext x
           simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_range]
           constructor
           · rintro ⟨i, hi, rfl⟩
             exact hi
           · intro hx
             have hx' : x ∈ Finset.univ.image (fun i =>
                 (Finset.univ.filter fun l => key l < key i).card) := by
               rw [himage]
               exact Finset.mem_range.2 (by omega)
             simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
             obtain ⟨i, rfl⟩ := hx'
             exact ⟨i, hx, rfl⟩
         rw [hS, Finset.card_range]
       · intro i hi j hj
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
         rcases lt_trichotomy (key i) (key j) with hlt | heq | hgt
         · exact hlt
         · exact absurd (hkey heq ▸ hi) hj
         · have := mono i j hgt
           omega
     have hinj : Function.Injective
         (fun i : Fin n => toLex (-distinguisherScore M a K i, priority i)) := by
       intro i j hij
       exact priority.injective (congrArg Prod.snd (toLex.injective hij))
     obtain ⟨hcard, hord⟩ := main _ hinj
     refine ⟨hcard, fun i hi j hj => ?_, rfl⟩
     have hij := hord i hi j hj
     simp only [Prod.Lex.toLex_lt_toLex] at hij
     rcases hij with h₁ | ⟨h₁, h₂⟩
     · left
       omega
     · right
       exact ⟨by omega, h₂⟩,
   fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
