/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors

For every natural number `m ≥ 2`, `satDec_polyManyOneRed_expectedRetrievalCostFixedSectors`
gives a polynomial-time many-one reduction from SAT to EXPECTED RETRIEVAL COST with `m` sectors
(`expectedRetrievalCostFixedSectorsDec m`). It composes the library's reductions from SAT to
CLIQUE, INDEPENDENT SET, VERTEX COVER, SUBSET SUM and PARTITION with a map from PARTITION to
EXPECTED RETRIEVAL COST with `m` sectors.

The identity: for `m ≥ 2` the latency satisfies `d(i, i) = m - 1`, and `d(i, j) + d(j, i) = m - 2`
for `i ≠ j`. Hence, for an allocation whose sector probabilities `p(R₁), …, p(Rₘ)` sum to `1`, the
cost equals `(m - 2) / 2 + (m / 2) · ∑ᵢ p(Rᵢ)²`, which is
`(m - 1) / 2 + (m / 2) · ∑ᵢ (p(Rᵢ) - 1 / m)²`. Such an allocation has cost at most `(m - 1) / 2`
exactly when every sector has probability `1 / m`.

The map `toERC m` takes a list `a₁, …, aₙ` of natural numbers with sum `S` (a PARTITION
instance; it is a yes-instance when some sublist has sum `s` with `2 * s = S`):
- If `S = 0`, the output is `yesInst m`: `m` records of probability `(1, m)` and the bound
  `(m - 1, 2)`. It is well formed and a yes-instance (one record in each sector). The PARTITION
  instance is a yes-instance too (the empty sublist).
- If `S ≠ 0`, the output is `scaled m as`: the records of probabilities `(2 aᵢ, m S)` for
  `i = 1, …, n`, then `m - 2` records of probability `(1, m)`, and the bound `(m - 1, 2)`. It is
  well formed: every denominator is positive, every numerator is at most its denominator, and the
  probabilities sum to `2 / m + (m - 2) / m = 1`. If some sublist has sum `s` with `2 * s = S`,
  the allocation that puts the records of that sublist into the first sector, the records of the
  other `aᵢ` into the second sector and each added record into its own one of the other `m - 2`
  sectors has every sector nonempty (since `0 < s` and `0 < S - s`) and every sector probability
  `1 / m`, so its cost is `(m - 1) / 2`. Conversely, if some allocation with every sector nonempty
  has cost at most `(m - 1) / 2`, every sector has probability `1 / m`; at most `m - 2` sectors
  hold an added record, so some sector holds none, and the `aᵢ` whose records it holds form a
  sublist with sum `s` with `2 * s = S`.

A bit string that does not decode as a list of natural numbers goes to `rejected`: no records and
the bound `(0, 0)`. It is not well formed, since its probabilities sum to `0`.

Polynomial time: `toERC m` is raw polynomial-time (`PolyRaw`). It is built from the sum of the
list, binary multiplication, a map over the list, appending, pairing, a test for equality with `0`
and constants (for fixed `m`, the list of the `m - 2` added records is a constant).
`PolyRaw.decodeElim` lifts it to bit strings.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR4] EXPECTED RETRIEVAL COST, comment, and problem
[SP19] MINIMUM SUM OF SQUARES, comment (not read; unverified); R. A. Cody and E. G. Coffman, Jr.,
*Record allocation for minimizing expected retrieval costs on drum-like storage devices*, Journal
of the ACM 23 (1976), 103-115, doi:10.1145/321921.321933 (not read; unverified). The map above is
derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

open MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost
  (toRat retrievalCost sectorProb latency)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The cost identity -/

-- For `m ≥ 2`, `d(i, j) + d(j, i)` is `m - 2` for `i ≠ j` and `2 (m - 1)` for `i = j`.
private theorem latency_add_latency {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (latency m i j : ℚ) + latency m j i = ((m : ℚ) - 2) + if i = j then (m : ℚ) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hnat : latency m i j + latency m j i + 2 = m + if i = j then m else 0 := by
    unfold latency
    by_cases hij : i = j
    · subst hij; simp; omega
    · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [hij, ite_false]
      split_ifs <;> omega
  have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
  push_cast at hq
  by_cases hij : i = j
  · simp only [hij, ite_true] at hq ⊢; linarith
  · simp only [hij, ite_false] at hq ⊢; linarith

-- For `m ≥ 2`, twice the cost is `(m - 2) (∑ P)² + m ∑ P²`.
private theorem two_mul_cost {m : ℕ} (hm : 2 ≤ m) (P : Fin m → ℚ) :
    2 * ∑ i, ∑ j, P i * P j * (latency m i j : ℚ) =
      ((m : ℚ) - 2) * (∑ i, P i) ^ 2 + m * ∑ i, P i ^ 2 := by
  have hswap : ∑ i, ∑ j, P i * P j * (latency m i j : ℚ) =
      ∑ i, ∑ j, P i * P j * (latency m j i : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc 2 * ∑ i, ∑ j, P i * P j * (latency m i j : ℚ)
      = ∑ i, ∑ j, P i * P j * ((latency m i j : ℚ) + latency m j i) := by
        rw [two_mul]
        nth_rewrite 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, (((m : ℚ) - 2) * (P i * P j) + if i = j then (m : ℚ) * P i ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [latency_add_latency hm]
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; ring
        · simp only [hij, ite_false]; ring
    _ = ((m : ℚ) - 2) * (∑ i, P i) ^ 2 + m * ∑ i, P i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ← Finset.mul_sum, sq, Finset.sum_mul_sum]

-- For `m ≥ 2`, when the sector probabilities sum to `1`, the cost is at most `(m - 1) / 2` exactly
-- when every sector probability is `1 / m`.
private theorem cost_le_iff {m : ℕ} (hm : 2 ≤ m) (P : Fin m → ℚ) (hP : ∑ i, P i = 1) :
    ∑ i, ∑ j, P i * P j * (latency m i j : ℚ) ≤ ((m : ℚ) - 1) / 2 ↔ ∀ i, P i = 1 / m := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 := two_mul_cost hm P
  rw [hP] at h2
  have hsq : ∑ i, (P i - 1 / m) ^ 2 = ∑ i, P i ^ 2 - 1 / m := by
    have : ∀ i, (P i - 1 / m) ^ 2 = P i ^ 2 - (2 / m) * P i + 1 / (m : ℚ) ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hcost : ∑ i, ∑ j, P i * P j * (latency m i j : ℚ) =
      ((m : ℚ) - 1) / 2 + (m / 2) * ∑ i, (P i - 1 / m) ^ 2 := by
    rw [hsq]
    field_simp
    linarith
  have hnn : 0 ≤ ∑ i, (P i - 1 / m) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hcost]
  constructor
  · intro h i
    have hz : ∑ i, (P i - 1 / m) ^ 2 = 0 := by
      have : (m / 2 : ℚ) * ∑ i, (P i - 1 / m) ^ 2 ≤ 0 := by linarith
      have hpos : (0 : ℚ) < m / 2 := by positivity
      nlinarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (P i - 1 / m)).mp hz i
      (Finset.mem_univ i)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    simp [h]

/-! ### The map on decoded lists -/

-- The added records and the bound.
private def extras (m : ℕ) : List (ℕ × ℕ) := List.replicate (m - 2) (1, m)

private def bound (m : ℕ) : ℕ × ℕ := (m - 1, 2)

-- The output for a list with sum `0`.
private def yesInst (m : ℕ) : ExpectedRetrievalCostFixedSectorsInstance :=
  (List.replicate m (1, m), bound m)

-- The output for a list with nonzero sum.
private def scaled (m : ℕ) (as : List ℕ) : ExpectedRetrievalCostFixedSectorsInstance :=
  (as.map (fun a => (2 * a, m * as.sum)) ++ extras m, bound m)

-- The map: `yesInst m` if the sum is `0`, else `scaled m as`.
private def toERC (m : ℕ) (as : List ℕ) : ExpectedRetrievalCostFixedSectorsInstance :=
  if decide (as.sum = 0) then yesInst m else scaled m as

-- The image of a bit string that does not decode.
private def rejected : ExpectedRetrievalCostFixedSectorsInstance := ([], (0, 0))

private theorem polyToERC (m : ℕ) : PolyRaw (toERC m) := by
  have hrec : PolyRaw (fun p : List ℕ × ℕ => (2 * p.2, m * p.1.sum)) :=
    PolyRaw.pair (BinaryNatGcd.mul2 (PolyRaw.const 2) PolyRaw.snd)
      (BinaryNatGcd.mul2 (PolyRaw.const m) (PolyRaw.comp PolyRaw.fst PolyRaw.sum))
  have hlist : PolyRaw (fun as : List ℕ => as.map (fun a => (2 * a, m * as.sum))) :=
    PolyRaw.listMap (h := fun as => as) (f := fun as a => (2 * a, m * as.sum)) PolyRaw.id hrec
  have hscaled : PolyRaw (scaled m) :=
    PolyRaw.pair (PolyRaw.append hlist (PolyRaw.const (extras m))) (PolyRaw.const (bound m))
  exact PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.sum (PolyRaw.const 0)) PolyRaw.natEq)
    (PolyRaw.const (yesInst m)) hscaled

/-! ### Correctness -/

-- The total probability of the sectors is the total probability of the records.
private theorem sum_sectorProb (L : List (ℕ × ℕ)) {m : ℕ} (f : Fin L.length → Fin m) :
    ∑ k, sectorProb (L, m, 0) f k = (L.map toRat).sum := by
  unfold sectorProb
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fin.sum_univ_fun_getElem L toRat

private theorem bound_toRat {m : ℕ} (hm : 2 ≤ m) : toRat (bound m) = ((m : ℚ) - 1) / 2 := by
  simp [toRat, bound, Nat.cast_sub (by omega : 1 ≤ m)]

-- For `m ≥ 2`, an instance with the bound `(m - 1, 2)` whose records have total probability `1` is
-- feasible exactly when some allocation with every sector nonempty gives every sector
-- probability `1 / m`.
private theorem feasible_iff {m : ℕ} (hm : 2 ≤ m) (L : List (ℕ × ℕ))
    (hL : (L.map toRat).sum = 1) :
    ExpectedRetrievalCostFixedSectorsFeasible m (L, bound m) ↔
      ∃ f : Fin L.length → Fin m, Function.Surjective f ∧
        ∀ k, sectorProb (L, m, 0) f k = 1 / m := by
  unfold ExpectedRetrievalCostFixedSectorsFeasible
  refine exists_congr fun f => and_congr_right fun _ => ?_
  rw [bound_toRat hm]
  exact cost_le_iff hm _ (by rw [sum_sectorProb, hL])

private theorem yesInst_wellFormed {m : ℕ} (hm : 2 ≤ m) : WellFormed (yesInst m) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨fun q hq => ?_, ?_, by simp [yesInst, bound], by simp [yesInst, bound]; omega⟩
  · simp only [yesInst, List.mem_replicate] at hq
    rw [hq.2]
    exact ⟨by omega, by omega⟩
  · simp only [yesInst, List.map_replicate, List.sum_replicate, toRat, nsmul_eq_mul]
    push_cast
    field_simp

private theorem yesInst_feasible {m : ℕ} (hm : 2 ≤ m) :
    ExpectedRetrievalCostFixedSectorsFeasible m (yesInst m) := by
  have hlen : (yesInst m).1.length = m := by simp [yesInst]
  refine (feasible_iff hm _ (yesInst_wellFormed hm).2.1).mpr ⟨Fin.cast hlen, ?_, fun k => ?_⟩
  · exact fun k => ⟨Fin.cast hlen.symm k, by simp⟩
  · unfold sectorProb
    have hk : ∀ r : Fin (yesInst m).1.length,
        (if Fin.cast hlen r = k then toRat (yesInst m).1[r] else 0) =
          if r = Fin.cast hlen.symm k then 1 / (m : ℚ) else 0 := fun r => by
      by_cases h : r = Fin.cast hlen.symm k
      · subst h
        simp only [show Fin.cast hlen (Fin.cast hlen.symm k) = k from Fin.ext rfl, ite_true]
        simp [yesInst, toRat]
      · have h' : Fin.cast hlen r ≠ k := fun h' => h (by rw [← h']; simp)
        simp only [h, h', ite_false]
    rw [Finset.sum_congr rfl fun r _ => hk r]
    simp

-- For `m ≥ 2` and a list with nonzero sum, the scaled instance is well formed.
private theorem scaled_wellFormed {m : ℕ} (hm : 2 ≤ m) {as : List ℕ} (hS : as.sum ≠ 0) :
    WellFormed (scaled m as) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hS0 : (as.sum : ℚ) ≠ 0 := by exact_mod_cast hS
  refine ⟨fun q hq => ?_, ?_, by simp [scaled, bound], by simp [scaled, bound]; omega⟩
  · simp only [scaled, extras, List.mem_append, List.mem_map, List.mem_replicate] at hq
    rcases hq with ⟨a, ha, rfl⟩ | ⟨-, rfl⟩
    · have hle : a ≤ as.sum := List.le_sum_of_mem ha
      refine ⟨Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hS), ?_⟩
      have : 2 * as.sum ≤ m * as.sum := Nat.mul_le_mul_right _ hm
      dsimp only
      omega
    · exact ⟨by omega, by omega⟩
  · have hfun : (toRat ∘ fun a : ℕ => (2 * a, m * as.sum)) =
        fun a : ℕ => (a : ℚ) * (2 / ((m : ℚ) * as.sum)) := funext fun a => by
      simp only [Function.comp, toRat]
      push_cast
      ring
    have h1 : ((as.map fun a => (2 * a, m * as.sum)).map toRat).sum = 2 / (m : ℚ) := by
      rw [List.map_map, hfun, List.sum_map_mul_right, ← Nat.cast_list_sum]
      field_simp
    have h2 : ((extras m).map toRat).sum = ((m : ℚ) - 2) / m := by
      simp only [extras, List.map_replicate, List.sum_replicate, nsmul_eq_mul, toRat]
      rw [Nat.cast_sub (by omega : 2 ≤ m)]
      push_cast
      ring
    simp only [scaled]
    rw [List.map_append, List.sum_append, h1, h2]
    field_simp
    ring

-- The scaled instance has `n + (m - 2)` records: first those of the `aᵢ`, then the added ones.
private theorem scaled_length (m : ℕ) (as : List ℕ) :
    (scaled m as).1.length = as.length + (m - 2) := by
  simp [scaled, extras]

-- The position of the record of `aᵣ`.
private def lft (m : ℕ) (as : List ℕ) (r : Fin as.length) : Fin (scaled m as).1.length :=
  Fin.cast (scaled_length m as).symm (Fin.castAdd (m - 2) r)

-- The position of the added record `j`.
private def rgt (m : ℕ) (as : List ℕ) (j : Fin (m - 2)) : Fin (scaled m as).1.length :=
  Fin.cast (scaled_length m as).symm (Fin.natAdd as.length j)

private theorem toRat_lft (m : ℕ) (as : List ℕ) (r : Fin as.length) :
    toRat (scaled m as).1[lft m as r] = (as[r] : ℚ) * 2 / ((m : ℚ) * as.sum) := by
  have hr : ((lft m as r : Fin (scaled m as).1.length) : ℕ) = r := by simp [lft]
  have hlt : ((lft m as r : Fin (scaled m as).1.length) : ℕ) <
      (as.map fun a => (2 * a, m * as.sum)).length := by
    rw [hr]; simp
  have he : (scaled m as).1[lft m as r] = (2 * as[r], m * as.sum) := by
    rw [Fin.getElem_fin]
    refine (List.getElem_append_left (bs := extras m) hlt).trans ?_
    simp [hr]
  rw [he]
  simp only [toRat]
  push_cast
  ring

private theorem toRat_rgt (m : ℕ) (as : List ℕ) (j : Fin (m - 2)) :
    toRat (scaled m as).1[rgt m as j] = 1 / (m : ℚ) := by
  have hj : ((rgt m as j : Fin (scaled m as).1.length) : ℕ) = as.length + j := by simp [rgt]
  have hle : (as.map fun a => (2 * a, m * as.sum)).length ≤
      ((rgt m as j : Fin (scaled m as).1.length) : ℕ) := by
    rw [hj]; simp
  have he : (scaled m as).1[rgt m as j] = (1, m) := by
    rw [Fin.getElem_fin]
    refine (List.getElem_append_right (as := as.map fun a => (2 * a, m * as.sum))
      (bs := extras m) hle).trans ?_
    simp [extras]
  rw [he]
  simp [toRat]

private theorem sectorProb_scaled {m : ℕ} (as : List ℕ)
    (f : Fin (scaled m as).1.length → Fin m) (k : Fin m) :
    sectorProb ((scaled m as).1, m, 0) f k =
      (∑ r : Fin as.length, if f (lft m as r) = k
          then (as[r] : ℚ) * 2 / ((m : ℚ) * as.sum) else 0) +
        ∑ j : Fin (m - 2), if f (rgt m as j) = k then 1 / (m : ℚ) else 0 := by
  unfold sectorProb
  rw [← Fin.sum_congr' _ (scaled_length m as).symm, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← toRat_lft]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← toRat_rgt m as j]
    rfl

-- A list is a yes-instance of PARTITION exactly when the entries at some set of positions have
-- sum `s` with `2 * s = S`.
private theorem partitionFeasible_iff_finset (as : List ℕ) :
    Partition.PartitionFeasible as ↔
      ∃ I : Finset (Fin as.length), (∑ i ∈ I, as[i]) * 2 = as.sum := by
  have hmap : (List.finRange as.length).map (fun i => as[i]) = as := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  constructor
  · rintro ⟨s, hs, hsum⟩
    rw [← hmap] at hs
    obtain ⟨I, _, hI⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
      (List.nodup_finRange _) (fun i => as[i]) s.sum).mp ⟨s, hs, rfl⟩
    exact ⟨I, by rw [hI, hsum]⟩
  · rintro ⟨I, hI⟩
    obtain ⟨s, hs, hsum⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
      (List.nodup_finRange _) (fun i => as[i]) (∑ i ∈ I, as[i])).mpr
      ⟨I, fun j _ => List.mem_finRange j, rfl⟩
    exact ⟨s, hmap ▸ hs, by rw [hsum, hI]⟩

private theorem scaled_feasible_iff {m : ℕ} (hm : 2 ≤ m) {as : List ℕ} (hS : as.sum ≠ 0) :
    ExpectedRetrievalCostFixedSectorsFeasible m (scaled m as) ↔
      Partition.PartitionFeasible as := by
  classical
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hS0 : (as.sum : ℚ) ≠ 0 := by exact_mod_cast hS
  rw [show scaled m as = ((scaled m as).1, bound m) from rfl,
    feasible_iff hm _ (scaled_wellFormed hm hS).2.1, partitionFeasible_iff_finset]
  constructor
  · rintro ⟨f, -, hf⟩
    -- some sector holds none of the added records
    obtain ⟨k, hk⟩ : ∃ k : Fin m, ∀ j : Fin (m - 2), f (rgt m as j) ≠ k := by
      by_contra hcon
      simp only [not_exists, not_forall, not_not] at hcon
      have hsurj : Function.Surjective fun j : Fin (m - 2) => f (rgt m as j) := hcon
      have := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at this
      omega
    refine ⟨Finset.univ.filter fun r => f (lft m as r) = k, ?_⟩
    have h := hf k
    rw [sectorProb_scaled] at h
    simp only [hk, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_mul] at h
    have h' : ((∑ r ∈ Finset.univ.filter fun r => f (lft m as r) = k,
        as[r] : ℕ) : ℚ) * 2 = as.sum := by
      rw [Nat.cast_sum]
      field_simp at h
      linarith
    exact_mod_cast h'
  · rintro ⟨I, hI⟩
    have hsplit := Finset.sum_add_sum_compl I (fun i : Fin as.length => as[i])
    have htot : ∑ i : Fin as.length, as[i] = as.sum := Fin.sum_univ_getElem as
    rw [htot] at hsplit
    obtain ⟨r₀, hr₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ I, as[i] ≠ 0)
    obtain ⟨r₁, hr₁, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ Iᶜ, as[i] ≠ 0)
    let k₀ : Fin m := ⟨0, by omega⟩
    let k₁ : Fin m := ⟨1, by omega⟩
    let g : Fin (as.length + (m - 2)) → Fin m :=
      Fin.addCases (fun r => if r ∈ I then k₀ else k₁) (fun j => ⟨j + 2, by omega⟩)
    let f : Fin (scaled m as).1.length → Fin m := fun r => g (Fin.cast (scaled_length m as) r)
    have hfl : ∀ r, f (lft m as r) = if r ∈ I then k₀ else k₁ := fun r => by
      simp [f, g, lft]
    have hfr : ∀ j : Fin (m - 2), f (rgt m as j) = ⟨j + 2, by omega⟩ :=
      fun j => by simp [f, g, rgt]
    refine ⟨f, fun k => ?_, fun k => ?_⟩
    · by_cases hk0 : (k : ℕ) = 0
      · refine ⟨lft m as r₀, ?_⟩
        rw [hfl]
        simp only [hr₀, ite_true]
        exact Fin.ext hk0.symm
      by_cases hk1 : (k : ℕ) = 1
      · refine ⟨lft m as r₁, ?_⟩
        rw [hfl]
        simp only [Finset.mem_compl.mp hr₁, ite_false]
        exact Fin.ext hk1.symm
      · refine ⟨rgt m as ⟨k - 2, by omega⟩, ?_⟩
        rw [hfr]
        ext
        simp only
        omega
    · have hkm : (k : ℕ) < m := k.isLt
      rw [sectorProb_scaled]
      simp only [hfl, hfr]
      by_cases hk0 : (k : ℕ) = 0
      · have hr : ∀ j : Fin (m - 2), ((⟨j + 2, by omega⟩ : Fin m) = k) ↔ False := fun j => by
          simp only [Fin.ext_iff, iff_false]; omega
        have hl : ∀ r, ((if r ∈ I then k₀ else k₁) = k) ↔ r ∈ I := fun r => by
          by_cases hr : r ∈ I
          · simp [hr, k₀, Fin.ext_iff, hk0]
          · simp [hr, k₁, Fin.ext_iff, hk0]
        simp only [hr, ite_false, Finset.sum_const_zero, add_zero, hl]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
          ← Finset.sum_mul]
        have hq : ((∑ i ∈ I, as[i] : ℕ) : ℚ) * 2 = as.sum := by exact_mod_cast hI
        rw [Nat.cast_sum] at hq
        rw [hq]
        field_simp
      by_cases hk1 : (k : ℕ) = 1
      · have hr : ∀ j : Fin (m - 2), ((⟨j + 2, by omega⟩ : Fin m) = k) ↔ False := fun j => by
          simp only [Fin.ext_iff, iff_false]; omega
        have hl : ∀ r, ((if r ∈ I then k₀ else k₁) = k) ↔ r ∈ Iᶜ := fun r => by
          by_cases hr : r ∈ I
          · simp [hr, k₀, Fin.ext_iff, hk1]
          · simp [hr, k₁, Fin.ext_iff, hk1]
        simp only [hr, ite_false, Finset.sum_const_zero, add_zero, hl]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
          ← Finset.sum_mul]
        have hq : ((∑ i ∈ Iᶜ, as[i] : ℕ) : ℚ) * 2 = as.sum := by
          exact_mod_cast (by omega : (∑ i ∈ Iᶜ, as[i]) * 2 = as.sum)
        rw [Nat.cast_sum] at hq
        rw [hq]
        field_simp
      · have hl : ∀ r, ((if r ∈ I then k₀ else k₁) = k) ↔ False := fun r => by
          by_cases hr : r ∈ I
          · simp only [hr, k₀, ite_true, Fin.ext_iff, iff_false]; omega
          · simp only [hr, k₁, ite_false, Fin.ext_iff, iff_false]; omega
        have hr : ∀ j : Fin (m - 2), ((⟨j + 2, by omega⟩ : Fin m) = k) ↔
            j = ⟨k - 2, by omega⟩ := fun j => by
          simp only [Fin.ext_iff]; omega
        simp only [hl, ite_false, Finset.sum_const_zero, zero_add, hr, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]

-- For `m ≥ 2`, the map preserves the answer on decoded lists.
private theorem toERC_correct {m : ℕ} (hm : 2 ≤ m) (as : List ℕ) :
    (WellFormed (toERC m as) ∧ ExpectedRetrievalCostFixedSectorsFeasible m (toERC m as)) ↔
      Partition.PartitionFeasible as := by
  by_cases hS : as.sum = 0
  · simp only [toERC, hS, decide_true, ite_true]
    refine ⟨fun _ => ⟨[], List.nil_sublist _, by simp [hS]⟩,
      fun _ => ⟨yesInst_wellFormed hm, yesInst_feasible hm⟩⟩
  · simp only [toERC, hS, decide_false, Bool.false_eq_true, ite_false]
    rw [and_iff_right (scaled_wellFormed hm hS), scaled_feasible_iff hm hS]

private theorem partitionReduction (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed Partition.partitionDec
      (expectedRetrievalCostFixedSectorsDec m) := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have h := PolyRaw.decodeElim hc hd (polyToERC m) rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hr : ¬ WellFormed rejected := by simp [WellFormed, rejected]
  have erc_iff (j : ExpectedRetrievalCostFixedSectorsInstance) :
      expectedRetrievalCostFixedSectorsDec m (bitEncode j) = true ↔
        WellFormed j ∧ ExpectedRetrievalCostFixedSectorsFeasible m j := by
    simp [expectedRetrievalCostFixedSectorsDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, erc_iff]
  unfold Partition.partitionDec
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [hr]
  | some as =>
    simp only [Option.elim_some, decide_eq_true_eq]
    exact (toERC_correct hm as).symm

private theorem satDec_polyManyOneRed_partition :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec Partition.partitionDec :=
  (((Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
    Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec).trans
    Cslib.Complexity.Karp.vertexCoverDec_polyManyOneRed_subsetSumDec).trans
    Partition.subsetSum_polyManyOneRed_partition

/-- **SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR4], comment; Cody and Coffman
(1976); for the rational bound, Garey and Johnson (1979), [SP19], comment, through the identity in
the module docstring. -/
public theorem satDec_polyManyOneRed_expectedRetrievalCostFixedSectors (m : ℕ)
    (_hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (expectedRetrievalCostFixedSectorsDec m) :=
  satDec_polyManyOneRed_partition.trans (partitionReduction m _hm)

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
