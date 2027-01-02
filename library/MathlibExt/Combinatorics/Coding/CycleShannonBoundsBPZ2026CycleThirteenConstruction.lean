/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.CycleProfileAmplification
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# An independent code for the thirteen-cycle in length 432

A six-coordinate certificate with profile $(62530,1014,62530,60502)$ realizes the prescribed
seventy-two-block code size under BPZ profile products.

## References

* [P. Buys, S. Polak and J. Zuiddam, *Lean-verified lower bounds for the Shannon capacity of
  odd cycles* (§2, Theorem 1; §3, the thirteen-cycle)][buys2026oddcycles].
* [N. Itty, C. D. Rosin, C. Carstensen and D. Reichman, *Improved lower bounds for the Shannon
  capacity of odd cycles* (§3.3 and Appendix C.1, Table 3)][itty2026oddcycles].
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **One-block BPZ profile of the thirteen-cycle.** The one-block BPZ profile of the
thirteen-cycle is the BPZ profile with code coordinate $62530$, pairs coordinate $1014$,
auxiliary coordinate $62530$ and neutral coordinate $60502$.

BPZ describe it as their one-block six-dimensional thirteen-cycle profile.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi1 : BPZProfile := ⟨62530, 1014, 62530, 60502⟩
/-- **Two-block BPZ profile of the thirteen-cycle.** The two-block BPZ profile of the
thirteen-cycle is $\pi_1 \star \pi_1$, where $\pi_1$ is the one-block BPZ profile of the
thirteen-cycle and $\star$ is the BPZ profile product.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi2 : BPZProfile := bpzC13Pi1.star bpzC13Pi1
/-- **Three-block BPZ profile of the thirteen-cycle.** The three-block BPZ profile of the
thirteen-cycle is $\pi_1 \star \pi_2$, where $\pi_1$ and $\pi_2$ are the one-block and two-block
BPZ profiles of the thirteen-cycle and $\star$ is the BPZ profile product.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi3 : BPZProfile := bpzC13Pi1.star bpzC13Pi2
/-- **Four-block BPZ profile of the thirteen-cycle.** The four-block BPZ profile of the
thirteen-cycle is $\pi_2 \star \pi_2$, where $\pi_2$ is the two-block BPZ profile of the
thirteen-cycle and $\star$ is the BPZ profile product.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi4 : BPZProfile := bpzC13Pi2.star bpzC13Pi2
/-- **Five-block BPZ profile of the thirteen-cycle.** The five-block BPZ profile of the
thirteen-cycle is $\pi_2 \star \pi_3$, where $\pi_2$ and $\pi_3$ are the two-block and three-block
BPZ profiles of the thirteen-cycle and $\star$ is the BPZ profile product.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi5 : BPZProfile := bpzC13Pi2.star bpzC13Pi3
/-- **Nine-block BPZ profile of the thirteen-cycle.** The nine-block BPZ profile of the
thirteen-cycle is $\pi_4 \star \pi_5$, where $\pi_4$ and $\pi_5$ are the four-block and five-block
BPZ profiles of the thirteen-cycle and $\star$ is the BPZ profile product.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi9 : BPZProfile := bpzC13Pi4.star bpzC13Pi5
/-- **Seventy-two-block BPZ profile of the thirteen-cycle.** Let $\pi_9$ be the nine-block BPZ
profile of the thirteen-cycle, and let $\star$ be the BPZ profile product. Set
$\sigma_0 = \pi_9$ and $\sigma_{k+1} = \sigma_k \star \sigma_k$. The seventy-two-block BPZ profile
of the thirteen-cycle is $\sigma_3$, the result of squaring $\pi_9$ three times.

This is the final profile of BPZ's thirteen-cycle construction.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction. -/
def bpzC13Pi72 : BPZProfile := bpzProfileSquareIter 3 bpzC13Pi9

namespace Thirteen

private abbrev Z := ZMod 13
private abbrev Row := Z × Z × Z × Z
private abbrev Fiber := Z × Z
private abbrev Word := Fin 6 → Z

-- Each quotient row lifts to one word for every choice of its two free coordinates.
private def lift (s : Row) (u : Fiber) : Word :=
  ![s.1 + u.1, s.2.1 + 2 * u.1, s.2.2.1 - 7 * u.2, u.2, s.2.2.2, u.1]

private abbrev Near (t : Z) := t ∈ ({-1, 0, 1} : Finset Z)

-- On the thirteen-cycle the near residues are 12, 0 and 1.
private def small (v : Z) : Bool := v.val ≤ 1 || v.val == 12

private def horizontal (a b : Z) : Bool :=
  (small a && small b) || (small (a + 1) && small (b + 2)) || (small (a - 1) && small (b - 2))

-- The third difference is a near residue plus seven times another near residue.
private def vertical (c : Z) : Bool := small c || (5 ≤ c.val && c.val ≤ 8)

private def meets (s t : Row) : Bool :=
  small (s.2.2.2 - t.2.2.2) && vertical (s.2.2.1 - t.2.2.1) &&
    horizontal (s.1 - t.1) (s.2.1 - t.2.1)

private theorem horizontal_of_near : ∀ a b v : Z, Near v → Near (a + v) →
    Near (b + 2 * v) → horizontal a b := by decide +kernel

private theorem vertical_of_near : ∀ c w : Z, Near w → Near (c - 7 * w) → vertical c := by
  decide +kernel

private theorem meets_of_close {s t : Row} {u v : Fiber}
    (h : CycleWordsClose (lift s u) (lift t v)) : meets s t := by
  have h₀ : Near (s.1 - t.1 + (u.1 - v.1)) := by
    convert h 0 using 1
    change _ = (s.1 + u.1) - (t.1 + v.1)
    ring
  have h₁ : Near (s.2.1 - t.2.1 + 2 * (u.1 - v.1)) := by
    convert h 1 using 1
    change _ = (s.2.1 + 2 * u.1) - (t.2.1 + 2 * v.1)
    ring
  have h₂ : Near (s.2.2.1 - t.2.2.1 - 7 * (u.2 - v.2)) := by
    convert h 2 using 1
    change _ = (s.2.2.1 - 7 * u.2) - (t.2.2.1 - 7 * v.2)
    ring
  have hd := (by decide +kernel : ∀ t : Z, Near t → small t) _ (h 4)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, vertical_of_near _ _ (h 3) h₂⟩,
    horizontal_of_near _ _ _ (h 5) h₀ h₁⟩

private theorem fiber_eq {s : Row} {u v : Fiber} (h : CycleWordsClose (lift s u) (lift s v)) :
    u = v := by
  apply Prod.ext
  · have h₁ : Near (2 * (u.1 - v.1)) := by
      convert h 1 using 1
      change _ = (s.2.1 + 2 * u.1) - (s.2.1 + 2 * v.1)
      ring
    exact sub_eq_zero.mp ((by decide +kernel : ∀ t : Z, Near t → Near (2 * t) → t = 0) _ (h 5) h₁)
  · have h₂ : Near (-(7 * (u.2 - v.2))) := by
      convert h 2 using 1
      change _ = (s.2.2.1 - 7 * u.2) - (s.2.2.1 - 7 * v.2)
      ring
    exact sub_eq_zero.mp ((by decide +kernel : ∀ t : Z, Near t → Near (-(7 * t)) → t = 0) _
      (h 3) h₂)

-- Base-13 encodings of the quotient points, after the coordinate change
-- (a,b,c,d) ↦ (a+2d,b+4d,c-d,d) in the quotient of Itty et al., §3.3.
-- The search started from their Table 3 (CC BY 4.0) and replaced rows while preserving separation.
-- The first 358 rows are neutral in the translated auxiliary code; the final six are parents.
private def rows : Array ℕ := #[
  46, 151, 153, 208, 210, 383, 440, 603, 778, 940, 988, 1161, 1163, 1231, 1233, 1338, 1395, 1568,
  1570, 1788, 1790, 1950, 1952, 2011, 2013, 2173, 2300, 2462, 2510, 2683, 2685, 2742, 2847, 2904,
  3020, 3022, 3077, 3079, 3241, 3310, 3312, 3472, 3474, 3647, 3649, 3695, 3870, 3872, 3914, 3916,
  4032, 4089, 4251, 4253, 4322, 4426, 4542, 4544, 4764, 4821, 4937, 4983, 5156, 5158, 5334, 5392,
  5394, 5554, 5611, 5729, 5731, 5774, 5776, 5949, 5993, 5995, 6168, 6343, 6346, 6404, 6566, 6679,
  6681, 6843, 6890, 7016, 7063, 7065, 7238, 7240, 7296, 7298, 7414, 7471, 7633, 7635, 7691, 7853,
  7855, 8028, 8075, 8250, 8308, 8319, 8412, 8483, 8599, 8645, 8656, 8703, 8807, 8923, 8925, 8980,
  9098, 9142, 9144, 9317, 9376, 9378, 9551, 9713, 9715, 9773, 9935, 9992, 10110, 10154, 10165,
  10329, 10388, 10399, 10563, 10725, 10736, 10785, 10947, 10958, 11001, 11060, 11222, 11224,
  11397, 11458, 11633, 11674, 11676, 11795, 11851, 12013, 12024, 12072, 12234, 12245, 12409,
  12468, 12470, 12643, 12645, 12699, 12805, 12807, 12861, 12863, 12980, 13036, 13084, 13304,
  13373, 13479, 13711, 13755, 13757, 13932, 14092, 14094, 14152, 14154, 14314, 14316, 14383,
  14385, 14489, 14491, 14558, 14721, 14723, 14780, 14942, 14944, 15117, 15279, 15339, 15379,
  15381, 15455, 15615, 15617, 15792, 15836, 15838, 16011, 16013, 16066, 16173, 16175, 16404,
  16465, 16467, 16627, 16802, 16804, 16848, 17023, 17198, 17238, 17240, 17360, 17416, 17695,
  17697, 17751, 17753, 17870, 17872, 17926, 18088, 18090, 18136, 18311, 18313, 18473, 18545,
  18707, 18763, 18882, 18938, 19098, 19100, 19161, 19275, 19321, 19323, 19498, 19658, 19660,
  19730, 19732, 19785, 19996, 20171, 20173, 20216, 20391, 20460, 20553, 20620, 20622, 20797,
  20845, 20957, 21008, 21181, 21183, 21241, 21401, 21403, 21576, 21578, 21632, 21738, 21740,
  21807, 21809, 22075, 22251, 22298, 22300, 22475, 22530, 22635, 22637, 22703, 22705, 22867,
  22925, 23040, 23098, 23100, 23436, 23485, 23487, 23555, 23647, 23715, 23822, 23824, 23890,
  23892, 24052, 24110, 24212, 24214, 24334, 24376, 24549, 24551, 24610, 24621, 24783, 24785,
  24947, 24958, 25009, 25120, 25169, 25344, 25346, 25399, 25401, 25506, 25561, 25750, 25795,
  25970, 26132, 26194, 26354, 26356, 26456, 26467, 26629, 26631, 26691, 26866, 26868, 26911,
  26922, 27028, 27084, 27203, 27248, 27259, 27421, 27479, 27641, 27816, 27876, 27878, 28053,
  28096, 28213, 28215, 28269, 28271, 28433, 28489, 28491, 1615, 4589, 13536, 16231, 19836, 23263,
  1612, 4599, 13533, 16228, 19833, 23260]

private def row (i : Fin 370) : Row :=
  let r := rows[i.val]!
  ((r : ℕ), (r / 13 : ℕ), (r / 169 : ℕ), (r / 2197 : ℕ))

private def shift (d : Z) (s : Row) : Row := (s.1 + d, s.2)

private def parent (j : Fin 6) : Row := row (Fin.natAdd 364 j)

-- Only equal or consecutive last coordinates can contain confusable rows.
private def slice (d : Z) : List (Fin 370) :=
  (List.finRange 370).filter fun i => (row i).2.2.2 == d

private theorem mem_slice (i : Fin 370) : i ∈ slice (row i).2.2.2 := by simp [slice]

private theorem rows_sep (i j : Fin 370) (h : meets (row i) (row j)) : i = j := by
  have check : ∀ a b : Z, small (a - b) →
      (slice a).all (fun u => (slice b).all fun v => !meets (row u) (row v) || u == v) := by
    decide +kernel
  have hd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hi := List.all_eq_true.mp (check _ _ hd) i (mem_slice i)
  simpa [h] using List.all_eq_true.mp hi j (mem_slice j)

private theorem one_step : ∀ (i : Fin 370) (j : Fin 6),
    meets (row i) (shift 1 (parent j)) → 364 ≤ i.val := by decide +kernel

private theorem two_steps : ∀ (i : Fin 370) (j : Fin 6),
    meets (row i) (shift 2 (parent j)) → 358 ≤ i.val ∧ i.val < 364 := by decide +kernel

private def family (d : Z) (x : Fin 370 × Fiber) : Word := lift (shift d (row x.1)) x.2

private theorem family_sep {d : Z} {x y : Fin 370 × Fiber}
    (h : CycleWordsClose (family d x) (family d y)) : x = y := by
  obtain ⟨i, u⟩ := x
  obtain ⟨j, v⟩ := y
  have hr : i = j := rows_sep i j (by simpa [meets, shift] using meets_of_close h)
  subst j
  exact Prod.ext rfl (fiber_eq h)

private def core (x : Fin 364 × Fiber) : Word := family 0 (Fin.castAdd 6 x.1, x.2)

private def endpoint (c : Bool) (x : Fin 6 × Fiber) : Word :=
  family (if c then 1 else 0) (Fin.natAdd 364 x.1, x.2)

private def auxIndex : (Fin 358 × Fiber) ⊕ (Fin 12 × Fiber) ≃ Fin 370 × Fiber :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

private def aux (x : (Fin 358 × Fiber) ⊕ (Fin 12 × Fiber)) : Word := family (-1) (auxIndex x)

private theorem endpoint_sep {c : Bool} {x y : Fin 6 × Fiber}
    (h : CycleWordsClose (endpoint c x) (endpoint c y)) : x = y := by
  have e := family_sep h
  exact Prod.ext (Fin.natAdd_injective _ _ (congrArg Prod.fst e))
    (congrArg (fun p : Fin 370 × Fiber => p.2) e)

private theorem core_far (x : Fin 364 × Fiber) (c : Bool) (y : Fin 6 × Fiber)
    (h : CycleWordsClose (core x) (endpoint c y)) : False := by
  cases c
  · have e := congrArg (fun p : Fin 370 × Fiber => p.1.val) (family_sep h)
    change x.1.val = 364 + y.1.val at e
    omega
  · have e := meets_of_close h
    have hle := one_step (Fin.castAdd 6 x.1) y.1 (by simpa [meets, shift, parent] using e)
    exact x.1.isLt.not_ge hle

-- Relative to the auxiliary copy, the two port endpoints are one and two steps to the right.
private theorem aux_incidence (i : Fin 370) (u : Fiber) (c : Bool) (p : Fin 6 × Fiber)
    (h : CycleWordsClose (family (-1) (i, u)) (endpoint c p)) :
    if c then 358 ≤ i.val ∧ i.val < 364 else 364 ≤ i.val := by
  have e := meets_of_close h
  cases c
  · apply one_step i p.1
    simpa [parent, meets, shift, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using e
  · apply two_steps i p.1
    simpa [parent, meets, shift, sub_eq_add_neg, ← add_assoc, show (2 : Z) = 1 + 1 by decide,
      add_comm, add_left_comm] using e

private def baseCertificate : CycleProfileCertificate 13 6 bpzC13Pi1 where
  B := Fin 364 × Fiber
  P := Fin 6 × Fiber
  N := Fin 358 × Fiber
  A := Fin 12 × Fiber
  core := core
  endpoint := endpoint
  side _ := false
  aux := aux
  label x := decide (x.1.val < 6)
  core_sep h := by
    have e := family_sep h
    exact Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst e))
      (congrArg (fun p : Fin 370 × Fiber => p.2) e)
  core_endpoint := core_far
  endpoint_sep := endpoint_sep
  side_sep := endpoint_sep
  aux_sep h := auxIndex.injective (family_sep h)
  neutral_far x c p h := by
    have e := aux_incidence _ _ c p h
    change (if c then 358 ≤ x.1.val ∧ x.1.val < 364 else 364 ≤ x.1.val) at e
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at e <;> omega
  label_eq := by
    intro a c p h
    have e := aux_incidence _ _ c p h
    change (if c then 358 ≤ 358 + a.1.val ∧ 358 + a.1.val < 364 else 364 ≤ 358 + a.1.val) at e
    cases c <;> simp_all <;> omega
  card_code := by decide +kernel
  card_pairs := by decide +kernel
  card_aux := by decide +kernel
  card_neutral := by decide +kernel

private theorem nine_blocks : Nonempty (CycleProfileCertificate 13 54 bpzC13Pi9) := by
  let two := baseCertificate.mul baseCertificate
  let three := baseCertificate.mul two
  exact ⟨(two.mul two).mul (two.mul three)⟩

end Thirteen

/-- **Buys–Polak–Zuiddam code for the 13-cycle in length 432.** Let $c$ be the code coordinate
of BPZ's final seventy-two-block thirteen-cycle profile, and let $M = \max(c, 0)$. There is a
finite set of words of length $432$ over $\mathbb{Z}/13\mathbb{Z}$ that is an independent code
for the $13$-cycle and has exactly $M$ elements.

Source: BPZ, arXiv:2607.29681, thirteen-cycle construction in dimension 432. -/
theorem bpz2026CycleThirteenConstruction :
  ∃ A : Finset (Fin 432 → ZMod 13), IsCycleCode 13 A ∧ A.card = bpzC13Pi72.code.toNat := by
  obtain ⟨T⟩ := CycleProfileCertificate.nonempty_squareIter Thirteen.nine_blocks 3
  exact T.exists_code

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
