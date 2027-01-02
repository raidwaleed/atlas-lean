/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent
public import Mathlib.Data.Fintype.Perm
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsCoppersmith1982Exponent
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import CSLibExt.Complexity.Algebraic.MatrixMultiplicationTensorBatches
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

/-!
# The laser method for powers of the Coppersmith–Winograd tensor

These are the steps shared by lower bounds on the dual matrix multiplication exponent that
partition a power of the Coppersmith–Winograd tensor into blocks.

* `laser_matching_bound` selects independent block triples by hashing.
* `star_bound` and `target_card` count the block triples dealt with the frequencies of a table. The
  proofs of the bounds choose the table.
* `cwPow_five` describes the support of the powers for `q = 5`, on which the blocks are wired.
* `hasRectangularCircuitExponent_of_restricts` turns the result, many independent copies of one
  rectangular matrix multiplication inside a power of the tensor, into a bound on circuits. The
  tensor has border rank at most `q + 2`; over infinite fields, interpolation gives exact
  decompositions of its powers (`cw_power_decomposition`), and the batch recursion pays for the
  copies only once.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Cslib.Complexity.Algebraic.LaserMethod

open MatrixMultiplicationExponent MatrixMultiplicationTensor DualMatrixMultiplicationBoundsWanted
open Finset Polynomial

universe u

/-! ### The Coppersmith–Winograd tensor and its powers -/

-- For `q = 5` these coefficients agree with
-- `(LaserMethod.piTensor (fun _ : Fin N => LaserMethod.cwTensor F)).t`.
/-- For a field and `q > 0`, multiply the Coppersmith–Winograd coefficients at the `N` positions. -/
def cwPow (F : Type u) [Field F] (q : ℕ) (hq : 0 < q) (N : ℕ)
    (x y z : Fin N → Fin (q + 2)) : F :=
  ∏ l, trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) (x l) (y l) (z l)

/-- **Independent copies of a matrix multiplication tensor.** For a field $F$ and natural numbers
$t, m, p, n$, these are the coefficients of $t$ independent copies of the tensor for multiplying an
$m \times p$ matrix by a $p \times n$ matrix. A coordinate is the number of a copy and a matrix
coordinate; the coefficient at $((i, a), (j, b), (k, c))$ is the coefficient of the matrix
multiplication tensor at $(a, b, c)$ if $i = j = k$, and $0$ otherwise. -/
def copies (F : Type u) [Field F] (t m p n : ℕ) (a : Fin t × (Fin m × Fin p))
    (b : Fin t × (Fin p × Fin n)) (c : Fin t × (Fin n × Fin m)) : F :=
  if a.1 = b.1 ∧ b.1 = c.1 then matrixMultiplicationTensor F m p n a.2 b.2 c.2 else 0

/-- **Restriction by a choice of coordinates.** Let $T$ and $S$ be families of coefficients with
values in $F$, indexed by $A \times B \times C$ and by $A' \times B' \times C'$. This says that
$S$ is read off from $T$ at chosen coordinates: there are maps $L : A' \to A$, $M : B' \to B$ and
$D : C' \to C$ with $S(a, b, c) = T(L(a), M(b), D(c))$ for all $a, b, c$.

For nonzero tensors `A` and `B` bundled as `LaserMethod.NonzeroTensor`, `Restricts B.t A.t` holds
exactly when there is a `LaserMethod.CoordinateMap A B`. Here the coordinate types are arbitrary,
the families may be zero and the coefficients need not lie in a field;
`AsymptoticSpectrum.IsRestriction` instead allows arbitrary linear maps. -/
def Restricts {F : Type u} {A B C A' B' C' : Type}
    (T : A → B → C → F) (S : A' → B' → C' → F) : Prop :=
  ∃ (L : A' → A) (M : B' → B) (D : C' → C), ∀ a b c, S a b c = T (L a) (M b) (D c)

/-! ### An exact decomposition of the powers -/

-- A local degeneration whose error polynomials have degree at most `e` gives, after
-- interpolation, an exact decomposition of every tensor power.
private theorem power_of_cells {F : Type u} [Field F] [Infinite F] {I A B C : Type} [Fintype I]
    (e : ℕ) (T : A → B → C → F) (L : F → I → A → F) (M : F → I → B → F) (D : F → I → C → F)
    (hcell : ∀ a b c, ∃ p : F[X], p.natDegree ≤ e ∧ p.eval 0 = T a b c ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, L t s a * M t s b * D t s c) (N : ℕ) :
    ∃ terms : Fin (e * N + 1) × (Fin N → I) → RankOneTrilinearTerm F (Fin N → A) (Fin N → B)
      (Fin N → C), ∀ x y z, ∏ l, T (x l) (y l) (z l) = ∑ r, (terms r).eval x y z := by
  classical
  obtain ⟨t, w, ht, hw⟩ := PartialProduct.interpolate (F := F) (e * N)
  refine ⟨fun r => ⟨fun x => ∏ l, L (t r.1) (r.2 l) (x l), fun y => ∏ l, M (t r.1) (r.2 l) (y l),
    fun z => (∏ l, D (t r.1) (r.2 l) (z l)) * w r.1⟩, fun x y z => ?_⟩
  choose p hp hz he using fun l => hcell (x l) (y l) (z l)
  have hd : (∏ l, p l).natDegree ≤ e * N := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    simpa [mul_comm] using sum_le_sum (s := univ) (fun l _ => hp l)
  have h0 : (∏ l, p l).eval 0 = ∏ l, T (x l) (y l) (z l) := by
    simp only [Polynomial.eval_prod, hz]
  rw [← h0, hw _ hd, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [Polynomial.eval_prod, fun l => he l _ (ht r), Fintype.prod_sum, prod_mul_distrib,
    sum_mul, RankOneTrilinearTerm.eval, mul_assoc]

section CW

variable {F : Type u} [Field F] {q : ℕ}

private def i0 (a : Fin (q + 2)) : F := if a = 0 then 1 else 0

private def im (a : Fin (q + 2)) : F := if 0 < a.val ∧ a.val ≤ q then 1 else 0

private def il (a : Fin (q + 2)) : F := if a = Fin.last (q + 1) then 1 else 0

private def ie (a b : Fin (q + 2)) : F := if a = b then 1 else 0

-- Term `inl i` is `t (x₀ + t xᵢ)(y₀ + t yᵢ)(z₀ + t zᵢ)`, term `inr false` is
-- `-(x₀ + t² ∑ xᵢ)(y₀ + t² ∑ yᵢ)(z₀ + t² ∑ zᵢ)` and term `inr true` is
-- `(1 - q t)(x₀ + t³ x_{q+1})(y₀ + t³ y_{q+1})(z₀ + t³ z_{q+1})`; the third factor carries `t⁻³`.
private def cwL (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, a => t * (i0 a + t * ie a i.castSucc.succ)
  | .inr false, a => -(i0 a + t ^ 2 * im a)
  | .inr true, a => (1 - q * t) * (i0 a + t ^ 3 * il a)

private def cwM (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, b => i0 b + t * ie b i.castSucc.succ
  | .inr false, b => i0 b + t ^ 2 * im b
  | .inr true, b => i0 b + t ^ 3 * il b

private def cwD (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, c => (i0 c + t * ie c i.castSucc.succ) / t ^ 3
  | .inr false, c => (i0 c + t ^ 2 * im c) / t ^ 3
  | .inr true, c => (i0 c + t ^ 3 * il c) / t ^ 3

private theorem sum_mid (x : Fin (q + 2)) (g : Fin (q + 2) → F) :
    ∑ i : Fin q, ie x i.castSucc.succ * g i.castSucc.succ = im x * g x := by
  classical
  by_cases hx : 0 < x.val ∧ x.val ≤ q
  · let j : Fin q := ⟨x.val - 1, by omega⟩
    have hj : j.castSucc.succ = x := Fin.ext (by simp [j]; omega)
    rw [Finset.sum_eq_single j]
    · simp [ie, im, hj, hx]
    · intro i _ hij
      have hi : x ≠ i.castSucc.succ := by
        rw [← hj]
        intro h
        exact hij (Fin.castSucc_injective _ (Fin.succ_injective _ h)).symm
      simp [ie, hi]
    · simp
  · rw [show im x = (0 : F) from ite_eq_right_iff.mpr fun h => absurd h hx, zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hi : x ≠ i.castSucc.succ := by
      intro he
      apply hx
      rw [he]
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp [ie, hi]

private theorem sum_mid1 (x : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) = im x := by
  simpa using sum_mid (F := F) x (fun _ => 1)

private theorem sum_mid2 (x y : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) * ie y i.castSucc.succ = im x * ie x y := by
  rw [sum_mid x (fun s => ie y s)]
  simp only [ie, eq_comm]

private theorem sum_mid3 (x y z : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) * (ie y i.castSucc.succ * ie z i.castSucc.succ) =
      im x * (ie x y * ie x z) := by
  rw [sum_mid x (fun s => ie y s * ie z s)]
  simp only [ie, eq_comm]

private theorem cw_coeff (hq : 0 < q) (a b c : Fin (q + 2)) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c =
      i0 a * (ie b c * im b) + i0 b * (ie a c * im a) + i0 c * (ie a b * im a) +
        i0 a * (i0 b * il c) + i0 a * (il b * i0 c) + il a * (i0 b * i0 c) := by
  rw [coppersmithWinogradTensor_coefficients]
  simp only [i0, ie, im, il, ite_zero_mul_ite_zero, mul_one]

-- The error polynomial of the degeneration at one coordinate triple.
private theorem cw_cell (hq : 0 < q) (a b c : Fin (q + 2)) :
    ∃ p : F[X], p.natDegree ≤ 7 ∧
      p.eval 0 = trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, cwL q t s a * cwM q t s b * cwD q t s c := by
  -- Coefficients of `t⁰, t¹, t³, t⁴, t⁶, t⁷` after dividing by `t³`.
  let S1 : F := i0 a * (i0 b * il c) + i0 a * (il b * i0 c) + il a * (i0 b * i0 c)
  let S2 : F := il a * il b * i0 c + il a * i0 b * il c + i0 a * il b * il c
  let S3 : F := il a * il b * il c
  let U : F := im a * im b * i0 c + im a * i0 b * im c + i0 a * im b * im c
  refine ⟨C (i0 a * (ie b c * im b) + i0 b * (ie a c * im a) + i0 c * (ie a b * im a) + S1) +
    X * C (im a * (ie a b * ie a c) - U - q * S1) + X ^ 3 * C (S2 - im a * im b * im c) +
    X ^ 4 * C (-(q * S2)) + X ^ 6 * C S3 + X ^ 7 * C (-(q * S3)), ?_, ?_, ?_⟩
  · compute_degree!
  · simp [cw_coeff, S1, add_assoc]
  · intro t ht
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have e (i : Fin q) : cwL q t (.inl i) a * cwM q t (.inl i) b * cwD q t (.inl i) c =
        i0 a * i0 b * i0 c / t ^ 2 + i0 b * i0 c / t * ie a i.castSucc.succ +
        i0 a * i0 c / t * ie b i.castSucc.succ + i0 a * i0 b / t * ie c i.castSucc.succ +
        i0 c * (ie a i.castSucc.succ * ie b i.castSucc.succ) +
        i0 b * (ie a i.castSucc.succ * ie c i.castSucc.succ) +
        i0 a * (ie b i.castSucc.succ * ie c i.castSucc.succ) +
        t * (ie a i.castSucc.succ * (ie b i.castSucc.succ * ie c i.castSucc.succ)) := by
      simp only [cwL, cwM, cwD]
      field_simp
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_mid1, sum_mid2, sum_mid3]
    simp only [cwL, cwM, cwD, eval_add, eval_mul, eval_C, eval_X, eval_pow, S1, S2, S3, U]
    field_simp
    ring

end CW

-- Border rank `q + 2` with error degree `7`: interpolation gives an exact decomposition of
-- the `N`-th power with `7 N + 1` times as many terms.
/-- Over an infinite field with `q > 0`, the `N`th tensor power has a decomposition into
`(7 * N + 1) * (q + 2)^N` rank-one terms. -/
theorem cw_power_decomposition {F : Type u} [Field F] [Infinite F] (q : ℕ) (hq : 0 < q)
    (N : ℕ) : ∃ terms : Fin ((7 * N + 1) * (q + 2) ^ N) → RankOneTrilinearTerm F
      (Fin N → Fin (q + 2)) (Fin N → Fin (q + 2)) (Fin N → Fin (q + 2)),
      ∀ x y z, cwPow F q hq N x y z = ∑ s, (terms s).eval x y z := by
  classical
  obtain ⟨terms, hterms⟩ := power_of_cells 7 _ (cwL (F := F) q) (cwM q) (cwD q)
    (cw_cell hq) N
  let g : Fin ((7 * N + 1) * (q + 2) ^ N) ≃ Fin (7 * N + 1) × (Fin N → Fin q ⊕ Bool) :=
    Fintype.equivFinOfCardEq (by simp) |>.symm
  refine ⟨fun r => terms (g r), fun x y z => ?_⟩
  rw [cwPow, hterms]
  exact (g.sum_comp (fun r => (terms r).eval x y z)).symm

/-! ### Hashing block triples

Block sequences are hashed linearly into `ZMod M`; a triple survives when its first two hashes
agree and lie in a set `B` without three-term progressions, and no other support triple through
one of its blocks has the same hashes. The survivors form an induced matching, and averaging over
the hash gives many of them. -/

/-- A triple consists of three sequences of length `N`. -/
abbrev Tri (N : ℕ) := (Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)

/-- A triple is valid for `d` when its three entries sum to `d` at each position. -/
def Valid {N : ℕ} (d : ℕ) (x : Tri N) : Prop := ∀ l, x.1 l + x.2.1 l + x.2.2 l = d

/-- **Triples with a common sequence.** This says that the two triples have the same first sequence,
the same second sequence or the same third sequence. -/
def Shares {N : ℕ} (x y : Tri N) : Prop := x.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2

section Hash

/-- A sequence assigns a natural number to each of `N` positions. -/
abbrev Seq (N : ℕ) := Fin N → ℕ

variable {N M : ℕ}

private def dot (w : Fin N → ZMod M) (I : Seq N) : ZMod M := ∑ l, w l * (I l : ZMod M)

/-- A seed consists of `N` weights and two offsets modulo `M`. -/
abbrev Seed (N M : ℕ) := (Fin N → ZMod M) × ZMod M × ZMod M

/-- Add the first offset to the dot product of the seed weights and the sequence modulo `M`. -/
@[no_expose] def hX (ω : Seed N M) (I : Seq N) : ZMod M := ω.2.1 + dot ω.1 I

/-- Add the second offset to the dot product of the seed weights and the sequence modulo `M`. -/
@[no_expose] def hY (ω : Seed N M) (J : Seq N) : ZMod M := ω.2.2 + dot ω.1 J

private def Kept (B : Finset (ZMod M)) (Φ : Finset (Tri N)) (ω : Seed N M) (x : Tri N) : Prop :=
  hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
    ∀ y ∈ Φ, y ≠ x → Shares x y → ¬(hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1)

-- For a support triple the sum of the first two hashes only depends on the third block.
/-- Two triples valid for the same `d` with identical third sequences have equal sums of the
first two hashes for any common seed. -/
theorem valid_sum {d : ℕ} (ω : Seed N M) {x y : Tri N} (hx : Valid d x)
    (hy : Valid d y) (h : x.2.2 = y.2.2) :
    hX ω x.1 + hY ω x.2.1 = hX ω y.1 + hY ω y.2.1 := by
  have key (z : Tri N) (hz : Valid d z) : hX ω z.1 + hY ω z.2.1 =
      ω.2.1 + ω.2.2 + ∑ l, ω.1 l * ((d : ZMod M) - z.2.2 l) := by
    have e (l : Fin N) : (d : ZMod M) - z.2.2 l = (z.1 l : ZMod M) + z.2.1 l := by
      have h := congrArg (Nat.cast : ℕ → ZMod M) (hz l)
      push_cast at h
      rw [sub_eq_iff_eq_add]
      exact h.symm
    simp only [hX, hY, dot, e, mul_add, Finset.sum_add_distrib]
    ring
  rw [key x hx, key y hy, h]

private theorem kept_matching {d : ℕ} (B : Finset (ZMod M))
    (hB : ThreeAPFree (B : Set (ZMod M))) (Φ : Finset (Tri N)) (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (ω : Seed N M) {x y z : Tri N} (hx : x ∈ Φ) (hy : y ∈ Φ) (hz : z ∈ Φ)
    (kx : Kept B Φ ω x) (ky : Kept B Φ ω y) (kz : Kept B Φ ω z)
    (hv : Valid d (x.1, y.2.1, z.2.2)) : x = y ∧ y = z := by
  obtain ⟨bx, ex, cx⟩ := kx
  obtain ⟨by', ey, cy⟩ := ky
  obtain ⟨bz, ez, cz⟩ := kz
  have hsum := valid_sum ω hv (hΦ z hz) rfl
  dsimp only at hsum
  rw [ey, ez] at hsum
  have h1 : hX ω x.1 = hX ω z.1 :=
    hB (Finset.mem_coe.mpr bx) (Finset.mem_coe.mpr bz) (Finset.mem_coe.mpr by') hsum
  have h2 : hX ω y.1 = hX ω z.1 := by
    rw [h1] at hsum
    exact add_left_cancel hsum
  have hvΦ := hclosed x hx y hy z hz hv
  have vx : ((x.1, y.2.1, z.2.2) : Tri N) = x := by
    by_contra hne
    exact cx _ hvΦ hne (Or.inl rfl) ⟨rfl, by rw [ey, h2, ← h1]⟩
  have vy : ((x.1, y.2.1, z.2.2) : Tri N) = y := by
    by_contra hne
    exact cy _ hvΦ hne (Or.inr (Or.inl rfl)) ⟨by rw [h1, h2], ey⟩
  have vz : ((x.1, y.2.1, z.2.2) : Tri N) = z := by
    by_contra hne
    exact cz _ hvΦ hne (Or.inr (Or.inr rfl)) ⟨h1, by rw [ey, h2]⟩
  exact ⟨vx.symm.trans vy, vy.symm.trans vz⟩

variable [Fact M.Prime]

-- Fixing all weights but one nonzero coordinate fixes the last weight.
private theorem tie_count (δ : Fin N → ZMod M) (l₀ : Fin N) (hδ : δ l₀ ≠ 0) (c : ZMod M) :
    #{w : Fin N → ZMod M | ∑ l, w l * δ l = c} * M ≤ M ^ N := by
  classical
  let S : Finset (Fin N → ZMod M) := {w | ∑ l, w l * δ l = c}
  let f (p : (Fin N → ZMod M) × ZMod M) := Function.update p.1 l₀ p.2
  have hinj : Set.InjOn f (↑(S ×ˢ (univ : Finset (ZMod M))) : Set _) := by
    rintro ⟨w, g⟩ hw ⟨v, h⟩ hv he
    have hg : g = h := by simpa [f] using congrFun he l₀
    have hne (l : Fin N) (hl : l ≠ l₀) : w l = v l := by
      simpa [f, hl] using congrFun he l
    have hw' : ∑ l, w l * δ l = c := (mem_filter.mp (mem_product.mp hw).1).2
    have hv' : ∑ l, v l * δ l = c := (mem_filter.mp (mem_product.mp hv).1).2
    have hsplit (u : Fin N → ZMod M) :
        ∑ l, u l * δ l = u l₀ * δ l₀ + ∑ l ∈ univ.erase l₀, u l * δ l :=
      (Finset.add_sum_erase _ _ (mem_univ l₀)).symm
    have hrest : ∑ l ∈ univ.erase l₀, w l * δ l = ∑ l ∈ univ.erase l₀, v l * δ l :=
      Finset.sum_congr rfl fun l hl => by rw [hne l (mem_erase.mp hl).1]
    have h0 : w l₀ * δ l₀ = v l₀ * δ l₀ := by
      have := hw'.trans hv'.symm
      rw [hsplit w, hsplit v, hrest] at this
      exact add_right_cancel this
    refine Prod.ext (funext fun l => ?_) hg
    by_cases hl : l = l₀
    · subst hl
      exact mul_right_cancel₀ hδ h0
    · exact hne l hl
  have h := Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  simpa [S, ZMod.card] using h

/-- For prime `M` and any two sequences, at least `|B| * M^N` seeds give equal first and second
hashes in `B`. -/
theorem count_kept_hash (B : Finset (ZMod M)) (I J : Seq N) :
    B.card * M ^ N ≤ #{ω : Seed N M | hX ω I ∈ B ∧ hY ω J = hX ω I} := by
  classical
  let f (p : ZMod M × (Fin N → ZMod M)) : Seed N M := (p.2, p.1 - dot p.2 I, p.1 - dot p.2 J)
  have hmaps : ∀ p ∈ B ×ˢ (univ : Finset (Fin N → ZMod M)),
      f p ∈ ({ω : Seed N M | hX ω I ∈ B ∧ hY ω J = hX ω I} : Finset _) := by
    rintro ⟨b, w⟩ hp
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa [f, hX] using (mem_product.mp hp).1
    · simp [f, hX, hY]
  have hinj : Set.InjOn f (↑(B ×ˢ (univ : Finset (Fin N → ZMod M))) : Set _) := by
    rintro ⟨b, w⟩ _ ⟨b', w'⟩ _ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl, h1, -⟩ := he
    simp only [sub_left_inj] at h1
    rw [h1]
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [ZMod.card] using h

-- Two distinct label sequences with labels below `M` differ at a nonzero coordinate.
private theorem exists_ne_coord {I I' : Seq N} (hI : ∀ l, I l < M) (hI' : ∀ l, I' l < M)
    (hne : I ≠ I') : ∃ l, ((I' l : ZMod M) - I l) ≠ 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  refine ⟨l, fun h => hl ?_⟩
  have h' : (I l : ZMod M) = I' l := (sub_eq_zero.mp h).symm
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt (hI l), Nat.mod_eq_of_lt (hI' l)] at h'

private theorem dot_sub (w : Fin N → ZMod M) (I I' : Seq N) :
    dot w I' - dot w I = ∑ l, w l * ((I' l : ZMod M) - I l) := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

/-- For prime `M` and two distinct pairs of sequences with all entries below `M`, the number of
seeds making all four hashes equal in `B`, multiplied by `M`, is at most `|B| * M^N`. -/
theorem count_conflict (B : Finset (ZMod M)) {x y : Tri N}
    (hx : ∀ l, x.1 l < M ∧ x.2.1 l < M) (hy : ∀ l, y.1 l < M ∧ y.2.1 l < M)
    (hne : x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1) :
    #{ω : Seed N M | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1} * M ≤ B.card * M ^ N := by
  classical
  -- the two cases give the same count with `δ` the difference of the unequal blocks
  obtain ⟨δ, l₀, hδ, hS⟩ : ∃ (δ : Fin N → ZMod M) (l₀ : Fin N), δ l₀ ≠ 0 ∧
      ∀ ω : Seed N M, hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
        hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1 → ∑ l, ω.1 l * δ l = 0 := by
    rcases hne with h | h
    · obtain ⟨l₀, hl₀⟩ := exists_ne_coord (fun l => (hx l).1) (fun l => (hy l).1) h
      refine ⟨fun l => (y.1 l : ZMod M) - x.1 l, l₀, hl₀, fun ω hω => ?_⟩
      rw [← dot_sub, sub_eq_zero]
      have := hω.2.2.1
      simp only [hX] at this
      exact add_left_cancel this
    · obtain ⟨l₀, hl₀⟩ := exists_ne_coord (fun l => (hx l).2) (fun l => (hy l).2) h
      refine ⟨fun l => (y.2.1 l : ZMod M) - x.2.1 l, l₀, hl₀, fun ω hω => ?_⟩
      rw [← dot_sub, sub_eq_zero]
      have := hω.2.2.2.trans hω.2.1.symm
      simp only [hY] at this
      exact add_left_cancel this
  let T : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1}
  let S : Finset (Fin N → ZMod M) := {w | ∑ l, w l * δ l = 0}
  let f (ω : Seed N M) : ZMod M × (Fin N → ZMod M) := (hX ω x.1, ω.1)
  have hmaps : ∀ ω ∈ T, f ω ∈ B ×ˢ S := by
    intro ω hω
    have hω' := (mem_filter.mp hω).2
    exact mem_product.mpr ⟨hω'.1, mem_filter.mpr ⟨mem_univ _, hS ω hω'⟩⟩
  have hinj : Set.InjOn f (T : Set (Seed N M)) := by
    rintro ⟨w, u, v⟩ hω ⟨w', u', v'⟩ hω' he
    have hω₁ := (mem_filter.mp hω).2
    have hω₂ := (mem_filter.mp hω').2
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨hb, rfl⟩ := he
    have hu : u = u' := by
      simp only [hX] at hb
      exact add_right_cancel hb
    have hv : v = v' := by
      have e1 := hω₁.2.1
      have e2 := hω₂.2.1
      simp only [hX, hY] at e1 e2 hb
      have : v + dot w x.2.1 = v' + dot w x.2.1 := by rw [e1, e2, hb]
      exact add_right_cancel this
    rw [hu, hv]
  have h1 := Finset.card_le_card_of_injOn f hmaps hinj
  rw [card_product] at h1
  have h2 := tie_count δ l₀ hδ 0
  calc T.card * M ≤ B.card * S.card * M := Nat.mul_le_mul_right _ h1
    _ = B.card * (S.card * M) := by ring
    _ ≤ B.card * M ^ N := Nat.mul_le_mul_left _ h2

-- The laser-method selection: among the support triples `Φ` (closed under recombining blocks),
-- an induced matching inside the target triples `Ψ` keeps a share `|B| / (2 M²)` of `Ψ` when every
-- target triple meets at most `K ≤ M / 2` other support triples in a block.
open scoped Classical in
private theorem laser_matching {d : ℕ} (hdM : d < M) (B : Finset (ZMod M))
    (hB : ThreeAPFree (B : Set (ZMod M))) (Φ Ψ : Finset (Tri N)) (hΨ : Ψ ⊆ Φ)
    (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (K : ℕ) (hdeg : ∀ x ∈ Ψ, #{y ∈ Φ | y ≠ x ∧ Shares x y} ≤ K) (hKM : 2 * K ≤ M) :
    ∃ D ⊆ Ψ, (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, Valid d (x.1, y.2.1, z.2.2) → x = y ∧ y = z) ∧
      Ψ.card * B.card ≤ 2 * M ^ 2 * D.card := by
  classical
  have hM : 0 < M := (Fact.out : M.Prime).pos
  have hlt : ∀ x ∈ Φ, ∀ l, x.1 l < M ∧ x.2.1 l < M := fun x hx l => by
    have := hΦ x hx l
    constructor <;> omega
  -- each target triple is kept by at least half of the seeds that hash it into `B`
  have hone : ∀ x ∈ Ψ, B.card * M ^ N ≤ 2 * #{ω : Seed N M | Kept B Φ ω x} := by
    intro x hxΨ
    have hxΦ := hΨ hxΨ
    let Y := {y ∈ Φ | y ≠ x ∧ Shares x y}
    let A : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1}
    let Cy (y : Tri N) : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1}
    have hsub : A ⊆ ({ω | Kept B Φ ω x} : Finset (Seed N M)) ∪ Y.biUnion Cy := by
      intro ω hω
      have hω' := (mem_filter.mp hω).2
      by_cases hk : Kept B Φ ω x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hk⟩)
      · apply mem_union_right
        have hk' : ¬∀ y ∈ Φ, y ≠ x → Shares x y →
            ¬(hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1) := fun h => hk ⟨hω'.1, hω'.2, h⟩
        push Not at hk'
        obtain ⟨y, hyΦ, hyx, hsh, h1, h2⟩ := hk'
        exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyΦ, hyx, hsh⟩,
          mem_filter.mpr ⟨mem_univ _, hω'.1, hω'.2, h1, h2⟩⟩
    have hA : B.card * M ^ N ≤ A.card := count_kept_hash B x.1 x.2.1
    have hC : ∀ y ∈ Y, (Cy y).card * M ≤ B.card * M ^ N := by
      intro y hy
      obtain ⟨hyΦ, hyx, -⟩ := mem_filter.mp hy
      apply count_conflict B (hlt x hxΦ) (hlt y hyΦ)
      by_contra hcon
      push Not at hcon
      apply hyx
      have h3 : y.2.2 = x.2.2 := funext fun l => by
        have e1 := hΦ y hyΦ l
        have e2 := hΦ x hxΦ l
        rw [← hcon.1, ← hcon.2] at e1
        omega
      exact Prod.ext hcon.1.symm (Prod.ext hcon.2.symm h3)
    have h1 : A.card ≤ #{ω : Seed N M | Kept B Φ ω x} + ∑ y ∈ Y, (Cy y).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h2 : (∑ y ∈ Y, (Cy y).card) * M ≤ K * (B.card * M ^ N) := by
      rw [sum_mul]
      calc ∑ y ∈ Y, (Cy y).card * M ≤ ∑ _y ∈ Y, B.card * M ^ N := sum_le_sum hC
        _ = Y.card * (B.card * M ^ N) := by rw [sum_const, smul_eq_mul]
        _ ≤ K * (B.card * M ^ N) := Nat.mul_le_mul_right _ (hdeg x hxΨ)
    set b := B.card * M ^ N
    set k := #{ω : Seed N M | Kept B Φ ω x}
    set c := ∑ y ∈ Y, (Cy y).card
    have e1 : b * M ≤ k * M + K * b := by nlinarith
    have e2 : b * M ≤ (2 * k) * M := by nlinarith
    exact Nat.le_of_mul_le_mul_right e2 hM
  -- sum over the target triples and exchange the two sums
  have hsum : Ψ.card * (B.card * M ^ N) ≤
      2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by
    calc Ψ.card * (B.card * M ^ N) = ∑ _x ∈ Ψ, B.card * M ^ N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Ψ, 2 * #{ω : Seed N M | Kept B Φ ω x} := sum_le_sum hone
      _ = 2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by
        rw [← mul_sum]
        congr 1
        simp only [card_filter]
        exact sum_comm
  have hcard : Fintype.card (Seed N M) = M ^ N * M * M := by
    simp [Seed, Fintype.card_prod, ZMod.card, mul_assoc]
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Seed N M)))
    univ_nonempty (f := fun _ => Ψ.card * B.card)
    (g := fun ω => 2 * M ^ 2 * (Ψ.filter (Kept B Φ ω)).card) (by
      rw [sum_const, card_univ, hcard, smul_eq_mul, ← mul_sum]
      have := Nat.mul_le_mul_right (M ^ 2) hsum
      calc M ^ N * M * M * (Ψ.card * B.card) = Ψ.card * (B.card * M ^ N) * M ^ 2 := by ring
        _ ≤ 2 * (∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card) * M ^ 2 := this
        _ = 2 * M ^ 2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by ring)
  refine ⟨Ψ.filter (Kept B Φ ω), filter_subset _ _, ?_, hω⟩
  intro x hx y hy z hz hv
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  have hz' := mem_filter.mp hz
  exact kept_matching B hB Φ hΦ hclosed ω (hΨ hx'.1) (hΨ hy'.1) (hΨ hz'.1) hx'.2 hy'.2 hz'.2 hv

end Hash

-- Behrend's sets in the integers below `L` stay free of three-term progressions modulo `2L + 1`.
private theorem exists_threeAPFree_zmod (L : ℕ) :
    ∃ B : Finset (ZMod (2 * L + 1)), ThreeAPFree (B : Set (ZMod (2 * L + 1))) ∧
      B.card = rothNumberNat L := by
  classical
  obtain ⟨t, ht, hcard, hap⟩ := rothNumberNat_spec L
  refine ⟨t.image (Nat.cast : ℕ → ZMod (2 * L + 1)), ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb hc
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c', hc', rfl⟩ := hc
    have ha'' := mem_range.mp (ht ha')
    have hb'' := mem_range.mp (ht hb')
    have hc'' := mem_range.mp (ht hc')
    have h : a' + c' = b' + b' := by
      have h := habc
      rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [hap ha' hb' hc' h]
  · rw [Finset.card_image_of_injOn, hcard]
    intro a ha b hb hab
    have ha'' := mem_range.mp (ht ha)
    have hb'' := mem_range.mp (ht hb)
    have h : (a : ZMod (2 * L + 1)) = b := hab
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

open scoped Classical in
/-- **Selecting independent block triples.** Let $\Phi$ be a finite set of triples
$x = (x_1, x_2, x_3)$ of sequences of $N$ natural numbers whose entries add up to $d$ at every
position. Suppose that $\Phi$ is closed under recombination: if $x, y, z \in \Phi$ and the entries
of $(x_1, y_2, z_3)$ add up to $d$ at every position, then $(x_1, y_2, z_3) \in \Phi$. Let
$\Psi \subseteq \Phi$, and suppose that every $x \in \Psi$ agrees with at most $K$ other members
of $\Phi$ in at least one of the three sequences. Then there is a set $D \subseteq \Psi$ with
$$|\Psi| \le 36\,(K + d + 1)\, e^{4 \sqrt{\log(4 (K + d + 1))}}\, |D|$$
such that for $x, y, z \in D$ the entries of $(x_1, y_2, z_3)$ add up to $d$ at every position only
if $x = y = z$.

The proof hashes with a prime modulus from Bertrand's postulate and one of Behrend's sets without
three-term progressions, which costs the factor $e^{4 \sqrt{\log(4 (K + d + 1))}}$. -/
theorem laser_matching_bound {N d : ℕ} (Φ Ψ : Finset (Tri N)) (hΨ : Ψ ⊆ Φ)
    (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (K : ℕ) (hdeg : ∀ x ∈ Ψ, #{y ∈ Φ | y ≠ x ∧ Shares x y} ≤ K) :
    ∃ D ⊆ Ψ, (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, Valid d (x.1, y.2.1, z.2.2) → x = y ∧ y = z) ∧
      (Ψ.card : ℝ) ≤ 36 * ((K + d + 1 : ℕ) : ℝ) *
        Real.exp (4 * √(Real.log (4 * ((K + d + 1 : ℕ) : ℝ)))) * D.card := by
  obtain ⟨M, hMp, hM1, hM2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (K + d + 1)) (by omega)
  obtain ⟨L, rfl⟩ : ∃ L, M = 2 * L + 1 := by
    rcases hMp.eq_two_or_odd' with h | h
    · omega
    · exact h
  have : Fact (2 * L + 1).Prime := ⟨hMp⟩
  obtain ⟨B, hB, hBcard⟩ := exists_threeAPFree_zmod L
  obtain ⟨D, hDΨ, hDm, hD⟩ := laser_matching (M := 2 * L + 1) (d := d) (by omega) B hB Φ Ψ hΨ
    hΦ hclosed K hdeg (by omega)
  refine ⟨D, hDΨ, hDm, ?_⟩
  set k : ℕ := K + d + 1 with hk
  have hL1 : k ≤ L := by omega
  have hL2 : L ≤ 2 * k := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hroth := Behrend.roth_lower_bound (N := L)
  rw [← hBcard] at hroth
  have hD' : (Ψ.card : ℝ) * B.card ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card := by
    exact_mod_cast hD
  set E : ℝ := Real.exp (4 * √(Real.log L))
  set E' : ℝ := Real.exp (4 * √(Real.log (4 * (k : ℝ))))
  have hE : 0 < E := Real.exp_pos _
  have hEE : E ≤ E' := by
    have hL4 : (L : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : L ≤ 4 * k)
    have hlog : Real.log L ≤ Real.log (4 * k) := Real.log_le_log hLpos hL4
    have hsqrt : √(Real.log L) ≤ √(Real.log (4 * k)) := Real.sqrt_le_sqrt hlog
    exact Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-4 * √(Real.log L)) * E = 1 := by
    rw [← Real.exp_add]
    simp
  -- `|Ψ| L ≤ |Ψ| |B| E ≤ 2 M² |D| E`
  have h1 : (Ψ.card : ℝ) * L ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := by
    have h := mul_le_mul_of_nonneg_left hroth (Nat.cast_nonneg (α := ℝ) Ψ.card)
    calc (Ψ.card : ℝ) * L = Ψ.card * (L * (Real.exp (-4 * √(Real.log L)) * E)) := by
          rw [hinv, mul_one]
      _ = Ψ.card * (L * Real.exp (-4 * √(Real.log L))) * E := by ring
      _ ≤ Ψ.card * B.card * E := by gcongr
      _ ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := by gcongr
  have h2 : 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 ≤ 36 * (k : ℝ) * L := by
    have hk' : (L : ℝ) ≤ 2 * k := by exact_mod_cast hL2
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    push_cast
    nlinarith
  have h3 : (Ψ.card : ℝ) * L ≤ (36 * (k : ℝ) * E' * D.card) * L := by
    calc (Ψ.card : ℝ) * L ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := h1
      _ ≤ 36 * (k : ℝ) * L * D.card * E' := by gcongr
      _ = (36 * (k : ℝ) * E' * D.card) * L := by ring
  exact le_of_mul_le_mul_right h3 hLpos

/-! ### Permutations and factorials for counting words -/

-- A permutation preserving the first coordinate acts by a permutation on every fibre.
private theorem exists_perm_fiber {I : Type} {A : I → Type} [∀ i, Finite (A i)]
    (p : Equiv.Perm (Σ i, A i)) (hp : ∀ j, (p j).1 = j.1) (i : I) :
    ∃ q : Equiv.Perm (A i), ∀ a, p ⟨i, a⟩ = ⟨i, q a⟩ := by
  have h (a : A i) : ∃ b : A i, p ⟨i, a⟩ = ⟨i, b⟩ := by
    have := hp ⟨i, a⟩
    generalize p ⟨i, a⟩ = v at *
    rcases v with ⟨j, b⟩
    change j = i at this
    subst j
    exact ⟨b, rfl⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    have e : p ⟨i, a⟩ = p ⟨i, b⟩ := by rw [hf, hf, hab]
    exact eq_of_heq (Sigma.mk.inj (p.injective e)).2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

/-- **A lower bound on the logarithm of a factorial.** For positive integers $t$ and $n$,
$n\, t \log t + t\, n (\log n - 1) \le \log((t n)!)$. -/
theorem le_log_factorial_mul {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    (n : ℝ) * (t * Real.log t) + (t : ℝ) * (n * (Real.log n - 1)) ≤
      Real.log (t * n).factorial := by
  have h := Real.le_sum_log_nat (t * n)
  rw [Real.sum_log_eq_log_factorial, Nat.cast_mul, Real.log_mul (by positivity)
    (by positivity)] at h
  linarith

/-! ### Decks of blocks

A table has finitely many groups `c`, each with finitely many cells `e`; a cell has an entry
`row c e` and a frequency `w c e`. At scale `n` the cell `e` gets `w c e * n` slots. A deck
permutes the slots of every group, so it deals every cell with its frequency. The proofs that use
these lemmas choose the table. -/

section Decks

variable {G E : Type} {A : G → Type}

/-- **Slots of a group.** Let every cell $e$ of every group $c$ have a frequency
$w(c, e) \in \mathbb{N}$. A slot of the group $c$ at scale $n$ is a cell $e$ of $c$ together with a
number below $w(c, e)\, n$. -/
abbrev Slots (w : (c : G) → A c → ℕ) (n : ℕ) (c : G) := Σ e : A c, Fin (w c e * n)

/-- **Places.** Let every cell $e$ of every group $c$ have a frequency $w(c, e) \in \mathbb{N}$. A
place at scale $n$ is a group $c$ together with a slot of $c$: a cell $e$ of $c$ and a number below
$w(c, e)\, n$. -/
abbrev Places (w : (c : G) → A c → ℕ) (n : ℕ) := Σ c, Slots w n c

/-- **Decks.** Let every cell $e$ of every group $c$ have a frequency $w(c, e) \in \mathbb{N}$. A
deck at scale $n$ is a choice, for every group $c$, of a permutation of the slots of $c$: the pairs
of a cell $e$ of $c$ and a number below $w(c, e)\, n$. -/
abbrev Deck (w : (c : G) → A c → ℕ) (n : ℕ) := ∀ c, Equiv.Perm (Slots w n c)

/-- **Words.** Let every cell $e$ of every group $c$ have a frequency $w(c, e) \in \mathbb{N}$. A
word at scale $n$ chooses a cell of the group $c$ at every place $(c, s)$, where $s$ is a slot of
$c$. -/
abbrev Word (w : (c : G) → A c → ℕ) (n : ℕ) := (i : Places w n) → A i.1

variable {w : (c : G) → A c → ℕ} {n : ℕ}

/-- **The word dealt by a deck.** For a deck $\pi$ at some scale, this word has at the place
$(c, s)$ the cell of the slot $\pi_c(s)$. -/
def deal (π : Deck w n) : Word w n := fun i => (π i.1 i.2).1

variable [Fintype G] [∀ c, Fintype (A c)]

/-- **Product over a table.** Let there be finitely many groups $c$ with finitely many cells $e$
each. For frequencies $w(c, e)$ and a function $f$ on the cells, both with values in $\mathbb{N}$,
this is $\prod_{c} \prod_{e} f(c, e)^{w(c, e)}$. -/
def board (w f : (c : G) → A c → ℕ) : ℕ :=
  ∏ c, ∏ e, f c e ^ w c e

/-- **Total frequency of a label.** Let every cell $e$ of a group $c$ have an entry and a frequency
$w(c, e)$, and let $a$ assign a natural number, the label, to every entry. This is the sum of the
frequencies of those cells of $c$ whose entries have the same label as the entry of $e$. -/
def marginal (row : (c : G) → A c → E) (w : (c : G) → A c → ℕ) (a : E → ℕ) (c : G)
    (e : A c) : ℕ :=
  ∑ j, if a (row c j) = a (row c e) then w c j else 0

/-- **Product of the frequencies along a word.** For a word $f$ at some scale, this is the product
over all places $(c, s)$ of the frequency $w(c, f(c, s))$ of the cell chosen there. -/
def score (f : Word w n) : ℕ := ∏ i, w i.1 (f i)

/-- **Logarithm of a product over a table.** Let there be finitely many groups $c$ with finitely
many cells $e$ each, with frequencies $w(c, e) \in \mathbb{N}$, and let $f$ be a function on the
cells with positive integer values. Then
$\log \prod_{c, e} f(c, e)^{w(c, e)} = \sum_{c, e} w(c, e) \log f(c, e)$. -/
theorem log_board (f : (c : G) → A c → ℕ) (hf : ∀ c e, 0 < f c e) :
    Real.log (board w f) = ∑ c, ∑ e, (w c e : ℝ) * Real.log (f c e) := by
  simp only [board, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (by intro c _; exact (prod_pos fun e _ => pow_pos
    (Nat.cast_pos.mpr (hf c e)) _).ne')]
  refine sum_congr rfl fun c _ => ?_
  rw [Real.log_prod (by intro e _; exact (pow_pos (Nat.cast_pos.mpr (hf c e)) _).ne')]
  simp only [Real.log_pow]

/-- **Logarithm of the product of the group totals.** Let there be finitely many groups $c$ with
finitely many cells $e$ each, with frequencies $w(c, e) \in \mathbb{N}$, and suppose that
$W_c = \sum_e w(c, e)$ is positive for every $c$. Then
$\log \prod_{c, e} W_c^{w(c, e)} = \sum_c W_c \log W_c$. -/
theorem log_total (hw : ∀ c, 0 < ∑ e, w c e) :
    Real.log (board w fun c _ => ∑ e, w c e) =
      ∑ c, ((∑ e, w c e : ℕ) : ℝ) * Real.log (∑ e, w c e : ℕ) := by
  rw [log_board _ (fun c _ => hw c)]
  simp only [← sum_mul, ← Nat.cast_sum]

/-- **Products along a dealt word.** Let there be finitely many groups $c$ with finitely many cells
$e$ each, with frequencies $w(c, e) \in \mathbb{N}$, and let $f$ be a function on the cells with
values in $\mathbb{N}$. For every deck at scale $n$, the product over all places of the values of
$f$ at the cells of the dealt word is $\bigl(\prod_{c, e} f(c, e)^{w(c, e)}\bigr)^n$. -/
theorem board_prod (π : Deck w n) (f : (c : G) → A c → ℕ) :
    ∏ i : Places w n, f i.1 (deal π i) = board w f ^ n := by
  rw [Fintype.prod_sigma, board, ← Finset.prod_pow]
  apply prod_congr rfl
  intro c _
  change (∏ j : Slots w n c, f c (π c j).1) = _
  rw [Equiv.prod_comp (π c) (fun j : Slots w n c => f c j.1), Fintype.prod_sigma,
    ← Finset.prod_pow]
  apply prod_congr rfl
  intro e _
  simp [pow_mul]

variable {row : (c : G) → A c → E}

/-- **Number of places.** For finitely many groups $c$ with finitely many cells $e$ each, with
frequencies $w(c, e) \in \mathbb{N}$, this is the number of places at scale $n$. -/
abbrev Len (w : (c : G) → A c → ℕ) (n : ℕ) := Fintype.card (Places w n)

/-- **Labels along a word.** Let every cell have an entry, and let $a$ assign a natural number, the
label, to every entry. For a word at scale $n$, this is the sequence of the labels of its cells, in
a fixed numbering of the places by $0, 1, 2, \dots$ -/
def readAt (row : (c : G) → A c → E) (f : Word w n) (a : E → ℕ) :
    Fin (Len w n) → ℕ :=
  fun j => let i := (Fintype.equivFin (Places w n)).symm j; a (row i.1 (f i))

/-- **The label at a place.** Let $a$ assign a label to the entry of every cell. In the sequence of
labels along a word, the term with the number of the place $i$ is the label of the cell that the
word has at $i$. -/
theorem read_eq (f : Word w n) (a : E → ℕ) (i : Places w n) :
    readAt row f a (Fintype.equivFin _ i) = a (row i.1 (f i)) := by
  exact congrArg (fun i : Places w n => a (row i.1 (f i)))
    ((Fintype.equivFin (Places w n)).symm_apply_apply i)

/-- **Recombining the labels of three decks.** Let there be finitely many groups $c$ with finitely
many cells $e$ each, with frequencies $w(c, e) \in \mathbb{N}$, fix a scale $n$, and let $x, y, z$
assign natural numbers to the cells. Suppose that whenever cells $i, j, k$ of one group satisfy
$x(i) + y(j) + z(k) = d$, some cell $l$ of that group has $x(l) = x(i)$, $y(l) = y(j)$ and
$z(l) = z(k)$. Suppose also that a word has score $s$, the product of the frequencies of its cells,
as soon as its labels $x$ are those of the word dealt by one deck, its labels $y$ those of a second
and its labels $z$ those of a third.

Let $\pi, \sigma, \tau$ be decks for which at every place the label $x$ dealt by $\pi$, the label
$y$ dealt by $\sigma$ and the label $z$ dealt by $\tau$ add up to $d$. Then some word of score $s$
has exactly these three sequences of labels. -/
theorem decoded {x y z : E → ℕ} {d s : ℕ}
    (closed : ∀ (c : G) (i j k : A c), x (row c i) + y (row c j) + z (row c k) = d →
      ∃ l : A c, x (row c l) = x (row c i) ∧ y (row c l) = y (row c j) ∧ z (row c l) = z (row c k))
    (cross : ∀ (π σ τ : Deck w n) (f : Word w n),
      (∀ i, x (row i.1 (f i)) = x (row i.1 (deal π i))) →
      (∀ i, y (row i.1 (f i)) = y (row i.1 (deal σ i))) →
      (∀ i, z (row i.1 (f i)) = z (row i.1 (deal τ i))) → score f = s)
    (π σ τ : Deck w n) (hc : ∀ i : Places w n,
      x (row i.1 (deal π i)) + y (row i.1 (deal σ i)) + z (row i.1 (deal τ i)) = d) :
    ∃ f : Word w n, (readAt row f x, readAt row f y, readAt row f z) =
      (readAt row (deal π) x, readAt row (deal σ) y, readAt row (deal τ) z) ∧ score f = s := by
  choose f hx hy hz using fun i : Places w n =>
    closed i.1 (deal π i) (deal σ i) (deal τ i) (hc i)
  exact ⟨f, Prod.ext (funext fun j => hx _) (Prod.ext (funext fun j => hy _)
    (funext fun j => hz _)), cross π σ τ f hx hy hz⟩

private theorem score_sum [DecidableEq G] [∀ c, DecidableEq (A c)] (π : Deck w n) (a : E → ℕ) :
    (∑ f : Word w n, ∏ i,
      if a (row i.1 (f i)) = a (row i.1 (deal π i)) then w i.1 (f i) else 0) =
      board w (marginal row w a) ^ n := by
  rw [← board_prod π (marginal row w a)]
  unfold marginal
  rw [Fintype.prod_sum]

open scoped Classical in
/-- **Counting label triples through one sequence.** Let there be finitely many groups $c$ with
finitely many cells $e$ each, with frequencies $w(c, e) \in \mathbb{N}$, and let $x, y, z, a$ assign
natural numbers to the cells. Let $H$ be a finite set in which every element consists of the three
sequences of labels $x, y, z$ of some word of score $s$, the product of the frequencies of its
cells. Let $g$ send the three sequences of labels of every word to its sequence of labels $a$. Then
for every deck $\pi$ at scale $n$,
$$\#\{u \in H : g(u) = a(\pi)\} \cdot s \le \Bigl(\prod_{c, e} m(c, e)^{w(c, e)}\Bigr)^n,$$
where $a(\pi)$ is the sequence of labels $a$ of the word dealt by $\pi$, and $m(c, e)$ is the sum of
the frequencies of the cells of $c$ with the same label $a$ as $e$. -/
theorem star_bound {x y z : E → ℕ} {s : ℕ} {H : Finset (Tri (Len w n))}
    (hH : ∀ u ∈ H, ∃ f : Word w n,
      (readAt row f x, readAt row f y, readAt row f z) = u ∧ score f = s)
    (π : Deck w n) (a : E → ℕ) (g : Tri (Len w n) → Fin (Len w n) → ℕ)
    (hg : ∀ f : Word w n, g (readAt row f x, readAt row f y, readAt row f z) = readAt row f a) :
    #{u ∈ H | g u = readAt row (deal π) a} * s ≤ board w (marginal row w a) ^ n := by
  classical
  let S := {u ∈ H | g u = readAt row (deal π) a}
  let _ : Nonempty (Word w n) := ⟨deal (fun c => Equiv.refl (Slots w n c))⟩
  choose! f hf hw using fun u (hu : u ∈ S) => hH u (mem_filter.mp hu).1
  have hi : Set.InjOn f (↑S : Set (Tri (Len w n))) := by
    intro u hu v hv huv
    rw [← hf u hu, ← hf v hv, huv]
  rw [← score_sum π a, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn f hi (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
  intro u hu
  have hu' := (mem_filter.mp hu).2
  rw [← hf u hu, hg] at hu'
  rw [← hw u hu]
  exact le_of_eq (prod_congr rfl fun i _ => by
    have ha := congrFun hu' (Fintype.equivFin _ i)
    rw [read_eq, read_eq] at ha
    exact (ite_eq_left (show a (row i.1 (f u i)) = a (row i.1 (deal π i)) from ha)).symm)

/-- **Counting the words dealt by decks.** Let there be finitely many groups $c$ with finitely many
cells $e$ each, with frequencies $w(c, e) \in \mathbb{N}$ of sum $W_c$ over the cells of $c$. Let
$x, y, z$ assign natural numbers to the cells so that two different cells of one group never agree
in both $x$ and $y$. If the words dealt by all decks at scale $n$ have $N$ different triples of
sequences of labels $x, y, z$, then $\prod_c (W_c\, n)! \le N \prod_{c, e} (w(c, e)\, n)!$. -/
theorem target_card [DecidableEq G] [∀ c, DecidableEq (A c)] {x y z : E → ℕ}
    (inj : ∀ (c : G) (e j : A c), x (row c e) = x (row c j) → y (row c e) = y (row c j) → e = j)
    (n : ℕ) :
    (∏ c, ((∑ e, w c e) * n).factorial) ≤
      (univ.image fun π : Deck w n => ((readAt row (deal π) x, readAt row (deal π) y,
        readAt row (deal π) z) : Tri (Len w n))).card * ∏ c, ∏ e, (w c e * n).factorial := by
  -- Two decks dealing the same word differ by permutations of the slots of each cell.
  classical
  let word (π : Deck w n) : Tri (Len w n) :=
    (readAt row (deal π) x, readAt row (deal π) y, readAt row (deal π) z)
  let targets := univ.image word
  choose repr _ hr using fun u : ↥targets => mem_image.mp u.property
  let Tail := (c : G) → (e : A c) → Equiv.Perm (Fin (w c e * n))
  let reassemble (z : ↥targets × Tail) : Deck w n := fun c =>
    (repr z.1 c).trans (Equiv.sigmaCongrRight (z.2 c))
  have hsurj : Function.Surjective reassemble := by
    intro π
    let u : ↥targets := ⟨word π, mem_image.mpr ⟨π, mem_univ _, rfl⟩⟩
    have he : word (repr u) = word π := hr u
    have heq (c : G) (j : Slots w n c) : (π c j).1 = (repr u c j).1 := by
      let k := Fintype.equivFin (Places w n) ⟨c, j⟩
      have hx := congrFun (congrArg Prod.fst he) k
      have hy := congrFun (congrArg (fun z => z.2.1) he) k
      simp only [k, word, read_eq] at hx hy
      exact (inj c (repr u c j).1 _ hx hy).symm
    let p (c : G) := (repr u c).symm.trans (π c)
    have hp (c : G) (j : Slots w n c) : (p c j).1 = j.1 := by
      change (π c ((repr u c).symm j)).1 = _
      rw [heq, Equiv.apply_symm_apply]
    choose q hq using fun c e => exists_perm_fiber (p c) (hp c) e
    refine ⟨(u, q), ?_⟩
    funext c
    apply Equiv.ext
    intro j
    have eq : (Equiv.sigmaCongrRight (q c)) (repr u c j) = p c (repr u c j) := by
      generalize repr u c j = v
      rcases v with ⟨e, a⟩
      exact (hq c e a).symm
    change (Equiv.sigmaCongrRight (q c)) (repr u c j) = π c j
    rw [eq]
    simp [p]
  have h := Fintype.card_le_of_surjective reassemble hsurj
  have hs (c : G) : Fintype.card (Slots w n c) = (∑ e, w c e) * n := by
    simp [Slots, sum_mul]
  simpa only [Deck, Tail, Fintype.card_pi, Fintype.card_prod, Fintype.card_perm, hs,
    Fintype.card_fin, Fintype.card_coe] using h

end Decks

/-! ### The support of the tensor with `q = 5` -/

/-- Accept permutations of zero with two equal digits from one to five, or of two zeros with six. -/
abbrev Accept (x y z : Fin 7) :=
  (x = 0 ∧ y = z ∧ 0 < y.val ∧ y.val ≤ 5) ∨ (y = 0 ∧ x = z ∧ 0 < x.val ∧ x.val ≤ 5) ∨
  (z = 0 ∧ x = y ∧ 0 < x.val ∧ x.val ≤ 5) ∨ (x = 0 ∧ y = 0 ∧ z = 6) ∨
  (x = 0 ∧ y = 6 ∧ z = 0) ∨ (x = 6 ∧ y = 0 ∧ z = 0)

/-- Whether a triple of coordinates lies in the support is decidable. -/
instance instDecidableAccept (x y z : Fin 7) : Decidable (Accept x y z) := by
  unfold Accept
  infer_instance

/-- Over any field, the Coppersmith–Winograd coefficient at `q = 5` is one for accepted triples
and zero otherwise. -/
theorem cw_digit {F : Type u} [Field F] (x y z : Fin 7) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F 5 (by decide)) x y z =
      if Accept x y z then 1 else 0 := by
  have h : ∀ a b c : Fin 7,
      (if a = 0 ∧ b = c ∧ 0 < b.val ∧ b.val ≤ 5 then 1 else 0 : ℕ) +
      (if b = 0 ∧ a = c ∧ 0 < a.val ∧ a.val ≤ 5 then 1 else 0) +
      (if c = 0 ∧ a = b ∧ 0 < a.val ∧ a.val ≤ 5 then 1 else 0) +
      (if a = 0 ∧ b = 0 ∧ c = 6 then 1 else 0) +
      (if a = 0 ∧ b = 6 ∧ c = 0 then 1 else 0) +
      (if a = 6 ∧ b = 0 ∧ c = 0 then 1 else 0) = if Accept a b c then 1 else 0 := by
    decide +kernel
  rw [coppersmithWinogradTensor_coefficients]
  have hh := congrArg (Nat.cast : ℕ → F) (h x y z)
  push_cast at hh
  exact hh

/-- **Powers of the Coppersmith–Winograd tensor with $q = 5$ are indicators.** Over every field, the
coefficient of the $N$-th power at $(x, y, z)$ is $1$ if for every position $l$ one of
$x_l, y_l, z_l$ is $0$ and the other two are equal and between $1$ and $5$, or two of them are $0$
and the third is $6$; otherwise it is $0$. -/
theorem cwPow_five {F : Type u} [Field F] {N : ℕ} (x y z : Fin N → Fin 7) :
    cwPow F 5 (by decide) N x y z = if ∀ l, Accept (x l) (y l) (z l) then 1 else 0 := by
  unfold cwPow
  simp_rw [cw_digit]
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

/-! ### From copies to circuits -/

-- A decomposition of the `m × p` by `p × n` multiplication tensor into `R` terms.
private def Decomp (F : Type u) [Field F] (m p n R : ℕ) : Prop :=
  ∃ terms : Fin R → RankOneTrilinearTerm F (Fin m × Fin p) (Fin p × Fin n) (Fin n × Fin m),
    ∀ a b c, matrixMultiplicationTensor F m p n a b c = ∑ s, (terms s).eval a b c

private theorem restrict_decomp {F : Type u} [Field F] {A B C A' B' C' : Type}
    {R : ℕ} {T : A → B → C → F} {S : A' → B' → C' → F}
    (hTS : Restricts T S) (terms : Fin R → RankOneTrilinearTerm F A B C)
    (hT : ∀ x y z, T x y z = ∑ i, (terms i).eval x y z) :
    ∃ terms' : Fin R → RankOneTrilinearTerm F A' B' C',
      ∀ a b c, S a b c = ∑ i, (terms' i).eval a b c := by
  obtain ⟨L, M, D, hS⟩ := hTS
  exact ⟨fun i => ⟨(terms i).left ∘ L, (terms i).middle ∘ M, (terms i).right ∘ D⟩,
    fun a b c => (hS a b c).trans (hT _ _ _)⟩

-- One restriction of a power to `t` copies gives a batch with few terms per copy.
private theorem exists_batch {F : Type u} [Field F] [Infinite F] {q N m p t : ℕ} (hq : 0 < q)
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (h2 : (2 : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ (ε / 2))
    (hR : (((7 * N + 1) * (q + 2) ^ N : ℕ) : ℝ) ≤ t * ((m * m : ℕ) : ℝ) ^ (1 + ε / 2))
    (hres : Restricts (cwPow F q hq N) (copies F t m p m)) :
    2 ≤ m * m ∧ ∃ s : ℕ, (s : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ (1 + ε) ∧ Batch F m p m t s := by
  classical
  obtain ⟨terms, hterms⟩ := cw_power_decomposition (F := F) q hq N
  obtain ⟨terms', hterms'⟩ := restrict_decomp hres terms hterms
  set X : ℝ := ((m * m : ℕ) : ℝ) with hX
  have hmn : 2 ≤ m * m := by
    by_contra hlt
    have hle : X ≤ 1 := by rw [hX]; exact_mod_cast (by omega : m * m ≤ 1)
    have : X ^ (ε / 2) ≤ 1 := Real.rpow_le_one (by positivity) hle (by positivity)
    linarith
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ m * m)
  let s := (7 * N + 1) * (q + 2) ^ N / t + 1
  have key (R : ℕ) : R ≤ (R / t + 1) * t := by
    have := Nat.lt_div_mul_add (a := R) ht
    rw [Nat.add_mul, one_mul]
    omega
  have hst : (7 * N + 1) * (q + 2) ^ N ≤ s * t := key _
  refine ⟨hmn, s, ?_, ?_⟩
  · have hdiv : (((7 * N + 1) * (q + 2) ^ N / t : ℕ) : ℝ) ≤ X ^ (1 + ε / 2) := by
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ (by exact_mod_cast ht)]
      linarith
    have hone : 1 ≤ X ^ (1 + ε / 2) := Real.one_le_rpow hX1 (by positivity)
    calc (s : ℝ) = (((7 * N + 1) * (q + 2) ^ N / t : ℕ) : ℝ) + 1 := by push_cast [s]; rfl
      _ ≤ 2 * X ^ (1 + ε / 2) := by linarith
      _ ≤ X ^ (ε / 2) * X ^ (1 + ε / 2) := by gcongr
      _ = X ^ (1 + ε) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin ((7 * N + 1) * (q + 2) ^ N)) ≤ Fintype.card (Fin s × Fin t) by
        simpa using hst)
    let z : RankOneTrilinearTerm F (Fin t × (Fin m × Fin p)) (Fin t × (Fin p × Fin m))
      (Fin t × (Fin m × Fin m)) := ⟨0, 0, 0⟩
    refine ⟨Function.extend f terms' (fun _ => z), ?_⟩
    intro i j k a b c
    rw [show (if i = j ∧ j = k then matrixMultiplicationTensor F m p m a b c else 0) =
      copies F t m p m (i, a) (j, b) (k, c) from rfl, hterms']
    apply Fintype.sum_of_injective f f.injective
    · intro r hr
      rw [Function.extend_apply' _ _ _ hr]
      simp [z, RankOneTrilinearTerm.eval]
    · intro r
      rw [f.injective.extend_apply]

-- Repeating the batch often enough makes the factor `t` add at most `ε / 2` to the exponent of the
-- number of terms. The factor `s` gives at most `2 + ε / 2`, so the exponent is at most `2 + ε`.
private theorem exists_block {F : Type u} [Field F] {m p t s : ℕ} {a ε : ℝ} (hε : 0 < ε)
    (hmn : 2 ≤ m * m) (ht : 0 < t) (hp : (m : ℝ) ^ a ≤ p)
    (hs : (s : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ (1 + ε / 4)) (hB : Batch F m p m t s) :
    ∃ b r R : ℕ, 2 ≤ b ∧ (b : ℝ) ^ a ≤ r ∧ (R : ℝ) ≤ (b : ℝ) ^ (2 + ε) ∧ Decomp F b r b R := by
  have hm : 2 ≤ m := by nlinarith
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0 : ℝ) < m := by linarith
  have hgrow : 1 < (m : ℝ) ^ (ε / 2) := Real.one_lt_rpow hm' (by positivity)
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (t : ℝ) hgrow
  have hdt : (t : ℝ) ≤ ((m : ℝ) ^ (ε / 2)) ^ (d + 1) :=
    hd.le.trans (pow_le_pow_right₀ hgrow.le (by omega))
  obtain ⟨w, hw⟩ := hB.iterate ht (d + 1)
  refine ⟨m ^ (d + 1), p ^ (d + 1), s ^ (d + 1) * t, hm.trans (Nat.le_self_pow (by omega) _),
    ?_, ?_, fun i => w (finProdFinEquiv.symm i), fun a b c => (hw a b c).trans
      (finProdFinEquiv.symm.sum_comp fun r => (w r).eval a b c).symm⟩
  · rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm hm0.le]
    exact pow_le_pow_left₀ (by positivity) hp _
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm hm0.le]
    rw [Nat.cast_mul, ← sq] at hs
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs _) hdt (by positivity)
      (by positivity)).trans ?_
    rw [← mul_pow, ← Real.rpow_natCast_mul hm0.le, ← Real.rpow_add hm0]
    push_cast
    rw [show (2 : ℝ) * (1 + ε / 4) + ε / 2 = 2 + ε by ring]

/-- **From copies inside powers of the Coppersmith–Winograd tensor to circuits.** Let $F$ be an
infinite field and $a \ge 0$ a real number. Suppose that for every $\varepsilon > 0$ there are
natural numbers $q, N, m, p, t$ with $q, t > 0$ and
$$2 \le (m^2)^{\varepsilon}, \qquad m^a \le p, \qquad
(7 N + 1)(q + 2)^N \le t\, (m^2)^{1 + \varepsilon},$$
such that $t$ independent copies of the tensor for multiplying an $m \times p$ matrix by a
$p \times m$ matrix can be read off, at chosen coordinates, from the $N$-th power of the
Coppersmith–Winograd tensor with parameter $q$ over $F$. Then the exponent $2$ is admissible at
aspect $a$ over $F$: for every $\varepsilon > 0$, circuits of size $O(n^{2 + \varepsilon})$ multiply
an $n \times \lceil n^a \rceil$ matrix by an $\lceil n^a \rceil \times n$ matrix. -/
theorem hasRectangularCircuitExponent_of_restricts {F : Type u} [Field F] [Infinite F] {a : ℝ}
    (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q N m p t : ℕ, ∃ hq : 0 < q, 0 < t ∧
      (2 : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ ε ∧ (m : ℝ) ^ a ≤ p ∧
      (((7 * N + 1) * (q + 2) ^ N : ℕ) : ℝ) ≤ t * ((m * m : ℕ) : ℝ) ^ (1 + ε) ∧
      Restricts (cwPow F q hq N) (copies F t m p m)) :
    HasRectangularCircuitExponent F a 2 := by
  refine ⟨ha, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨q, N, m, p, t, hq, ht, h2, hp, hR, hres⟩ := h (ε / 2 / 4 / 2) (by positivity)
  obtain ⟨hmn, s, hs, hB⟩ := exists_batch hq ht (by positivity) h2 hR hres
  obtain ⟨b, r, R, hb, hr, hR, terms, ht⟩ :=
    exists_block (ε := ε / 2) (by positivity) hmn ht hp hs hB
  have hr0 : 0 < r := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ a :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < b)) _
    exact_mod_cast hpos.trans_le hr
  have hbr : b * r ≤ R := decomposition_input_lower terms ht ⟨0, by omega⟩
  have hbb : b * b ≤ R := decomposition_output_lower terms ht ⟨0, hr0⟩
  obtain ⟨D, hD, hd⟩ := bound_from_decomposition b r R _ (2 + ε / 2) (ε / 2) ha
    (by positivity) (by positivity) hb hbr hbb hr hR terms ht
  refine ⟨D, hD, 1, le_rfl, fun n hn => ?_⟩
  obtain ⟨c, hc, hs⟩ := hd n hn
  exact ⟨c, hc, by rwa [show 2 + ε / 2 + ε / 2 = 2 + ε by ring] at hs⟩

end Cslib.Complexity.Algebraic.LaserMethod
