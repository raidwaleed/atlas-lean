/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeasibleBasisExtensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Ring

/-!
# FEASIBLE BASIS EXTENSION belongs to NP

The certificate consists of an integer `d` and a list that pairs each selected column index with
a row of an integer matrix `N`. The verifier checks that the instance is well formed, that the
list selects `m` distinct columns of `A` and every column of `S`, that `d ≠ 0`, and that
`N B = d I` and `(N a) d ≥ 0`, where `B` is the submatrix of `A` on the selected columns. If the
instance is well formed and `B` is a feasible basis containing `S`, then `det B` and the adjugate
of `B` give an accepted certificate; the verifier does not compute them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw

private abbrev Inst := FeasibleBasisExtensionInstance
private abbrev Z := ℕ × ℕ
private abbrev Row := List Z
private abbrev Entry := ℕ × Row
private abbrev Cert := Z × List Entry

/-! ### Signed arithmetic on pairs -/

private def times (x y : Z) : Z :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private theorem val_times (x y : Z) : intVal (times x y) = intVal x * intVal y := by
  simp only [times, intVal, Nat.cast_add, Nat.cast_mul]
  ring

private def dot (u v : Row) : Z :=
  (((u.zip v).map fun p => (times p.1 p.2).1).sum, ((u.zip v).map fun p => (times p.1 p.2).2).sum)

private theorem val_dot {m : ℕ} (u : Row) {v : Row} (hv : v.length = m) :
    intVal (dot u v) = ∑ k : Fin m, intVal (u.getD k (0, 0)) * intVal (v.getD k (0, 0)) := by
  subst hv
  induction v generalizing u with
  | nil => simp [dot, intVal]
  | cons y v ih =>
    cases u with
    | nil => simp [dot, intVal]
    | cons x u =>
      refine Eq.trans ?_ (Fin.sum_univ_succ (n := v.length) _).symm
      refine Eq.trans ?_ (congrArg₂ (· + ·) (val_times x y) (ih u))
      simp only [dot, intVal, List.zip_cons_cons, List.map_cons, List.sum_cons, Nat.cast_add]
      ring

private def same (x y : Z) : Bool := decide (x.1 + y.2 = y.1 + x.2)

private theorem same_iff (x y : Z) : same x y = true ↔ intVal x = intVal y := by
  rw [same, decide_eq_true_eq, intVal, intVal, sub_eq_sub_iff_add_eq_add]
  norm_cast

/-! ### The check on the instance and the certificate -/

-- Since the selected columns are distinct, equality of their labels picks out the diagonal
-- of `N B`. Thus each row can be checked without maintaining a position counter.
private def rowTest (i : Inst) (c : Cert) (e : Entry) : Bool :=
  decide (e.1 < i.2.1) &&
    decide ((times (dot e.2 i.2.2.2.1) c.1).2 ≤ (times (dot e.2 i.2.2.2.1) c.1).1) &&
    c.2.all fun t => same (dot e.2 (i.2.2.1.map fun r => r.getD t.1 (0, 0)))
      (if e.1 = t.1 then c.1 else (0, 0))

private def check (p : Inst × Cert) : Bool :=
  decide (p.1.2.2.1.length = p.1.1) && p.1.2.2.1.all (fun r => decide (r.length = p.1.2.1)) &&
    decide (p.1.1 < p.1.2.1) && decide (p.1.2.2.2.1.length = p.1.1) &&
    decide (p.1.2.2.2.2.dedup = p.1.2.2.2.2) &&
    p.1.2.2.2.2.all (fun j => decide (j < p.1.2.1)) && decide (p.1.2.2.2.2.length < p.1.1) &&
    decide (p.2.2.length = p.1.1) &&
    decide ((p.2.2.map Prod.fst).dedup = p.2.2.map Prod.fst) &&
    p.1.2.2.2.2.all (fun j => decide (j ∈ p.2.2.map Prod.fst)) && !same p.2.1 (0, 0) &&
    p.2.2.all (rowTest p.1 p.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check rowTest same dot times
  fun_prop

/-! ### Correctness of the scaled inverse test -/

private theorem check_iff (i : Inst) (d : Z) (l : List Entry) :
    check (i, d, l) = true ↔ WellFormed i ∧ l.length = i.1 ∧ (l.map Prod.fst).Nodup ∧
      (∀ j ∈ i.2.2.2.2, j ∈ l.map Prod.fst) ∧ intVal d ≠ 0 ∧
      ∀ e ∈ l, rowTest i (d, l) e = true := by
  have hz : intVal (0, 0) = 0 := by simp [intVal]
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, Bool.not_eq_true', ← Bool.not_eq_true, same_iff, hz, and_assoc, ne_eq]

private def rowsMat {m : ℕ} (f : Fin m → Entry) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun k r => intVal ((f k).2.getD r (0, 0))

private theorem rowTest_iff {i : Inst} (hi : WellFormed i) {d : Z} {f : Fin i.1 → Entry}
    {σ : Fin i.1 → Fin i.2.1} (hinj : Function.Injective σ) (hs : ∀ j, (f j).1 = (σ j).val) :
    (∀ k, rowTest i (d, List.ofFn f) (f k) = true) ↔
      (∀ k, 0 ≤ (rowsMat f).mulVec (vecA i) k * intVal d) ∧
      rowsMat f * (matA i).submatrix id σ = intVal d • (1 : Matrix (Fin i.1) (Fin i.1) ℚ) := by
  have he (k j : Fin i.1) : intVal (dot (f k).2 (i.2.2.1.map fun r => r.getD (f j).1 (0, 0))) =
      (rowsMat f * (matA i).submatrix id σ) k j := by
    rw [hs, val_dot _ ((List.length_map _).trans hi.1), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := List.getD_map i.2.2.1 [] (n := r.val) (fun a => a.getD (σ j) (0, 0))
    exact congrArg (_ * intVal ·) h
  have ht (k j : Fin i.1) : intVal (if (f k).1 = (f j).1 then d else (0, 0)) =
      (intVal d • (1 : Matrix (Fin i.1) (Fin i.1) ℚ)) k j := by
    simp only [hs, Fin.val_inj, hinj.eq_iff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp [intVal]
  have hv (k : Fin i.1) : intVal (dot (f k).2 i.2.2.2.1) = (rowsMat f).mulVec (vecA i) k :=
    val_dot _ hi.2.2.2.1
  have hn (z : Z) : z.2 ≤ z.1 ↔ 0 ≤ intVal z := by rw [intVal, sub_nonneg, Nat.cast_le]
  have hb (k : Fin i.1) : (f k).1 < i.2.1 := hs k ▸ (σ k).isLt
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq, hb, true_and, hn, val_times, hv,
    List.all_eq_true, List.forall_mem_ofFn_iff, same_iff, he, ht, forall_and, ← Matrix.ext_iff]

private theorem scaled {m : ℕ} {B N : Matrix (Fin m) (Fin m) ℚ} {d : ℚ}
    (hd : d ≠ 0) (h : N * B = d • (1 : Matrix (Fin m) (Fin m) ℚ)) (a : Fin m → ℚ) :
    B.det ≠ 0 ∧ ((∀ k, 0 ≤ N.mulVec a k * d) ↔ ∀ k, 0 ≤ B⁻¹.mulVec a k) := by
  have hinv : (d⁻¹ • N) * B = 1 := by rw [Matrix.smul_mul, h, inv_smul_smul₀ hd]
  refine ⟨(Matrix.isUnit_det_of_left_inverse hinv).ne_zero, ?_⟩
  rw [Matrix.inv_eq_left_inv hinv, Matrix.smul_mulVec]
  exact forall_congr' fun k => by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_nonneg_iff, mul_nonneg_iff]

private theorem sound {i : Inst} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ FeasibleBasisExtensionFeasible i := by
  obtain ⟨d, l⟩ := c
  obtain ⟨hi, hlen, hn, hc, hd, hr⟩ := (check_iff i d l).mp h
  obtain ⟨f, rfl⟩ : ∃ f : Fin i.1 → Entry, l = List.ofFn f :=
    ⟨fun k => l.get (k.cast hlen.symm),
      (List.ofFn_get l).symm.trans (List.ofFn_congr hlen l.get)⟩
  rw [List.map_ofFn, List.nodup_ofFn] at hn
  rw [List.map_ofFn] at hc
  have ht (k : Fin i.1) := hr (f k) (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hb (k : Fin i.1) : (f k).1 < i.2.1 := by
    have hk := ht k
    simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1.1
  let σ : Fin i.1 → Fin i.2.1 := fun k => ⟨(f k).1, hb k⟩
  have hinj : Function.Injective σ := fun _ _ h => hn (congrArg Fin.val h)
  obtain ⟨hv, hm⟩ := (rowTest_iff hi hinj fun _ => rfl).mp ht
  obtain ⟨hdet, hfeas⟩ := scaled hd hm (vecA i)
  exact ⟨hi, σ, hinj, fun j hj => List.mem_ofFn.mp (hc j hj), hdet, hfeas.mp hv⟩

private def signed (z : ℤ) : Z := (z.toNat, (-z).toNat)

private theorem val_signed (z : ℤ) : intVal (signed z) = (z : ℚ) := by
  unfold intVal signed
  exact_mod_cast Int.toNat_sub_toNat_neg z

private def basis (i : Inst) (σ : Fin i.1 → Fin i.2.1) : Matrix (Fin i.1) (Fin i.1) ℤ :=
  Matrix.of fun r j =>
    let z := (i.2.2.1.getD r []).getD (σ j) (0, 0)
    (z.1 : ℤ) - z.2

private def rows (i : Inst) (σ : Fin i.1 → Fin i.2.1) (k : Fin i.1) : Entry :=
  ((σ k).val, List.ofFn fun r => signed ((basis i σ).adjugate k r))

private def witness (i : Inst) (σ : Fin i.1 → Fin i.2.1) : Cert :=
  (signed (basis i σ).det, List.ofFn (rows i σ))

private theorem complete {i : Inst} (hi : WellFormed i) {σ : Fin i.1 → Fin i.2.1}
    (hinj : Function.Injective σ) (hc : ∀ j ∈ i.2.2.2.2, ∃ k, (σ k).val = j)
    (hdet : ((matA i).submatrix id σ).det ≠ 0)
    (hv : ∀ k, 0 ≤ Matrix.mulVec ((matA i).submatrix id σ)⁻¹ (vecA i) k) :
    check (i, witness i σ) = true := by
  have hB : (Int.castRingHom ℚ).mapMatrix (basis i σ) = (matA i).submatrix id σ := by
    ext r j
    simp [basis, matA, intVal]
  have hd : intVal (signed (basis i σ).det) = ((matA i).submatrix id σ).det := by
    rw [← hB, ← RingHom.map_det]
    exact val_signed _
  have hN : rowsMat (rows i σ) = ((matA i).submatrix id σ).adjugate := by
    rw [← hB, ← RingHom.map_adjugate]
    ext k r
    simp [rowsMat, rows, val_signed]
  rw [witness, check_iff, List.map_ofFn, List.nodup_ofFn, List.forall_mem_ofFn_iff,
    rowTest_iff hi hinj fun _ => rfl, hN, hd]
  have hm := Matrix.adjugate_mul ((matA i).submatrix id σ)
  exact ⟨hi, List.length_ofFn, fun _ _ h => hinj (Fin.ext h),
    fun j hj => List.mem_ofFn.mpr (hc j hj), hdet, (scaled hdet hm (vecA i)).2.mpr hv, hm⟩

/-! ### Bit bounds for the determinant and the entries of the adjugate -/

private theorem abs_basis_le (i : Inst) (σ : Fin i.1 → Fin i.2.1) (r j : Fin i.1) :
    |basis i σ r j| ≤ (2 : ℤ) ^ (bitEncode i).length := by
  have h := length_encode_getD_le (i.2.2.1.getD r []) (σ j) (0, 0)
  have h' := length_encode_getD_le i.2.2.1 r []
  have hi := (length_encode_fst_le i.2.2).trans
    ((length_encode_snd_le i.2).trans (length_encode_snd_le i))
  simp only [BinaryNatEncoding.bitEncode_pair_nat_length, encode_nil, List.length_nil,
    Nat.size_zero] at h h'
  change |(((i.2.2.1.getD r []).getD (σ j) (0, 0)).1 : ℤ) - _| ≤ _
  generalize (i.2.2.1.getD r []).getD (σ j) (0, 0) = z at h ⊢
  have hp : (z.1 : ℤ) < 2 ^ (bitEncode i).length := by exact_mod_cast Nat.size_le.mp (by omega)
  have hq : (z.2 : ℤ) < 2 ^ (bitEncode i).length := by exact_mod_cast Nat.size_le.mp (by omega)
  rw [abs_le]
  omega

private theorem det_length {m n : ℕ} (hm : m ≤ n) {A : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ r j, |A r j| ≤ (2 : ℤ) ^ n) :
    (bitEncode (signed A.det)).length ≤ 6 * (n * n) + 4 := by
  have hb : |A.det| ≤ (m.factorial : ℤ) * ((2 : ℤ) ^ n) ^ m := by
    simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hA
  rw [Int.abs_eq_natAbs] at hb
  have hf := (Nat.factorial_le_pow m).trans
    (Nat.pow_le_pow_left (hm.trans Nat.lt_two_pow_self.le) m)
  have hs : A.det.natAbs < 2 ^ (2 * (n * n) + 1) := by
    calc A.det.natAbs
      _ ≤ m.factorial * (2 ^ n) ^ m := by exact_mod_cast hb
      _ ≤ (2 ^ n) ^ m * (2 ^ n) ^ m := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (2 * (n * m)) := by rw [← pow_mul, two_mul, pow_add]
      _ < 2 ^ (2 * (n * n) + 1) := Nat.pow_lt_pow_right (by decide)
          (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)))
  have hp := Nat.size_le.mpr (hs.trans_le' (show A.det.toNat ≤ _ by omega))
  have hq := Nat.size_le.mpr (hs.trans_le' (show (-A.det).toNat ≤ _ by omega))
  rw [BinaryNatEncoding.bitEncode_pair_nat_length, signed]
  dsimp only
  omega

private def budget {R : Type} [Semiring R] (x : R) : R :=
  let z := 6 * (x * x) + 4
  2 * z + 1 + x * (2 * (2 * x + 1 + x * (2 * z + 1)) + 1)

private theorem short {i : Inst} (hi : WellFormed i) (σ : Fin i.1 → Fin i.2.1) :
    (bitEncode (witness i σ)).length ≤ budget (bitEncode i).length := by
  have hB := abs_basis_le i σ
  have hi' := length_encode_snd_le i
  have hs : i.2.1.size ≤ (bitEncode i).length := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (length_encode_fst_le i.2).trans hi'
  have hm : i.1 ≤ (bitEncode i).length := hi.1.ge.trans ((length_le_encode_list _).trans
    ((length_encode_fst_le i.2.2).trans ((length_encode_snd_le i.2).trans hi')))
  generalize (bitEncode i).length = n at *
  have ha (k r : Fin i.1) : (bitEncode (signed ((basis i σ).adjugate k r))).length ≤
      6 * (n * n) + 4 := by
    rw [Matrix.adjugate_apply]
    refine det_length hm fun a b => ?_
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    · rw [abs_one]; exact one_le_pow₀ (by decide)
    · rw [abs_zero]; exact pow_nonneg (by decide) _
    · exact hB a b
  have list {α : Type} [BitstringEncoding α] {B : ℕ} (g : Fin i.1 → α)
      (h : ∀ k, (bitEncode (g k)).length ≤ B) :
      (bitEncode (List.ofFn g)).length ≤ n * (2 * B + 1) :=
    (length_encode_list_le _ B (List.forall_mem_ofFn_iff.mpr h)).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hm))
  have hd := det_length hm hB
  rw [witness, length_encode_prod]
  refine Nat.add_le_add (by dsimp only; omega) (list _ fun k => ?_)
  rw [rows, length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have := (Nat.size_le_size (σ k).isLt.le).trans hs
  exact Nat.add_le_add (by dsimp only; omega) (list _ (ha k))

/-- **FEASIBLE BASIS EXTENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feasibleBasisExtension_mem_NP :
    feasibleBasisExtensionDec ∈ Cslib.Complexity.NP := by
  have hz := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hz' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hz))
        (polyCanonical_prod (polyCanonical_list hz) (polyCanonical_list polyCanonical_nat)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hz'))
        (polyDecodable_prod (polyDecodable_list hz') (polyDecodable_list polyDecodable_nat)))))
    (polyCanonical_prod hz
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_list hz))))
    (polyDecodable_prod hz'
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list hz'))))
    (fun x => ?_) polyCheck (fun _ _ => sound) (budget Polynomial.X) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [feasibleBasisExtensionDec, hx]
  · rintro i ⟨hi, σ, hinj, hc, hdet, hv⟩
    exact ⟨witness i σ, complete hi hinj hc hdet hv, by simpa [budget] using short hi σ⟩

end MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension
