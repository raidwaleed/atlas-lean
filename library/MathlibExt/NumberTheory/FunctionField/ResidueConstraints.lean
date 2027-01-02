/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueBlocks
public import MathlibExt.NumberTheory.FiniteFieldLine.FiberMultiplicity

/-!
# Counting fibers by polynomial constraints

Bound the size of a set on which scaled Hasse derivatives of the members of a polynomial
family agree with polynomials of smaller degree.
-/

open Polynomial Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {E G : Type*} [Field E] [Finite E] [Fintype G]

private lemma count_roots_order {K : Type} [Field K] (S : Finset K) (p : K[X]) (hp : p ≠ 0)
    (m : ℕ) (h : ∀ x ∈ S, ∀ j < m, (hasseDeriv j p).eval x = 0) :
    S.card * m ≤ p.natDegree := by
  classical
  have hm (x) (hx : x ∈ S) : m ≤ p.rootMultiplicity x := by
    rw [le_rootMultiplicity_iff hp, X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
    exact fun j hj => (taylor_coeff x p j).trans (h x hx j hj)
  calc
    _ = ∑ _ ∈ S, m := by simp
    _ ≤ ∑ x ∈ S, p.roots.count x := sum_le_sum fun x hx => by rw [count_roots]; exact hm x hx
    _ ≤ ∑ x ∈ S ∪ p.roots.toFinset, p.roots.count x := sum_le_sum_of_subset subset_union_left
    _ = p.roots.card := Multiset.sum_count_eq_card fun _ hx => mem_union_right _
      (Multiset.mem_toFinset.mpr hx)
    _ ≤ _ := card_roots' p

/-- Let `S` be a finite set in a field extension of a finite field `E`. Let `W g` be
polynomials over `E` of degree at most `Q*d`, independent modulo `X^Q` for coefficients
of degree at most `A`, where `A ≤ Q`. Suppose on `S` the Hasse derivatives of orders `l<M`
of `X^i * W g * X^(Q*j)` for `i<A, j<B`, multiplied by the `l`-th power of a fixed polynomial
nonvanishing on `S`, are represented over `E` by polynomials of degree at most `i+j+c*l`.
If `M*(A+B+c*M) < B*|G|*A`, then `|S|*M ≤ Q*(B+d+1)`. -/
public theorem fiber_constraints {K : Type} [Field K] (f : E →+* K) (S : Finset K)
    (W : G → E[X]) (D : E[X]) (Q A B M c d : ℕ) (hA : A ≤ Q)
    (hw : ∀ g, (W g).natDegree ≤ Q * d)
    (hi : ∀ p : G → E[X], (∀ g, (p g).natDegree ≤ A) → X ^ Q ∣ ∑ g, p g * W g → p = 0)
    (hne : ∀ x ∈ S, D.eval₂ f x ≠ 0)
    (hr : ∀ (l : Fin M) (j : Fin B) (g : G) (i : Fin A), ∃ p : E[X],
      p.natDegree ≤ i.val + j.val + c * l.val ∧ ∀ x ∈ S,
      p.eval₂ f x = (hasseDeriv l.val ((X ^ i.val * W g * X ^ (Q * j.val)).map f)).eval x *
        (D.eval₂ f x) ^ l.val)
    (hdim : M * (A + B + c * M) < B * Fintype.card G * A) : S.card * M ≤ Q * (B + d + 1) := by
  classical
  let I := Fin B × G × Fin A
  let L (u : I) := X ^ u.2.2.val * W u.2.1 * X ^ (Q * u.1.val)
  choose p hp he using hr
  let P (l : Fin M) (u : I) := p l u.1 u.2.1 u.2.2
  have hd : Fintype.card (Fin M) * (A + B + c * M) < Fintype.card I := by
    simpa only [I, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hdim
  have hP (l : Fin M) (u : I) : (P l u).natDegree < A + B + c * M := by
    have h := Nat.mul_le_mul_left c l.isLt.le
    apply (hp l u.1 u.2.1 u.2.2).trans_lt
    have := u.2.2.isLt
    have := u.1.isLt
    omega
  obtain ⟨b, hb, hz⟩ := FiniteFieldLine.constraints hd P hP
  let H := ∑ u : I, C (b u) * L u
  have hH : H ≠ 0 := fun h => hb (block_independence W (Nat.le_succ A) hi b h)
  have hdeg : H.natDegree ≤ Q * (B + d + 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h := natDegree_mul_le (p := (X : E[X]) ^ u.2.2.val) (q := W u.2.1)
    rw [natDegree_X_pow] at h ⊢
    have h1 := hw u.2.1
    have h2 := Nat.mul_le_mul_left Q u.1.isLt.le
    have h3 := u.2.2.isLt
    rw [mul_add, mul_add, mul_one]
    omega
  refine (count_roots_order S (H.map f) ((Polynomial.map_ne_zero_iff f.injective).mpr hH) M
    ?_).trans (natDegree_map_le.trans hdeg)
  intro x hx l hl
  let k : Fin M := ⟨l, hl⟩
  apply mul_right_cancel₀ (pow_ne_zero l (hne x hx))
  rw [zero_mul]
  have h := congrArg (eval₂RingHom f x) (hz k)
  rw [map_sum, map_zero] at h
  refine Eq.trans ?_ h
  unfold H
  rw [Polynomial.map_sum, map_sum, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Polynomial.map_mul, map_C, C_mul', map_smul, eval_smul, smul_eq_mul, map_mul,
    coe_eval₂RingHom, eval₂_C]
  change _ = f (b u) * (p k u.1 u.2.1 u.2.2).eval₂ f x
  rw [he k u.1 u.2.1 u.2.2 x hx, mul_assoc]

end MetaMathlibExt.PolynomialCharacter
