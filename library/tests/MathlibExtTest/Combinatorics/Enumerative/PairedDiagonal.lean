/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.PairedDiagonal

/-!
# Paired diagonals of products of complex series in two variables per block
-/

open MathlibExt.Combinatorics MvPowerSeries Function.Embedding

-- The coefficient of matching monomials on the two blocks is the product of their amplitudes.
example (k : Fin 2 →₀ ℕ) (a b : ℂ) :
    coeff (k.sumElim k)
      (rename inl (monomial k a) * rename inr (monomial k b)) = a * b := by
  rw [← (hadamard_product_paired_diagonal 2 (by decide) (monomial k a) (monomial k b) k).1]
  simp

-- If the second series has zero coefficient at k, the successive diagonal extraction gives zero.
example (F G : MvPowerSeries (Fin 2) ℂ) (k : Fin 2 →₀ ℕ) (h : coeff k G = 0) :
    let H := rename (inl : Fin 2 ↪ Fin 2 ⊕ Fin 2) F * rename inr G
    let c := fun m : Fin 2 →₀ ℕ => coeff (k.sumElim m) H
    (List.finRange 2).foldl (fun g i => fun m => g (m.update i (k i))) c 0 = 0 := by
  exact (hadamard_product_paired_diagonal 2 (by decide) F G k).2.symm.trans (by simp [h])
