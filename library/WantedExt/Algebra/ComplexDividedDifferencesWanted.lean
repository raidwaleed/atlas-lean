/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic

public section

namespace WantedExt.Algebra.ComplexDividedDifferencesWanted

/-- **Scalar and vector divided differences at complex nodes.** Let $n\ge 1$ and
let $z_1,\ldots,z_n$ be pairwise distinct complex numbers. For
$f:\mathbb C\to\mathbb C$, the scalar divided difference is defined by
$f[z_1]=f(z_1)$ and, for $n>1$, by
$$
f[z_1,\ldots,z_n]
=\frac{f[z_1,\ldots,z_{n-1}]-f[z_2,\ldots,z_n]}{z_1-z_n}.
$$
For $F=(f_1,\ldots,f_m):\mathbb C\to\mathbb C^m$, the vector divided
difference is defined by $(F[z_1,\ldots,z_n])_j=f_j[z_1,\ldots,z_n]$
for $1\le j\le m$.

Source: P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*,
arXiv:1606.06572v1, Definition 4, pp. 2–3. -/
def_wanted scalarAndVectorDividedDifferences :
    { D :
        ((k : ℕ) → (z : Fin (k + 1) → ℂ) → Function.Injective z → (ℂ → ℂ) → ℂ) ×
        ((m k : ℕ) → (z : Fin (k + 1) → ℂ) → Function.Injective z →
          (ℂ → Fin m → ℂ) → Fin m → ℂ) //
      (∀ (z : Fin 1 → ℂ) (hz : Function.Injective z) (f : ℂ → ℂ),
        D.1 0 z hz f = f (z 0)) ∧
      (∀ (k : ℕ) (z : Fin (k + 2) → ℂ) (hz : Function.Injective z)
          (hp : Function.Injective (fun i : Fin (k + 1) => z i.castSucc))
          (ht : Function.Injective (fun i : Fin (k + 1) => z i.succ))
          (f : ℂ → ℂ),
        D.1 (k + 1) z hz f =
          (D.1 k (fun i => z i.castSucc) hp f - D.1 k (fun i => z i.succ) ht f) /
            (z 0 - z (Fin.last (k + 1)))) ∧
      (∀ (m k : ℕ) (z : Fin (k + 1) → ℂ) (hz : Function.Injective z)
          (F : ℂ → Fin m → ℂ) (j : Fin m),
        D.2 m k z hz F j = D.1 k z hz (fun w => F w j)) }

end WantedExt.Algebra.ComplexDividedDifferencesWanted
