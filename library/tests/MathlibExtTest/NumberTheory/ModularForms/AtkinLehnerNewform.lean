/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerNewform
import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct

/-! Tests for `MathlibExt.NumberTheory.ModularForms.AtkinLehnerNewform`. -/

open CongruenceSubgroup ModularForm ModularFormClass

namespace MathlibExtTest.AtkinLehnerNewform

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- At an exact prime divisor `p` of the level the eigenvalue is `-a_p(f)`.
example (hf : f.IsGamma0Newform) {p : ℕ} (hp : p.Prime) (W : AtkinLehnerDatum N p) :
    alSlash W 2 ⇑f = -qCoeff ⇑f p • ⇑f := by
  simpa [hp.primeFactors] using hf.alSlash_of_squarefree W hp.prime.squarefree

-- At `Q = 1` the product is empty.
example (hf : f.IsGamma0Newform) (W : AtkinLehnerDatum N 1) : alSlash W 2 ⇑f = ⇑f := by
  simpa using hf.alSlash_of_squarefree W squarefree_one

-- At squarefree level `N` the Fricke operator multiplies `f` by the product over all `p ∣ N`.
example (hf : f.IsGamma0Newform) (hN : Squarefree N) :
    ⇑(CuspForm.fricke N 2 f) = (∏ p ∈ N.primeFactors, -qCoeff ⇑f p) • ⇑f := by
  let W : AtkinLehnerDatum N N := ⟨1, (mul_one N).symm, 1, N - 1, by push_cast; ring⟩
  rw [← CuspForm.alSlash_eq_fricke W f, hf.alSlash_of_squarefree W hN]

-- The complementary factor need not be squarefree: level `24 = 3 * 8` at `Q = 3`.
example {g : CuspForm (Gamma0 24) 2} (hg : g.IsGamma0Newform) :
    alSlash (⟨8, rfl, 3, 1, by norm_num⟩ : AtkinLehnerDatum 24 3) 2 ⇑g = -qCoeff ⇑g 3 • ⇑g := by
  simpa [Nat.prime_three.primeFactors] using
    hg.alSlash_of_squarefree ⟨8, rfl, 3, 1, by norm_num⟩ Nat.prime_three.prime.squarefree

end MathlibExtTest.AtkinLehnerNewform
