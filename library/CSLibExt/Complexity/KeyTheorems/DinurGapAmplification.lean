/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Alphabet
public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Amplify

/-!
# Dinur's gap amplification: the combinatorial PCP theorem

Dinur's proof of the PCP theorem proceeds by *gap amplification* for 2CSPs (binary
constraint satisfaction problems): for bounded input alphabet size, a polynomial-time
transformation that allows the number of variables to grow linearly in the input variable
and constraint counts, increases the number of constraints by at most a constant factor,
and amplifies the unsatisfiability gap by a constant factor `c > 1` up to a cap. Iterating
amplification with a suitable alphabet reduction gives the PCP theorem. The statement here
does not require the composition to increase the gap. A 2CSP instance is `(variable count,
alphabet size, constraints)`, a constraint being `(u, v, allowed pairs)`; its value under an
assignment `Fin I.1 → Fin I.2.1` is the fraction of satisfied constraints (`1` on the empty
instance). Well-formedness means that every constraint mentions variables below the variable
count and allowed pairs of labels below the alphabet size. Gap amplification must
genuinely amplify: the factor `c` is strictly greater than `1`, the amplified gap is
capped at a fixed constant `α < 1`, well-formedness is preserved, the alphabet grows
to at most `Σ ^ e` for a constant exponent `e` (graph powering replaces labels by
local views), and the degree at each index is bounded by `D` times one plus its input
degree, including at new indices. The identity transformation is excluded. Alphabet
reduction is parameterized by the amplifier's own base alphabet `S0` and exponent
`e`: it accepts exactly the amplifier's output alphabet bound `S0 ^ e` (when
starting from base alphabet `S0`) and returns alphabet `S0`, with nondegenerate
bounds `2 ≤ S0` and `2 ≤ e` so `S0 ^ e > S0` and the reduction must genuinely
shrink the alphabet. The theorem shares one set of constants across both steps and
states the composed step explicitly: `Tred ∘ Tamp` maps base-alphabet instances to
base-alphabet instances with gap `δ ↦ min α' (c' * min α (c * δ))`.

The proof takes `S0 = 3`. `Cloud.amplifier_exists` in `Amplify` applies
`Regular.regular_amplification` after degree splitting. `Seed` and `BuildExpander` supply the
expander tables, `PreprocessBounds` their estimates, and `Clouds` through `Transfer` the
reduction on constraint lists. `Alphabet`
proves `reduction_exists` for every exponent `e ≥ 2`. The theorem below combines the
two maps with a common bound on their variable counts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

open MetaMathlibExt.ComplexityTheory
open Internal.Cloud (amplifier_exists)

/-- **Dinur's gap amplification and alphabet reduction.** There exist natural numbers
$S_0, e, d, D, d', V$ and rationals $c, \alpha, c', \alpha'$ with $S_0 \ge 2$, $e \ge 2$, $c > 1$,
$0 < \alpha < 1$, $d \ge 1$, $D \ge 1$, $0 < c' \le 1$, $0 < \alpha' < 1$, $d' \ge 1$ and $V \ge 1$,
and maps $A$ and $R$ from 2CSP instances to 2CSP instances, with the following properties.
Both maps are polynomial-time computable: for each $T \in \{A, R\}$ there is a polynomial-time
computable function $f$ from lists of booleans to lists of booleans such that, for every 2CSP
instance $I$, decoding $f$ applied to the bitstring encoding of $I$ succeeds and returns $T(I)$.
The map $A$ is a gap amplification with constants $S_0, c, \alpha, d, D, e, V$, and $R$ is an
alphabet reduction with constants $S_0, e, c', \alpha', d', V$. Finally, for every 2CSP instance $I$
with alphabet size at most $S_0$, the instance $J = R(A(I))$ has alphabet size at most $S_0$; if $I$
is well-formed then so is $J$; if some assignment gives $I$ value $1$ then some assignment gives
$J$ value $1$; and for every rational $\delta$ with $0 < \delta \le 1$, if every assignment gives
$I$ value at most $1 - \delta$, then every assignment gives $J$ value at most
$1 - \min(\alpha', c' \min(\alpha, c\delta))$.

The proved theorem requires amplification only for alphabet sizes up to $S_0$ and allows up to
$V(m + n + 1)$ output variables for $m$ constraints and $n$ input variables; Dinur's paper does
not state the stronger requirement of exactly $n$ output variables for every alphabet size.
The stronger form is open and is requested in `DinurGapAmplificationWanted.lean`.

The constants $c$ and $c'$ are not tied together: the statement does not assert $c' c > 1$, so
the composed map $R \circ A$ need not enlarge the gap.

Source: I. Dinur, "The
PCP theorem by gap amplification", Journal of the ACM 54 (2007), 12:1-12:44 (Proceedings
of the Thirty-Eighth Annual ACM Symposium on Theory of Computing, STOC 2006, 241-250). -/
public theorem dinur_gap_amplification :
    ∃ (S0 e : ℕ) (c α c' α' : ℚ) (d D d' V : ℕ),
      2 ≤ S0 ∧ 2 ≤ e ∧ 1 < c ∧ 0 < α ∧ α < 1 ∧ 1 ≤ d ∧ 1 ≤ D ∧
      0 < c' ∧ c' ≤ 1 ∧ 0 < α' ∧ α' < 1 ∧ 1 ≤ d' ∧ 1 ≤ V ∧
      ∃ (Tamp Tred : CSPInstance → CSPInstance) (famp fred : List Bool → List Bool),
        IsPolyTime famp ∧ IsPolyTime fred ∧
        (∀ I : CSPInstance,
          MetaMathlibExt.BitstringEncoding.bitDecode (famp
            (MetaMathlibExt.BitstringEncoding.bitEncode I)) = some (Tamp I)) ∧
        (∀ I : CSPInstance,
          MetaMathlibExt.BitstringEncoding.bitDecode (fred
            (MetaMathlibExt.BitstringEncoding.bitEncode I)) = some (Tred I)) ∧
        gapAmplification S0 c α d D e V Tamp ∧
        alphabetReduction S0 e c' α' d' V Tred ∧
        ∀ I : CSPInstance, I.2.1 ≤ S0 →
          (Tred (Tamp I)).2.1 ≤ S0 ∧
          (CSPWellFormed I → CSPWellFormed (Tred (Tamp I))) ∧
          ((∃ assign, cspVal I assign = 1) → ∃ assign, cspVal (Tred (Tamp I)) assign = 1) ∧
          ∀ (δ : ℚ), 0 < δ → δ ≤ 1 →
            (∀ assign, cspVal I assign ≤ 1 - δ) →
              ∀ assign, cspVal (Tred (Tamp I)) assign ≤
                1 - min α' (c' * min α (c * δ)) := by
  obtain ⟨e, c, α, d, D, W, A, he, ⟨fa, hfa, hfa'⟩, _, hc, hα, hu, hd, hD, hW, hgap⟩ :=
    amplifier_exists
  obtain ⟨c', α', d', U, R, ⟨fr, hfr, hfr'⟩, _, _, hc', hc'1, hα', hu', hd', _, hred⟩ :=
    Internal.reduction_exists e he
  let V := max W U
  have hV : 1 ≤ V := hW.trans (le_max_left _ _)
  refine ⟨3, e, c, α, c', α', d, D, d', V, by decide, he, hc, hα, hu, hd, hD,
    hc', hc'1, hα', hu', hd', hV, A, R, fa, fr, hfa, hfr, ?_, ?_, ?_, ?_, ?_⟩
  · intro I
    rw [hfa', MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  · intro I
    rw [hfr', MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  · refine ⟨by decide, hc, hα, hu, hd, hD, hV, ?_⟩
    intro I hI
    exact ⟨(hgap I hI).1.trans (Nat.mul_le_mul_right _ (le_max_left W U)), (hgap I hI).2⟩
  · refine ⟨by decide, he, hc', hc'1, hα', hu', hd', hV, ?_⟩
    intro I hI
    exact ⟨(hred I hI).1.trans (Nat.mul_le_mul_right _ (le_max_right W U)), (hred I hI).2⟩
  intro I hI
  obtain ⟨-, hq, hw, -, -, hs, hg⟩ := hgap I hI
  obtain ⟨-, hq', hw', -, hs', hg'⟩ := hred (A I) (hq.trans (Nat.pow_le_pow_left hI e))
  refine ⟨hq', hw' ∘ hw, hs' ∘ hs, ?_⟩
  intro δ hδ hδ' h
  apply hg' _ _ _ (hg δ hδ hδ' h)
  · exact lt_min hα (mul_pos (zero_lt_one.trans hc) hδ)
  · exact (min_le_left _ _).trans hu.le

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
