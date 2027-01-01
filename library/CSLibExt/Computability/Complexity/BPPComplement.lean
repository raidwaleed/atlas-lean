/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# BPP is closed under complement

For a decision problem `L` on bitstrings, `Lᶜ` is the decision problem `fun x ↦ !L x`. The result is
`bpp_closed_under_compl`.

## Proof

Negate the output of the verifier of `L` and keep its polynomial. Among the $2^m$ random strings of
length $m$, the strings accepted by the new verifier are those rejected by the old one, so a count
of at least $\tfrac23 2^m$ becomes one of at most $\tfrac13 2^m$, and conversely. Negation of
the output bit keeps polynomial time.
-/

public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

private theorem compl_mem {L : DecisionProblem} (h : L ∈ BPP) : Lᶜ ∈ BPP := by
  obtain ⟨p, R, hR, h⟩ := h
  refine ⟨p, fun q ↦ !R q, ?_, fun x ↦ ?_⟩
  · have hh := isPolyTime_dup.comp (isPolyTime_heads fun a _ => !a)
    exact (hR.comp isPolyTime_singleton).comp hh
  · have h := h x
    revert h
    generalize p.eval x.length = m
    rintro ⟨h1, h2⟩
    have hc : {r : Fin m → Bool | (!R (x, List.ofFn r)) = true} =
        {r : Fin m → Bool | R (x, List.ofFn r) = true}ᶜ := by
      ext r; simp
    have hs := Set.ncard_add_ncard_compl {r : Fin m → Bool | R (x, List.ofFn r) = true}
    have hn : Nat.card (Fin m → Bool) = 2 ^ m := by simp
    rw [hn] at hs
    rw [hc]
    constructor
    · intro hL
      have := h2 (by simpa using hL)
      omega
    · intro hL
      have := h1 (by simpa using hL)
      omega

/-- **BPP is closed under complement.** Let $L$ be a decision problem on bitstrings and let $L^c$
accept exactly the strings that $L$ rejects. Then $L$ belongs to $\mathsf{BPP}$ if and only if
$L^c$ does. Equivalently, $\mathsf{BPP}$ is the class $\mathsf{coBPP}$ of the problems whose
complements lie in $\mathsf{BPP}$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
Press, 2009 (not read; unverified). -/
theorem bpp_closed_under_compl :
    (∀ L : DecisionProblem, L ∈ BPP ↔ Lᶜ ∈ BPP) ∧ BPP = {L | Lᶜ ∈ BPP} := by
  have h (L : DecisionProblem) : L ∈ BPP ↔ Lᶜ ∈ BPP :=
    ⟨compl_mem, fun h ↦ by simpa using compl_mem h⟩
  exact ⟨h, Set.ext h⟩

end Cslib.Complexity.Classes
