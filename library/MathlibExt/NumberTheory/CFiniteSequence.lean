/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
import Mathlib.Tactic.Order

/-!
# C-finite integer sequences and presentations

A C-finite integer sequence satisfies a constant-coefficient integer recurrence after
some offset. Such sequences are exactly those presented from the start by a positive-order
integer recurrence with initial values, allowing zero coefficients.
-/

public section

namespace MetaMathlibExt

/-- **C-finite integer sequences.** An integer sequence $s \colon \mathbb{N} \to \mathbb{Z}$ is
C-finite if there are $p, q \in \mathbb{N}$ and integers $c_0, \dots, c_{p-1}$ such that
$s(n + p) = \sum_{i=0}^{p-1} c_i \, s(n + i)$ for every $n \ge q$.

Source: JIS VOL26/Fischer–Kotek–Makowsky,
<https://cs.uwaterloo.ca/journals/JIS/VOL26/Makowsky/makowsky16.tex>, lines 249–259;
concept `jis_term_8dfeefcfa70ce96efa8b4fb3`. -/
@[expose] def IsIntegerCFiniteSequence (s : ℕ → ℤ) : Prop :=
  ∃ p q, ∃ c : Fin p → ℤ, ∀ n, q ≤ n → s (n + p) = ∑ i, c i * s (n + (i : ℕ))

/-- **Solutions of linear recurrences are C-finite.** Let $p \in \mathbb{N}$ and let
$c_0, \dots, c_{p-1}$ be integers. If an integer sequence $s$ satisfies
$s(n + p) = \sum_{i=0}^{p-1} c_i \, s(n + i)$ for every $n \in \mathbb{N}$, then $s$ is C-finite. -/
theorem isIntegerCFiniteSequence_of_isSolution (E : LinearRecurrence ℤ) (s : ℕ → ℤ)
    (h : E.IsSolution s) : IsIntegerCFiniteSequence s :=
  ⟨E.order, 0, E.coeffs, fun n _ => h n⟩

/-- **Discarding the exceptional prefix of a C-finite recurrence.** Let $s$ be an integer
sequence, let $p, q \in \mathbb{N}$ and let $c_0, \dots, c_{p-1}$ be integers. If
$s(n + p) = \sum_{i=0}^{p-1} c_i \, s(n + i)$ for every $n \ge q$, then the shifted sequence
$t(n) = s(n + q)$ satisfies $t(n + p) = \sum_{i=0}^{p-1} c_i \, t(n + i)$ for every
$n \in \mathbb{N}$. -/
theorem isSolution_tail_of_cFiniteWitness (s : ℕ → ℤ) (p q : ℕ) (c : Fin p → ℤ)
    (h : ∀ n, q ≤ n → s (n + p) = ∑ i, c i * s (n + (i : ℕ))) :
    (LinearRecurrence.mk p c).IsSolution (fun n => s (n + q)) := by
  intro n
  have hn : q ≤ n + q := by omega
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (n + q) hn

/-- **A tail of a C-finite sequence satisfies a linear recurrence.** If an integer sequence $s$
is C-finite, then there are a shift $q \in \mathbb{N}$, an order $p \in \mathbb{N}$ and integers
$c_0, \dots, c_{p-1}$ such that the shifted sequence $t(n) = s(n + q)$ satisfies
$t(n + p) = \sum_{i=0}^{p-1} c_i \, t(n + i)$ for every $n \in \mathbb{N}$. -/
theorem IsIntegerCFiniteSequence.exists_isSolution_tail {s : ℕ → ℤ}
    (h : IsIntegerCFiniteSequence s) :
    ∃ (E : LinearRecurrence ℤ) (q : ℕ), E.IsSolution (fun n => s (n + q)) := by
  obtain ⟨p, q, c, hc⟩ := h
  exact ⟨LinearRecurrence.mk p c, q, isSolution_tail_of_cFiniteWitness s p q c hc⟩

/-- **Finite data for an integer linear recurrence.** For an order $k \ge 1$, a presentation
stores two integer tuples: coefficients $a_1, \ldots, a_k$ in order of increasing lag and
initial terms $b_0, \ldots, b_{k-1}$. No coefficient is required to be nonzero.

Source: derived here from Mathlib's `LinearRecurrence` with initial values. -/
structure IntegerLinearRecurrencePresentation where
  /-- The number of preceding terms in the recurrence. -/
  order : ℕ
  /-- A presentation has positive order. -/
  order_pos : 0 < order
  /-- Entry `i` is the coefficient of the term `i + 1` steps back. -/
  coeffs : Fin order → ℤ
  /-- Initial terms, starting at index zero. -/
  init : Fin order → ℤ

namespace IntegerLinearRecurrencePresentation

variable (P : IntegerLinearRecurrencePresentation)

-- Mathlib indexes from the oldest term, so the coefficient of u(n+i) is a(k-i).
private def toLinearRecurrence : LinearRecurrence ℤ :=
  ⟨P.order, fun i => P.coeffs i.rev⟩

/-- **Presented integer linear recurrence sequences.** Given an order $k \ge 1$,
integer coefficients $a_1, \ldots, a_k$ (possibly zero) and integer initial values
$b_0, \ldots, b_{k-1}$, the sequence presented is the unique $u : \mathbb{N} \to \mathbb{Z}$
with $u_i = b_i$ for $0 \le i < k$ and $u_{n+k} = \sum_{j=1}^k a_j u_{n+k-j}$ for every
$n \ge 0$.

Source: derived here from Mathlib's `LinearRecurrence.mkSol`. -/
def sequence : ℕ → ℤ :=
  P.toLinearRecurrence.mkSol P.init

/-- **Characterization of the sequence given by a presentation.** For an integer presentation
of order $k \ge 1$ with lag coefficients $a_1,\ldots,a_k$ and initial values $b_0,\ldots,b_{k-1}$,
an integer sequence $u$ equals the presented sequence if and only if $u_i=b_i$ for $0 \le i < k$
and $u_{n+k}=\sum_{j=1}^k a_j u_{n+k-j}$ for every $n \ge 0$. Zero coefficients are allowed.

Source: derived here. -/
theorem eq_sequence_iff {u : ℕ → ℤ} :
    u = P.sequence ↔ (∀ i : Fin P.order, u i = P.init i) ∧
      ∀ n, u (n + P.order) = ∑ i, P.coeffs i * u (n + (i.rev : ℕ)) := by
  have hsum (n : ℕ) : (∑ i, P.coeffs i * u (n + (i.rev : ℕ))) =
      ∑ i, P.toLinearRecurrence.coeffs i * u (n + (i : ℕ)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp [toLinearRecurrence]
  simp_rw [hsum]
  constructor
  · rintro rfl
    exact ⟨P.toLinearRecurrence.mkSol_eq_init P.init, P.toLinearRecurrence.is_sol_mkSol P.init⟩
  · exact fun ⟨hi, hr⟩ => P.toLinearRecurrence.eq_mk_of_is_sol_of_eq_init' hr hi

end IntegerLinearRecurrencePresentation

/-- **C-finiteness and presentations.** An integer sequence $s$ admits a presentation of
positive order with integer coefficients (possibly zero) and integer initial values if and only
if there are $p,q \in \mathbb{N}$ and integers $c_i$ for $0 \le i < p$ such that
$s_{n+p} = \sum_{i=0}^{p-1} c_i s_{n+i}$ whenever $n \ge q$. This includes $p = 0$ with an
empty sum. The presentation produces all of $s$, not just its tail.

Source: derived here. -/
theorem isIntegerCFiniteSequence_iff_exists_presentation (s : ℕ → ℤ) :
    IsIntegerCFiniteSequence s ↔ ∃ P : IntegerLinearRecurrencePresentation, s = P.sequence := by
  constructor
  · rintro ⟨p, q, c, h⟩
    -- Pad the oldest coefficients with zeros, one extra to cover the case p = q = 0.
    let a := Fin.append (fun _ : Fin (q + 1) => (0 : ℤ)) c
    let P : IntegerLinearRecurrencePresentation :=
      ⟨q + 1 + p, by omega, fun i => a i.rev, fun i => s i⟩
    refine ⟨P, P.toLinearRecurrence.eq_mk_of_is_sol_of_eq_init' ?_ (fun _ => rfl)⟩
    intro n
    change s (n + (q + 1 + p)) = ∑ i : Fin (q + 1 + p), a i.rev.rev * s (n + (i : ℕ))
    rw [Fin.sum_univ_add]
    simpa [a, Nat.add_assoc] using h (n + (q + 1)) (by omega)
  · rintro ⟨P, rfl⟩
    exact isIntegerCFiniteSequence_of_isSolution _ _ (P.toLinearRecurrence.is_sol_mkSol P.init)

end MetaMathlibExt
