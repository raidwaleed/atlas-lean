/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Termination
public import CSLibExt.Computability.Decidability.TwoRegisterMinsky
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FinCases

/-!
# Simulation of many registers by two

A Minsky program with `k` registers is simulated by one with two registers. The contents
`c₁, …, c_k` of the registers are kept as the single number `p₁ ^ c₁ * ⋯ * p_k ^ c_k`, for the first
`k` primes, in the first register, and the second register is empty between two simulated steps.

## Main definitions

* `Cslib.Decidability.Minsky.config`: the configuration of a two-register program with a given
  label and given register contents.
* `Cslib.Decidability.Minsky.HaltsAt`, `Cslib.Decidability.Minsky.Halts`: the end of a run of a
  two-register program, and halting.
* `Cslib.Decidability.Minsky.RegisterProgram`, `Cslib.Decidability.Minsky.RegisterStep`: programs
  with `k` registers and their steps.
* `Cslib.Decidability.Minsky.primeCode`: the number that stands for the contents of `k` registers.

## Main results

* `Cslib.Decidability.Minsky.normal_step_iff`, `Cslib.Decidability.Minsky.HaltsAt.unique`: a
  two-register program stops exactly at the labels without an instruction, and its run from a given
  configuration has at most one end.
* `Cslib.Decidability.Minsky.primeCode_injective`: the code of the register contents determines
  them.
* `Cslib.Decidability.Minsky.exists_twoRegister_simulation`: every program with `k` registers is
  simulated step by step by a two-register program, whose runs end exactly at the codes of the ends
  of the simulated runs.

## Implementation notes

Two-register programs, their configurations and their steps are those of
`CSLibExt/Computability/Decidability/TwoRegisterMinsky.lean`. `RegisterProgram k` has the same
instructions on the registers below `k`, so `RegisterProgram 2` is `Program`.

Every instruction names the labels that it leads to. In a list of instructions, each of which goes
on to the next one unless it jumps, the next label is `s + 1`. The lists of
`CSLibExt/Computability/Decidability/CounterMachines.lean` jump only when a register is zero, so
with two registers they cannot jump while both are positive; the programs here can.

## References

* M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of
  Turing machines", *Annals of Mathematics* 74(3):437–455, 1961,
  [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: prime-exponent simulation of
  arbitrary counter machines by two-counter machines).
* M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ,
  1967 (Chapter 14, Theorem 14.1-1: universality of two-counter machines via $2^a 3^b 5^c$
  encoding).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Minsky

open Relation

/-! ### Halting of two-register programs -/

/-- **Configurations of a two-register program by their coordinates.** For
$s, m, n \in \mathbb{N}$, the configuration $\langle s, m, n\rangle$ has label $s$, holds $m$ in the
first register and $n$ in the second one.

Source: introduced here. -/
def config (s m n : ℕ) : Configuration :=
  ⟨⟨s, fun r ↦ if r = 0 then m else if r = 1 then n else 0⟩, fun r hr ↦ by
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega]⟩

/-- **The end of a run of a two-register program.** The run of a two-register program $P$ from a
configuration $a$ ends at a configuration $b$ if finitely many steps of $P$, possibly none, lead
from $a$ to $b$ and no step of $P$ leaves $b$.

Source: introduced here. -/
def HaltsAt (P : Program) (a b : Configuration) : Prop :=
  Reaches P a b ∧ Normal (Step P) b

/-- **Halting of a two-register program.** A two-register program $P$ halts from a configuration $a$
if its run from $a$ ends at some configuration $b$, that is, finitely many steps of $P$, possibly
none, lead from $a$ to $b$ and no step of $P$ leaves $b$.

Source: introduced here. -/
def Halts (P : Program) (a : Configuration) : Prop :=
  ∃ b, HaltsAt P a b

/-- **A two-register program stops at the labels without an instruction.** No step of a two-register
program $P$ leaves a configuration $a$ if and only if $P$ has no instruction at the label of $a$.

Source: introduced here. -/
theorem normal_step_iff {P : Program} {a : Configuration} :
    Normal (Step P) a ↔ ∀ x, (a.val.pc, x) ∉ P.val := by
  constructor
  · rintro h ⟨i, t⟩ hi
    have hv := P.property.1 _ hi
    have hz : ∀ {r : ℕ} (v : ℕ), r < 2 → ∀ j, 2 ≤ j → Function.update a.val.regs r v j = 0 :=
      fun {r} v hr j hj ↦ (Function.update_of_ne (by omega) _ _).trans (a.property j hj)
    cases i with
    | dec r => exact hv
    | inc r => exact h ⟨⟨⟨t, _⟩, hz _ hv⟩, Or.inl ⟨⟨r, hv⟩, t, hi, rfl, rfl⟩⟩
    | jz r t₀ =>
      by_cases h0 : a.val.regs r = 0
      · exact h ⟨⟨⟨t₀, a.val.regs⟩, a.property⟩, Or.inr ⟨⟨r, hv⟩, t, t₀, hi, by
          rw [ite_eq_left h0]; exact ⟨rfl, rfl⟩⟩⟩
      · exact h ⟨⟨⟨t, _⟩, hz _ hv⟩, Or.inr ⟨⟨r, hv⟩, t, t₀, hi, by
          rw [ite_eq_right h0]; exact ⟨rfl, rfl⟩⟩⟩
  · rintro h ⟨b, ⟨r, t, hb, -⟩ | ⟨r, t, t₀, hb, -⟩⟩ <;> exact h _ hb

/-! ### Programs with `k` registers -/

/-- **Minsky programs with $k$ registers.** A program with $k$ registers is a finite set of
instructions, with at most one instruction for each label $s \in \mathbb{N}$. An instruction acts on
one of the registers $0, \dots, k - 1$, and it has one of two forms. The increment $(s, r, t)$, in
Lean `(s, .inc r, t)`, adds $1$ to register $r$ and goes to the label $t$. The test
$(s, r, t_0, t)$, in Lean `(s, .jz r t₀, t)`, goes to $t_0$ if register $r$ is $0$, and otherwise
subtracts $1$ from it and goes to $t$. For $k = 2$ these are the two-register programs.

Source: introduced here, for the $k$-counter machines of M. L. Minsky, "Recursive unsolvability of
Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics*
74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290). -/
abbrev RegisterProgram (k : ℕ) :=
  {p : Finset (ℕ × CounterInstr × ℕ) //
    (∀ i ∈ p, match i.2.1 with
      | .inc r | .jz r _ => r < k
      | .dec _ => False) ∧
    ∀ i ∈ p, ∀ j ∈ p, i.1 = j.1 → i = j}

/-- **One step of a program with $k$ registers.** A configuration of a program $M$ with $k$
registers is a pair $\langle s, c\rangle$ of a label $s \in \mathbb{N}$ and the register contents
$c \in \mathbb{N}^k$. If $M$ has an increment of register $r$ at $s$, with next label $t$, then
$\langle s, c\rangle$ steps to $\langle t, c'\rangle$, where $c'$ is $c$ with $1$ added to $c_r$. If
$M$ has a test of register $r$ at $s$, with labels $t_0$ and $t$, then $\langle s, c\rangle$ steps
to $\langle t_0, c\rangle$ if $c_r = 0$, and otherwise to $\langle t, c'\rangle$, where $c'$ is $c$
with $1$ subtracted from $c_r$. There is no step from a label without an instruction.

Source: introduced here, for the $k$-counter machines of M. L. Minsky, "Recursive unsolvability of
Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics*
74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290). -/
def RegisterStep {k : ℕ} (M : RegisterProgram k) (a b : ℕ × (Fin k → ℕ)) : Prop :=
  (∃ (r : Fin k) (t : ℕ), (a.1, .inc r.val, t) ∈ M.val ∧
    b = (t, Function.update a.2 r (a.2 r + 1))) ∨
  (∃ (r : Fin k) (t t₀ : ℕ), (a.1, .jz r.val t₀, t) ∈ M.val ∧
    b = if a.2 r = 0 then (t₀, a.2) else (t, Function.update a.2 r (a.2 r - 1)))

/-- **Prime-exponent code of register contents.** The code of
$c = (c_1, \dots, c_k) \in \mathbb{N}^k$ is $p_1^{c_1} \cdots p_k^{c_k}$, where
$p_1 < \dots < p_k$ are the first $k$ prime numbers. For $k = 0$ it is $1$.

Source: introduced here, for the prime-exponent encoding of M. L. Minsky, "Recursive unsolvability
of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics*
74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290). -/
noncomputable def primeCode {k : ℕ} (c : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, Nat.nth Nat.Prime i ^ c i

namespace Internal

-- If `e` turns every step of `r` into a nonempty run of the deterministic relation `s`, and points
-- without a step into points without a step, then the runs of `s` from `e a` end exactly at the
-- images of the ends of the runs of `r` from `a`.
theorem ends_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hs : Relator.RightUnique s) {e : α → β} (h₁ : ∀ a b, r a b → TransGen s (e a) (e b))
    (h₂ : ∀ a, Normal r a → Normal s (e a)) {a : α} {c : β} :
    ReflTransGen s (e a) c ∧ Normal s c ↔ ∃ b, (ReflTransGen r a b ∧ Normal r b) ∧ c = e b := by
  constructor
  · rintro ⟨h, hc⟩
    suffices ∀ x, ReflTransGen s x c → ∀ a, ReflTransGen s x (e a) →
        ∃ b, (ReflTransGen r a b ∧ Normal r b) ∧ c = e b from this _ h a .refl
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl =>
      intro a ha
      obtain rfl := hc.reflTransGen_eq ha
      refine ⟨a, ⟨.refl, fun ⟨b, hb⟩ ↦ ?_⟩, rfl⟩
      obtain ⟨d, hd, -⟩ := TransGen.head'_iff.1 (h₁ a b hb)
      exact hc ⟨d, hd⟩
    | @head x y hxy _ ih =>
      intro a ha
      rcases ReflTransGen.cases_head ha with rfl | ⟨z, hz, hza⟩
      · by_cases hn : Normal r a
        · exact absurd ⟨y, hxy⟩ (h₂ a hn)
        · obtain ⟨b, hb⟩ := not_not.1 hn
          obtain ⟨z, hz, hzb⟩ := TransGen.head'_iff.1 (h₁ a b hb)
          obtain rfl := hs hxy hz
          obtain ⟨d, ⟨hd, hd'⟩, hcd⟩ := ih b hzb
          exact ⟨d, ⟨.head hb hd, hd'⟩, hcd⟩
      · obtain rfl := hs hxy hz
        exact ih a hza
  · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
    exact ⟨hb.lift' e fun a b h ↦ (h₁ a b h).to_reflTransGen, h₂ b hb'⟩

theorem ends_unique {α : Type*} {r : α → α → Prop} (hr : Relator.RightUnique r) {a b c : α}
    (hb : ReflTransGen r a b ∧ Normal r b) (hc : ReflTransGen r a c ∧ Normal r c) : b = c := by
  rcases ReflTransGen.total_of_right_unique hr hb.1 hc.1 with h | h
  · exact hb.2.reflTransGen_eq h
  · exact (hc.2.reflTransGen_eq h).symm

-- A function on labels with finite support gives a program with these instructions.
theorem exists_registerProgram {k : ℕ} {f : ℕ → Option (CounterInstr × ℕ)}
    (hf : {s | f s ≠ none}.Finite) (hk : ∀ s x, f s = some x → match x.1 with
      | .inc r | .jz r _ => r < k
      | .dec _ => False) :
    ∃ M : RegisterProgram k, ∀ s x, (s, x) ∈ M.val ↔ f s = some x := by
  have hfin : {x : ℕ × CounterInstr × ℕ | f x.1 = some x.2}.Finite :=
    .of_finite_image (f := Prod.fst) (hf.subset <| by
      rintro _ ⟨x, hx, rfl⟩
      exact fun h ↦ Option.some_ne_none x.2 (hx.symm.trans h)) fun x hx y hy h ↦
        Prod.ext h (Option.some.inj (hx.symm.trans ((congrArg f h).trans hy)))
  refine ⟨⟨hfin.toFinset, fun x hx ↦ hk _ _ (hfin.mem_toFinset.1 hx), fun x hx y hy h ↦ ?_⟩,
    fun s x ↦ hfin.mem_toFinset⟩
  exact Prod.ext h (Option.some.inj ((hfin.mem_toFinset.1 hx).symm.trans
    ((congrArg f h).trans (hfin.mem_toFinset.1 hy))))

theorem rightUnique_step (P : Program) : Relator.RightUnique (Step P) := by
  intro a b c hb hc
  have key : ∀ {i j : CounterInstr} {t u : ℕ}, (a.val.pc, i, t) ∈ P.val →
      (a.val.pc, j, u) ∈ P.val → i = j ∧ t = u := fun hi hj ↦ by
    simpa using P.property.2 _ hi _ hj rfl
  have ext : ∀ {b c : Configuration}, b.val.pc = c.val.pc → b.val.regs = c.val.regs → b = c :=
    fun {b c} h₁ h₂ ↦ by
      obtain ⟨⟨_, _⟩, _⟩ := b
      obtain ⟨⟨_, _⟩, _⟩ := c
      cases h₁
      cases h₂
      rfl
  rcases hb with ⟨r, t, hb, hb₁, hb₂⟩ | ⟨r, t, t₀, hb, hb₁⟩ <;>
    rcases hc with ⟨r', t', hc, hc₁, hc₂⟩ | ⟨r', t', t₀', hc, hc₁⟩ <;>
    obtain ⟨h, rfl⟩ := key hb hc
  · cases Fin.ext (CounterInstr.inc.inj h)
    exact ext (hb₁.trans hc₁.symm) (hb₂.trans hc₂.symm)
  · cases h
  · cases h
  · obtain ⟨h', rfl⟩ := CounterInstr.jz.inj h
    cases Fin.ext h'
    split_ifs at hb₁ hc₁
    · exact ext (hb₁.1.trans hc₁.1.symm) (hb₁.2.trans hc₁.2.symm)
    · exact ext (hb₁.1.trans hc₁.1.symm) (hb₁.2.trans hc₁.2.symm)

-- A configuration has no step exactly when its label has no instruction.
theorem normal_registerStep_iff {k : ℕ} {M : RegisterProgram k} {a : ℕ × (Fin k → ℕ)} :
    Normal (RegisterStep M) a ↔ ∀ x, (a.1, x) ∉ M.val := by
  constructor
  · rintro h ⟨i, t⟩ hi
    have hv := M.property.1 _ hi
    cases i with
    | inc r => exact h ⟨_, Or.inl ⟨⟨r, hv⟩, t, hi, rfl⟩⟩
    | dec r => exact hv
    | jz r t₀ => exact h ⟨_, Or.inr ⟨⟨r, hv⟩, t, t₀, hi, rfl⟩⟩
  · rintro h ⟨b, ⟨r, t, hb, -⟩ | ⟨r, t, t₀, hb, -⟩⟩ <;> exact h _ hb

end Internal

open Internal

/-- **The end of a run is unique.** If the run of a two-register program $P$ from a configuration
$a$ ends at $b$ and at $c$, then $b = c$.

Source: introduced here. -/
theorem HaltsAt.unique {P : Program} {a b c : Configuration} (hb : HaltsAt P a b)
    (hc : HaltsAt P a c) : b = c :=
  ends_unique (rightUnique_step P) hb hc

/-! ### Loops of two-register programs -/

section Loops

variable {P : Program}

-- Register `a` holds `x` and the other one holds `y`.
private def cfg (s : ℕ) (a : Fin 2) (x y : ℕ) : Configuration :=
  if a = 0 then config s x y else config s y x

private theorem step_inc {s t : ℕ} {a : Fin 2} (h : (s, .inc (1 - a).val, t) ∈ P.val) (x y : ℕ) :
    Step P (cfg s a x y) (cfg t a x (y + 1)) := by
  refine Or.inl ⟨1 - a, t, ?_, ?_, ?_⟩
  · fin_cases a <;> exact h
  · fin_cases a <;> rfl
  · fin_cases a <;> funext r <;> by_cases h₀ : r = 0 <;> by_cases h₁ : r = 1 <;>
      simp_all [cfg, config]

private theorem step_zero {s t t₀ : ℕ} {a : Fin 2} (h : (s, .jz a.val t₀, t) ∈ P.val) (y : ℕ) :
    Step P (cfg s a 0 y) (cfg t₀ a 0 y) := by
  refine Or.inr ⟨a, t, t₀, ?_, ?_⟩
  · fin_cases a <;> exact h
  · fin_cases a <;> simp [cfg, config]

private theorem step_pos {s t t₀ : ℕ} {a : Fin 2} (h : (s, .jz a.val t₀, t) ∈ P.val) (x y : ℕ) :
    Step P (cfg s a (x + 1) y) (cfg t a x y) := by
  refine Or.inr ⟨a, t, t₀, ?_, ?_⟩
  · fin_cases a <;> exact h
  · rw [ite_eq_right (by fin_cases a <;> exact Nat.succ_ne_zero x)]
    refine ⟨by fin_cases a <;> rfl, ?_⟩
    fin_cases a <;> funext r <;> by_cases h₀ : r = 0 <;> by_cases h₁ : r = 1 <;>
      simp_all [cfg, config]

-- The loop at the labels `l 0, …, l c`: at `l 0` test register `a` and leave for `e` when it is
-- zero, else decrement it and go through `l c, …, l 1`, which increment the other register.
private structure IsLoop (P : Program) (l : ℕ → ℕ) (a : Fin 2) (e c : ℕ) : Prop where
  head : (l 0, .jz a.val e, l c) ∈ P.val
  body : ∀ j < c, (l (j + 1), .inc (1 - a).val, l j) ∈ P.val

private theorem IsLoop.reaches_body {l : ℕ → ℕ} {a : Fin 2} {e c : ℕ} (h : IsLoop P l a e c) :
    ∀ j ≤ c, ∀ x y, ReflTransGen (Step P) (cfg (l j) a x y) (cfg (l 0) a x (y + j))
  | 0, _, _, _ => .refl
  | j + 1, hj, x, y => by
    have h' := h.reaches_body j (by omega) x (y + 1)
    rw [Nat.add_right_comm, Nat.add_assoc] at h'
    exact .head (step_inc (h.body j (by omega)) x y) h'

private theorem IsLoop.reaches {l : ℕ → ℕ} {a : Fin 2} {e c : ℕ} (h : IsLoop P l a e c) :
    ∀ x y, TransGen (Step P) (cfg (l 0) a x y) (cfg e a 0 (y + c * x))
  | 0, y => .single (by simpa using step_zero h.head y)
  | x + 1, y => by
    have h' := h.reaches x (y + c)
    rw [Nat.add_assoc, Nat.add_comm c, ← Nat.mul_succ] at h'
    exact .head (step_pos h.head x y) (.trans_right (h.reaches_body c le_rfl x y) h')

-- The division at the labels `l 0, …, l c`: decrement register `0` at `l 0, …, l (c - 1)`, then
-- increment register `1` at `l c` and start again; leave from `l i` for `e i` when register `0` is
-- zero.
private structure IsDiv (P : Program) (l e : ℕ → ℕ) (c : ℕ) : Prop where
  test : ∀ i < c, (l i, .jz 0 (e i), l (i + 1)) ∈ P.val
  next : (l c, .inc 1, l 0) ∈ P.val

private theorem IsDiv.reaches_test {l e : ℕ → ℕ} {c : ℕ} (h : IsDiv P l e c) :
    ∀ i ≤ c, ∀ x y, ReflTransGen (Step P) (config (l 0) (x + i) y) (config (l i) x y)
  | 0, _, _, _ => .refl
  | i + 1, hi, x, y => by
    have h' := h.reaches_test i (by omega) (x + 1) y
    rw [Nat.add_right_comm, Nat.add_assoc] at h'
    exact h'.tail (step_pos (a := 0) (h.test i (by omega)) x y)

private theorem IsDiv.reaches {l e : ℕ → ℕ} {c : ℕ} (h : IsDiv P l e c) {i : ℕ} (hi : i < c) :
    ∀ q y, TransGen (Step P) (config (l 0) (q * c + i) y) (config (e i) 0 (y + q))
  | 0, y => by
    have h' := h.reaches_test i hi.le 0 y
    rw [Nat.zero_mul]
    exact .tail' h' (step_zero (a := 0) (h.test i hi) y)
  | q + 1, y => by
    have h' := h.reaches_test c le_rfl (q * c + i) y
    have h'' := h.reaches hi q (y + 1)
    rw [Nat.add_right_comm, Nat.add_assoc] at h''
    rw [Nat.succ_mul, Nat.add_right_comm]
    exact .trans_right h' (.head (step_inc (a := 0) h.next (q * c + i) y) h'')

end Loops

/-! ### Prime-exponent codes -/

section PrimeCode

variable {k : ℕ}

private theorem prime_nth (r : ℕ) : (Nat.nth Nat.Prime r).Prime := Nat.prime_nth_prime r

private theorem nth_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

/-- **The code determines the register contents.** Let $p_1 < \dots < p_k$ be the first $k$ prime
numbers. If $c, d \in \mathbb{N}^k$ satisfy
$p_1^{c_1} \cdots p_k^{c_k} = p_1^{d_1} \cdots p_k^{d_k}$, then $c = d$.

Source: introduced here. -/
theorem primeCode_injective : Function.Injective (primeCode (k := k)) := by
  have h : ∀ (c : Fin k → ℕ) (r : Fin k),
      (primeCode c).factorization (Nat.nth Nat.Prime r) = c r := by
    intro c r
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin k)), Nat.nth Nat.Prime i ^ c i ≠ 0 :=
      fun i _ ↦ pow_ne_zero _ (prime_nth i).ne_zero
    rw [primeCode, Nat.factorization_prod h0, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
    · simp
    · intro i _ hi
      rw [(prime_nth i).factorization_pow, Finsupp.single_eq_of_ne]
      exact fun h ↦ hi (Fin.ext (nth_injective h.symm))
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  exact fun c d hcd ↦ funext fun r ↦ by rw [← h c, hcd, h d]

private theorem primeCode_inc (c : Fin k → ℕ) (r : Fin k) :
    primeCode (Function.update c r (c r + 1)) = Nat.nth Nat.Prime r * primeCode c := by
  have h := Finset.mem_univ r
  unfold primeCode
  rw [← Finset.mul_prod_erase _ _ h, ← Finset.mul_prod_erase _ _ h, Function.update_self,
    pow_succ', mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem primeCode_dec {c : Fin k → ℕ} {r : Fin k} (h : c r ≠ 0) :
    primeCode c = Nat.nth Nat.Prime r * primeCode (Function.update c r (c r - 1)) := by
  rw [← primeCode_inc, Function.update_self, Function.update_idem, Nat.sub_add_cancel (by omega),
    Function.update_eq_self]

private theorem not_dvd_primeCode {c : Fin k → ℕ} {r : Fin k} (h : c r = 0) :
    ¬Nat.nth Nat.Prime r ∣ primeCode c := by
  intro hd
  obtain ⟨i, -, hi⟩ := (prime_nth r).prime.exists_mem_finset_dvd hd
  have hri := Fin.ext <| nth_injective <| (Nat.prime_dvd_prime_iff_eq (prime_nth r)
    (prime_nth i)).1 ((prime_nth r).dvd_of_dvd_pow hi)
  subst hri
  rw [h, pow_zero, Nat.dvd_one] at hi
  exact (prime_nth r).ne_one hi

end PrimeCode

/-! ### The simulating program

The simulating program has a block of labels `Nat.pair s (Nat.pair i j)` for each label `s` of the
given program, and enters it at the first of them. -/

section Simulation

-- The label with number `j` in part `i` of the block of the label `s`.
private def lab (s i j : ℕ) : ℕ := Nat.pair s (Nat.pair i j)

-- The instructions of an `IsLoop`.
private def loopCode (a : ℕ) (l : ℕ → ℕ) (e c : ℕ) : ℕ → Option (CounterInstr × ℕ)
  | 0 => some (.jz a e, l c)
  | j + 1 => if j < c then some (.inc (1 - a), l j) else none

-- The instructions of an `IsDiv`.
private def divCode (l e : ℕ → ℕ) (c j : ℕ) : Option (CounterInstr × ℕ) :=
  if j < c then some (.jz 0 (e j), l (j + 1)) else if j = c then some (.inc 1, l 0) else none

-- The block of an instruction at the label `s`, with `p` the prime of its register. An increment
-- moves `p` times register `0` to register `1` and moves that back. A test divides register `0` by
-- `p` into register `1`. It moves the quotient back if there is no remainder, and otherwise
-- restores register `0` from the quotient and the remainder.
private noncomputable def block (s : ℕ) : CounterInstr × ℕ → ℕ → ℕ → Option (CounterInstr × ℕ)
  | (.inc r, _), 0 => loopCode 0 (lab s 0) (lab s 1 0) (Nat.nth Nat.Prime r)
  | (.inc _, t), 1 => loopCode 1 (lab s 1) (lab t 0 0) 1
  | (.jz r _, _), 0 =>
      divCode (lab s 0) (fun i ↦ if i = 0 then lab s 2 0 else lab s 1 i) (Nat.nth Nat.Prime r)
  | (.jz r t₀, _), 1 => loopCode 1 (lab s 1) (lab t₀ 0 0) (Nat.nth Nat.Prime r)
  | (.jz _ _, t), 2 => loopCode 1 (lab s 2) (lab t 0 0) 1
  | _, _ => fun _ ↦ none

private theorem loopCode_valid {a : ℕ} {l : ℕ → ℕ} {e c j : ℕ} {x : CounterInstr × ℕ} (ha : a < 2)
    (h : loopCode a l e c j = some x) : match x.1 with
      | .inc r | .jz r _ => r < 2
      | .dec _ => False := by
  cases j <;> simp only [loopCode, Option.ite_none_right_eq_some, Option.some.injEq] at h
  · subst h
    exact ha
  · obtain ⟨-, rfl⟩ := h
    exact Nat.lt_of_le_of_lt (Nat.sub_le 1 a) Nat.one_lt_two

private theorem block_valid {s : ℕ} {x y : CounterInstr × ℕ} {i j : ℕ}
    (h : block s x i j = some y) : match y.1 with
      | .inc r | .jz r _ => r < 2
      | .dec _ => False := by
  unfold block at h
  split at h
  · exact loopCode_valid Nat.zero_lt_two h
  · exact loopCode_valid Nat.one_lt_two h
  · unfold divCode at h
    split_ifs at h <;> cases h <;> dsimp only <;> decide
  · exact loopCode_valid Nat.one_lt_two h
  · exact loopCode_valid Nat.one_lt_two h
  · cases h

private theorem loopCode_bound {a : ℕ} {l : ℕ → ℕ} {e c j : ℕ} (h : loopCode a l e c j ≠ none) :
    j ≤ c := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact not_lt.1 fun hc ↦ h (ite_eq_right (by omega))

private theorem finite_block (s : ℕ) (x : CounterInstr × ℕ) :
    {q : ℕ × ℕ | block s x q.1 q.2 ≠ none}.Finite := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ i j, block s x i j ≠ none → i ≤ 2 ∧ j ≤ Nat.nth Nat.Prime r := by
    refine ⟨match x.1 with | .inc r | .dec r | .jz r _ => r, fun i j h ↦ ?_⟩
    unfold block at h
    split at h
    · exact ⟨by omega, loopCode_bound h⟩
    · exact ⟨by omega, (loopCode_bound h).trans (prime_nth _).one_lt.le⟩
    · refine ⟨by omega, not_lt.1 fun hj ↦ h ?_⟩
      rw [divCode, ite_eq_right (Nat.lt_asymm hj), ite_eq_right (Nat.ne_of_gt hj)]
    · exact ⟨by omega, loopCode_bound h⟩
    · exact ⟨by omega, (loopCode_bound h).trans (prime_nth _).one_lt.le⟩
    · exact absurd rfl h
  exact ((Set.finite_Iic 2).prod (Set.finite_Iic (Nat.nth Nat.Prime r))).subset
    fun q hq ↦ hr q.1 q.2 hq

variable {k : ℕ} {M : RegisterProgram k}

-- `P` has a block for every instruction of `M` and no other instructions.
private def Simulates (P : Program) (M : RegisterProgram k) : Prop :=
  ∀ l y, (l, y) ∈ P.val ↔ ∃ x, (l.unpair.1, x) ∈ M.val ∧
    block l.unpair.1 x l.unpair.2.unpair.1 l.unpair.2.unpair.2 = some y

private theorem exists_simulates (M : RegisterProgram k) : ∃ P : Program, Simulates P M := by
  classical
  let f (l : ℕ) : Option (CounterInstr × ℕ) := if h : ∃ x, (l.unpair.1, x) ∈ M.val then
    block l.unpair.1 h.choose l.unpair.2.unpair.1 l.unpair.2.unpair.2 else none
  have hf (l y) : f l = some y ↔ ∃ x, (l.unpair.1, x) ∈ M.val ∧
      block l.unpair.1 x l.unpair.2.unpair.1 l.unpair.2.unpair.2 = some y := by
    simp only [f]
    split_ifs with h
    · refine ⟨fun e ↦ ⟨_, h.choose_spec, e⟩, fun ⟨x, hx, e⟩ ↦ ?_⟩
      rwa [show h.choose = x from congrArg Prod.snd (M.property.2 _ h.choose_spec _ hx rfl)]
    · exact ⟨fun e ↦ (nomatch e), fun ⟨x, hx, _⟩ ↦ absurd ⟨x, hx⟩ h⟩
  have hfin : {l | f l ≠ none}.Finite := by
    refine (M.val.finite_toSet.biUnion (t := fun y ↦ (fun q : ℕ × ℕ ↦ lab y.1 q.1 q.2) ''
      {q : ℕ × ℕ | block y.1 y.2 q.1 q.2 ≠ none}) fun y _ ↦
        (finite_block y.1 y.2).image _).subset fun l hl ↦ ?_
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hl
    obtain ⟨x, hx, h⟩ := (hf l y).1 hy
    exact Set.mem_biUnion (x := (l.unpair.1, x)) hx
      ⟨l.unpair.2.unpair, fun h' ↦ Option.some_ne_none y (h.symm.trans h'), by simp [lab]⟩
  obtain ⟨P, hP⟩ := exists_registerProgram (k := 2) hfin fun l y h ↦ by
    obtain ⟨x, -, h⟩ := (hf l y).1 h
    exact block_valid h
  exact ⟨P, fun l y ↦ (hP l y).trans (hf l y)⟩

variable {P : Program}

private theorem Simulates.mem (hP : Simulates P M) {s i j : ℕ} {x y : CounterInstr × ℕ}
    (h : (s, x) ∈ M.val) (hy : block s x i j = some y) : (lab s i j, y) ∈ P.val :=
  (hP _ _).2 (by simpa [lab] using ⟨x.1, x.2, h, hy⟩)

private theorem Simulates.isLoop (hP : Simulates P M) {s i : ℕ} {x : CounterInstr × ℕ}
    (h : (s, x) ∈ M.val) {a : Fin 2} {e c : ℕ}
    (hx : ∀ j, block s x i j = loopCode a.val (lab s i) e c j) : IsLoop P (lab s i) a e c where
  head := hP.mem h (hx 0)
  body j hj := hP.mem h <| by
    rw [hx (j + 1), loopCode, ite_eq_left hj]
    fin_cases a <;> rfl

private theorem Simulates.isDiv (hP : Simulates P M) {s i : ℕ} {x : CounterInstr × ℕ}
    (h : (s, x) ∈ M.val) {e : ℕ → ℕ} {c : ℕ}
    (hx : ∀ j, block s x i j = divCode (lab s i) e c j) : IsDiv P (lab s i) e c where
  test j hj := hP.mem h (by rw [hx j, divCode, ite_eq_left hj])
  next := hP.mem h (by rw [hx c, divCode, ite_eq_right (lt_irrefl c), ite_eq_left rfl])

-- The configuration of the simulating program that stands for `a`.
private noncomputable def rep (a : ℕ × (Fin k → ℕ)) : Configuration :=
  config (lab a.1 0 0) (primeCode a.2) 0

private theorem Simulates.reaches (hP : Simulates P M) {a b : ℕ × (Fin k → ℕ)}
    (h : RegisterStep M a b) : TransGen (Step P) (rep a) (rep b) := by
  obtain ⟨s, c⟩ := a
  rcases h with ⟨r, t, hr, rfl⟩ | ⟨r, t, t₀, hr, rfl⟩
  · have h₀ : IsLoop P (lab s 0) 0 (lab s 1 0) _ := hP.isLoop hr fun _ ↦ rfl
    have h₁ : IsLoop P (lab s 1) 1 (lab t 0 0) _ := hP.isLoop hr fun _ ↦ rfl
    have h := (h₀.reaches (primeCode c) 0).trans (h₁.reaches _ 0)
    rw [Nat.zero_add, Nat.zero_add, Nat.one_mul, ← primeCode_inc] at h
    exact h
  · have h₀ : IsDiv P (lab s 0) _ _ := hP.isDiv hr fun _ ↦ rfl
    have h₁ : IsLoop P (lab s 1) 1 (lab t₀ 0 0) _ := hP.isLoop hr fun _ ↦ rfl
    have h₂ : IsLoop P (lab s 2) 1 (lab t 0 0) _ := hP.isLoop hr fun _ ↦ rfl
    by_cases hc : c r = 0
    · have hlt := Nat.mod_lt (primeCode c) (prime_nth r).pos
      have h := h₀.reaches hlt (primeCode c / Nat.nth Nat.Prime r) 0
      rw [ite_eq_right fun h ↦ not_dvd_primeCode hc (Nat.dvd_of_mod_eq_zero h), Nat.div_add_mod',
        Nat.zero_add] at h
      have h := (h.trans_left (h₁.reaches_body _ hlt.le _ 0)).trans (h₁.reaches _ _)
      rw [Nat.zero_add, Nat.mod_add_div] at h
      rwa [ite_eq_left (show (s, c).2 r = 0 from hc)]
    · have h := (h₀.reaches (prime_nth r).pos
        (primeCode (Function.update c r (c r - 1))) 0).trans (h₂.reaches _ 0)
      rw [Nat.add_zero, Nat.mul_comm, ← primeCode_dec hc, Nat.zero_add, Nat.zero_add,
        Nat.one_mul] at h
      rwa [ite_eq_right (show ¬(s, c).2 r = 0 from hc)]

private theorem Simulates.normal (hP : Simulates P M) {a : ℕ × (Fin k → ℕ)}
    (h : Normal (RegisterStep M) a) : Normal (Step P) (rep a) := by
  refine normal_step_iff.2 fun y hy ↦ ?_
  obtain ⟨x, hx, -⟩ := (hP _ _).1 hy
  simp only [rep, config, lab, Nat.unpair_pair] at hx
  exact normal_registerStep_iff.1 h x hx

end Simulation

/-- **Minsky's prime-exponent simulation of $k$ registers by two.** Let $M$ be a program with $k$
registers, and let $p_1 < \dots < p_k$ be the first $k$ prime numbers. For
$c = (c_1, \dots, c_k) \in \mathbb{N}^k$ write $N(c) = p_1^{c_1} \cdots p_k^{c_k}$. There are a
two-register program $P$ and an injective map $\sigma$ of labels, with $\sigma(0) = 0$, such that
for every label $s$ and all register contents $c \in \mathbb{N}^k$ the following hold.

1. If $M$ steps from $\langle s, c\rangle$ to $\langle s', c'\rangle$, then a run of $P$ of at least
   one step leads from $\langle \sigma(s), N(c), 0\rangle$ to
   $\langle \sigma(s'), N(c'), 0\rangle$.
2. The run of $P$ from $\langle \sigma(s), N(c), 0\rangle$ ends at a configuration $d$ if and only
   if $d = \langle \sigma(s'), N(c'), 0\rangle$ for some $\langle s', c'\rangle$ at which the run of
   $M$ from $\langle s, c\rangle$ ends. A run ends at a configuration that it reaches and that has
   no step.

Source: M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory
of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961,
[doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: prime-exponent simulation of
arbitrary counter machines by two-counter machines); M. L. Minsky, *Computation: Finite and Infinite
Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967 (Chapter 14, Theorem 14.1-1: universality of
two-counter machines via $2^a 3^b 5^c$ encoding); formalized here. -/
theorem exists_twoRegister_simulation {k : ℕ} (M : RegisterProgram k) :
    ∃ (P : Program) (σ : ℕ → ℕ), σ 0 = 0 ∧ Function.Injective σ ∧ ∀ (s : ℕ) (c : Fin k → ℕ),
      (∀ s' c', RegisterStep M (s, c) (s', c') → TransGen (Step P)
        (config (σ s) (primeCode c) 0) (config (σ s') (primeCode c') 0)) ∧
      ∀ d, HaltsAt P (config (σ s) (primeCode c) 0) d ↔ ∃ s' c',
        (ReflTransGen (RegisterStep M) (s, c) (s', c') ∧ Normal (RegisterStep M) (s', c')) ∧
          d = config (σ s') (primeCode c') 0 := by
  obtain ⟨P, hP⟩ := exists_simulates M
  refine ⟨P, fun s ↦ lab s 0 0, rfl, fun s t h ↦ (Nat.pair_eq_pair.1 h).1, fun s c ↦
    ⟨fun s' c' ↦ hP.reaches, fun d ↦ ?_⟩⟩
  exact (ends_iff (r := RegisterStep M) (rightUnique_step P) (fun _ _ ↦ hP.reaches)
    (fun _ ↦ hP.normal) (a := (s, c)) (c := d)).trans Prod.exists

end Cslib.Decidability.Minsky
