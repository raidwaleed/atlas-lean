/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler
import CSLibExt.Computability.Machines.Turing.MultiTape.StackLoopSpace
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial space from iterated polynomial-time steps

A decision problem is in `PSPACE` when it is decided by applying a polynomial-time step again and
again to a state of polynomial size, however often (`mem_PSPACE_of_iterate`). Algorithms in
polynomial space can thus be written as step maps on encoded data, without a Turing machine.

Source: derived here.
-/

namespace Cslib.Complexity.Classes

open _root_.Turing Function
open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Recursive MetaMathlibExt.TM2Composition
open Cslib.Turing.MultiTapeTM Cslib.Turing.MultiTapeTM.BinaryStackCompiler
open Cslib.Turing.MultiTapeTM.StackLoop
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

set_option autoImplicit false

/-! ### Machines with a polynomial space bound -/

private theorem eval_le_affine (p : Polynomial ℕ) :
    ∃ d a b, ∀ n, p.eval n ≤ a * n ^ d + b := by
  induction p using Polynomial.induction_on' with
  | monomial d a => exact ⟨d, a, 0, fun n => by simp⟩
  | add p q hp hq =>
    obtain ⟨i, a, b, h⟩ := hp
    obtain ⟨j, c, e, h'⟩ := hq
    refine ⟨max i j, a + c, b + e + a + c, fun n => ?_⟩
    have key : ∀ l ≤ max i j, n ^ l ≤ n ^ max i j + 1 := fun l hl => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases l with _ | l <;> simp
      · exact (Nat.pow_le_pow_right hn hl).trans (Nat.le_succ _)
    have h₁ := Nat.mul_le_mul_left a (key i (le_max_left i j))
    have h₂ := Nat.mul_le_mul_left c (key j (le_max_right i j))
    have h₃ := h n
    have h₄ := h' n
    rw [Polynomial.eval_add]
    nlinarith

/-- **Decision within a polynomial space bound.** Let $L$ be a decision problem, let $M$ be a
deterministic multi-tape Turing machine over the Boolean alphabet with finitely many states and let
$p$ be a polynomial with natural-number coefficients. If $M$ halts on every bitstring $x$ with
output the one-bit string $L(x)$ and visits at most $p(|x|)$ work-tape cells, summed over the work
tapes, then $L$ is in $\mathrm{PSPACE}$. -/
public theorem mem_PSPACE_of_computes {L : DecisionProblem} {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) (p : Polynomial ℕ)
    (h : ∀ x, ∃ t, tm.ComputesInTimeAndSpace x [L x] t (p.eval x.length)) : L ∈ PSPACE := by
  obtain ⟨d, a, b, hp⟩ := eval_le_affine p
  choose runtime hr using h
  let time (n : ℕ) := Finset.univ.sup fun v : Fin n → Bool => runtime (List.ofFn v)
  refine Set.mem_iUnion.mpr ⟨d, mem_DSPACE_iff.mpr ⟨a, b, k, State, inferInstance, tm, ?_,
    fun w => (hr w).2.2.mono (hp _), time, fun w => (hr w).2.1.mono ?_⟩⟩
  · intro w
    have he : MultiTapeTM.indicator (langOf L) w = L w := by
      cases h : L w <;> simp [MultiTapeTM.indicator, langOf, h]
    rw [he]
    exact (hr w).1
  · simpa only [List.ofFn_get] using (Finset.le_sup (s := Finset.univ)
      (f := fun v : Fin w.length → Bool => runtime (List.ofFn v)) (Finset.mem_univ w.get))

/-! ### Binary stack machines of polynomial-time maps -/

private theorem pack_halt (tm : FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool)
    (hne : tm.k₁ ≠ tm.k₀) (y : List Bool) :
    pack tm (stackCode tm ein eout) (haltList tm (y.map eout.symm)).stk =
      update (fun _ => []) tm.k₁ y := by
  funext k
  by_cases h : k = tm.k₁
  · subst k
    simp [pack, stackCode, haltList, bitCode, hne, List.flatMap_map]
  · simp [pack, haltList, h]

private theorem exists_stack_machine {G : List Bool → List Bool} (hG : IsPolyTime G) :
    ∃ (K Λ : Type) (_ : DecidableEq K) (_ : Finite K) (_ : Finite Λ)
      (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool) (main : Λ) (k₀ k₁ : K) (T : Polynomial ℕ),
      ∀ y, RunLe P (T.eval y.length) ⟨some main, false, update (fun _ => []) k₀ y⟩
        ⟨none, false, update (fun _ => []) k₁ (G y)⟩ := by
  obtain ⟨mf⟩ := Cslib.Complexity.Preimage.raw_computable hG
  let m := compComputable (idComputableInPolyTime (fun x : List Bool => x)) mf
  have hne : m.tm.k₁ ≠ m.tm.k₀ := by intro h; cases h
  let C := stackCode m.tm m.inputAlphabet m.outputAlphabet
  have _ : Finite m.tm.K := @Finite.of_fintype _ m.tm.kFin
  have _ : Finite m.tm.Λ := @Finite.of_fintype _ m.tm.ΛFin
  have _ : Finite m.tm.σ := @Finite.of_fintype _ m.tm.σFin
  refine ⟨m.tm.K, m.tm.Λ × m.tm.σ, inferInstance, inferInstance, inferInstance,
    binProgram m.tm C, (m.tm.main, m.tm.initialState), m.tm.k₀, m.tm.k₁, m.time, fun y => ?_⟩
  let h := m.outputsFun y
  have hr : Run m.tm.m h.steps (initList m.tm (y.map m.inputAlphabet.symm))
      (haltList m.tm ((G y).map m.outputAlphabet.symm)) := h.evals_in_steps
  have hb := binRun m.tm C (fun _ _ hx => stackCode_ok m.tm m.inputAlphabet m.outputAlphabet hx)
    (relevant_initList m.tm _) hr
  refine ⟨h.steps, h.steps_le_m, ?_⟩
  have h₁ := pack_start m.tm m.inputAlphabet m.outputAlphabet y
  have h₂ := pack_halt m.tm m.inputAlphabet m.outputAlphabet hne (G y)
  simp only [packCfg, C, h₁, h₂] at hb
  exact hb

/-! ### Iteration -/

/-- **Iterated polynomial-time steps within polynomial size decide `PSPACE` problems.** Let $L$ be a
decision problem and $\sigma$ a type of states with a canonical bitstring encoding $e$. Suppose that
an initial-state map $s_0$ from bitstrings to $\sigma$, a step map $f : \sigma \to \sigma$ and two
tests $\mathrm{done}$ and $\mathrm{out}$ on $\sigma$ are raw polynomial-time, and that there is a
polynomial $p$ such that for every bitstring $x$ there is a number $m$ of steps for which
$f^m(s_0(x))$ is the first state in the sequence $s_0(x), f(s_0(x)), f^2(s_0(x)), \dots$ that passes
$\mathrm{done}$, all states up to it have encodings of length at most $p(|x|)$, and
$\mathrm{out}(f^m(s_0(x))) = L(x)$. Then $L$ is in $\mathrm{PSPACE}$.

The number $m$ of steps is not bounded.

Source: derived here. -/
public theorem mem_PSPACE_of_iterate {σ : Type} [BitstringEncoding σ] {L : DecisionProblem}
    {init : List Bool → σ} {step : σ → σ} {done out : σ → Bool}
    (hinit : PolyRaw init) (hstep : PolyRaw step) (hdone : PolyRaw done) (hout : PolyRaw out)
    (p : Polynomial ℕ)
    (h : ∀ x, ∃ m, done (step^[m] (init x)) = true ∧
      (∀ i < m, done (step^[i] (init x)) = false) ∧
      out (step^[m] (init x)) = L x ∧
      ∀ i ≤ m, (bitEncode (step^[i] (init x))).length ≤ p.eval x.length) :
    L ∈ PSPACE := by
  have hI : IsPolyTime fun x => bitEncode (init x) :=
    hinit.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  obtain ⟨S, hS, hSe⟩ := hstep
  obtain ⟨D, hD, hDe⟩ := hdone
  obtain ⟨O, hO, hOe⟩ := hout
  -- one round on a tagged word: build the initial state, or test and step the state
  let G : List Bool → List Bool := fun y =>
    if y.headD false then [false] ++ bitEncode (init y.tail) else
      if (D y.tail).headD false then [true] ++ O y.tail else [false] ++ S y.tail
  have hG : IsPolyTime G := polyIte (polyHead polyId)
    (polyAppend (polyConst _) (polyTail.comp hI))
    (polyIte (polyHead (polyTail.comp hD)) (polyAppend (polyConst _) (polyTail.comp hO))
      (polyAppend (polyConst _) (polyTail.comp hS)))
  obtain ⟨K, Λ, _, _, _, P, main, k₀, k₁, T, hP⟩ := exists_stack_machine hG
  obtain ⟨k, N, c, tm, htm⟩ := exists_loop_machine P main k₀ k₁
  let B : Polynomial ℕ := p + Polynomial.X + 2
  let Q : Polynomial ℕ := Polynomial.C k * (2 * (2 * (Polynomial.X + 1) + 3 * B +
    Polynomial.C c * (T.comp B + 2 * B + 5) + 2) + 1)
  refine mem_PSPACE_of_computes tm Q fun x => ?_
  obtain ⟨m, hm, hlt, hLx, hp⟩ := h x
  have hBx : B.eval x.length = p.eval x.length + x.length + 2 := by simp [B]
  have hQ : Q.eval x.length = loopSpace k c x.length (B.eval x.length)
      (T.eval (B.eval x.length)) := by
    simp [Q, loopSpace, Polynomial.eval_comp]
  have hiter : ∀ i ≤ m, G^[i + 1] (true :: x) = false :: bitEncode (step^[i] (init x)) := by
    intro i
    induction i with
    | zero => intro _; simp [G]
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply', ih (by omega), iterate_succ_apply' step]
      have := hlt i (by omega)
      simp [G, hDe, hSe, this, PolyRaw.encode_bool]
  have hlast : G^[m + 2] (true :: x) = [true, L x] := by
    rw [iterate_succ_apply', hiter m le_rfl]
    simp [G, hDe, hOe, hm, hLx, PolyRaw.encode_bool]
  have hlen : ∀ i ≤ m + 2, (G^[i] (true :: x)).length ≤ B.eval x.length := by
    intro i hi
    rw [hBx]
    rcases i with _ | i
    · simp; omega
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · rw [hiter i (by omega)]
      have := hp i (by omega)
      simp only [List.length_cons]
      omega
    · obtain rfl : i = m + 1 := by omega
      rw [hlast]; simp
  obtain ⟨t, ht⟩ := htm x [L x] (B.eval x.length) (T.eval (B.eval x.length)) (m + 2)
    (fun i => G^[i] (true :: x)) rfl
    (fun i hi => ⟨false, by
      rw [iterate_succ_apply']
      exact (hP _).mono (eval_mono T (hlen i (by omega)))⟩)
    (fun i h0 hi => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact ⟨_, hiter i (by omega)⟩)
    (by omega) hlast hlen
  exact ⟨t, hQ ▸ ht⟩

end Cslib.Complexity.Classes
