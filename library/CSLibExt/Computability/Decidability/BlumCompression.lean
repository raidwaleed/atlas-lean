/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum

@[expose] public section

/-!
# Blum's compression theorem

For any Blum complexity measure `Φ` and any total computable function `g : ℕ → ℕ`,
constructs a total partial recursive function `f : ℕ →. ℕ` such that every program computing
`f` has cost strictly exceeding `g n` at all sufficiently large inputs `n`.
-/

set_option autoImplicit false

namespace Cslib.BlumCompressionWanted

open Cslib.Decidability
open Nat.Partrec (Code)

/-- Bounded existential quantification over a computably chosen initial segment. -/
private theorem computableBex {α : Type*} [Primcodable α] {b : α → ℕ} (hb : Computable b)
    {P : α → ℕ → Prop} (hP : ComputablePred fun z : α × ℕ => P z.1 z.2) :
    ComputablePred fun x => ∃ m < b x, P x m := by
  classical
  let test (a : α) (k : ℕ) : Bool :=
    Nat.rec (motive := fun _ => Bool) false (fun i acc => acc || decide (P a i)) k
  have run : Computable fun a => test a (b a) :=
    Computable.nat_rec hb (.const false) (Primrec.or.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hP.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, run, funext fun a => propext ?_⟩
  suffices ∀ k, (∃ m < k, P a m) ↔ test a k = true from this _
  intro k
  induction k with
  | zero => simp [test]
  | succ k ih =>
    change (∃ m < k + 1, P a m) ↔ (test a k || decide (P a k)) = true
    rw [Bool.or_eq_true, decide_eq_true_eq, ← ih]
    constructor
    · rintro ⟨m, hm, hPm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, hPm⟩
      · exact Or.inr hPm
    · rintro (⟨m, hm, hPm⟩ | hPk)
      · exact ⟨m, Nat.lt_succ_of_lt hm, hPm⟩
      · exact ⟨k, Nat.lt_succ_self k, hPk⟩

/-- Decidability of "program `e` has cost at most `g n` on input `n`". -/
private theorem computableFast (Φ : BlumMeasure) {g : ℕ → ℕ} (hg : Computable g) :
    ComputablePred fun z : ℕ × ℕ =>
      ∃ m < g z.2 + 1, Φ.cost (Denumerable.ofNat Code z.1) z.2 = Part.some m := by
  classical
  apply computableBex (Primrec.succ.to_comp.comp (hg.comp Computable.snd))
  let enc (z : (ℕ × ℕ) × ℕ) : ℕ := Nat.pair z.1.1 (Nat.pair z.1.2 z.2)
  have henc : Computable enc :=
    Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, Φ.graph_decidable.decide.comp henc, ?_⟩
  funext z
  simp [enc]

/-- **Blum's compression theorem**: for every Blum measure and every total
recursive `g`, there is a total recursive function `f` such that every
program computing `f` has cost exceeding `g` at all but finitely many
inputs. Source: Blum, "A machine-independent theory of the complexity of
recursive functions", *Journal of the ACM* 14 (1967), 322–336,
Theorem 4. -/
theorem blum_compression :
  ∀ (Φ : Cslib.Decidability.BlumMeasure) (g : ℕ → ℕ), Computable g →
    ∃ f : ℕ →. ℕ, Partrec f ∧ (∀ n, (f n).Dom) ∧
      ∀ c : Nat.Partrec.Code, c.eval = f →
        ∃ N, ∀ n, N ≤ n → ∀ m, Φ.cost c n = Part.some m → g n < m := by
  intro Φ g hg
  classical
  -- `fast e n` holds iff program `e` halts on `n` with cost `≤ g n`.
  let fast (z : ℕ × ℕ) : Prop :=
    ∃ m < g z.2 + 1, Φ.cost (Denumerable.ofNat Code z.1) z.2 = Part.some m
  have hfast : ComputablePred fast := computableFast Φ hg
  -- `term (e, n)` evaluates program `e` on `n` if `fast (e, n)`, and returns `0` otherwise.
  let term (z : ℕ × ℕ) : Part ℕ :=
    cond (decide (fast z)) ((Denumerable.ofNat Code z.1).eval z.2) (Part.some 0)
  have hterm_partrec : Partrec term := by
    have heval : Partrec fun z : ℕ × ℕ => (Denumerable.ofNat Code z.1).eval z.2 :=
      Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd
    exact Partrec.cond hfast.decide heval (Computable.const 0).partrec
  have hterm_dom : ∀ z : ℕ × ℕ, (term z).Dom := fun z => by
    dsimp only [term]
    by_cases h : fast z
    · simp only [h, decide_true, Bool.cond_true]
      rcases h with ⟨m, _, hm⟩
      exact (Φ.domain_axiom _ _).mp (hm ▸ Part.some_dom m)
    · simp only [h, decide_false, Bool.cond_false]
      exact Part.some_dom 0
  -- Total computable version of `term`.
  let val (e n : ℕ) : ℕ := (term (e, n)).get (hterm_dom (e, n))
  have hval_comp : Computable fun z : ℕ × ℕ => val z.1 z.2 := by
    change Partrec fun z : ℕ × ℕ => Part.some (val z.1 z.2)
    refine hterm_partrec.of_eq fun z => ?_
    exact Part.ext fun y => by
      simp [val, Part.mem_eq, hterm_dom z]
  -- Accumulator `acc n k = 1 + ∑_{e < k} val e n`.
  let acc (n k : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 1 (fun e s => s + val e n) k
  have hacc_comp : Computable fun n : ℕ => acc n (n + 1) :=
    Computable.nat_rec (Primrec.succ.to_comp.comp Computable.id) (.const 1)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hval_comp.comp ((Computable.fst.comp Computable.snd).pair Computable.fst))).to₂
  have hacc_ge : ∀ n k e, e < k → val e n < acc n k := by
    intro n k
    induction k with
    | zero => intro e he; omega
    | succ k ih =>
      intro e he
      change val e n < acc n k + val k n
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
      · have := ih e hlt
        omega
      · have hpos : ∀ j, 0 < acc n j := fun j => by
          induction j with
          | zero => simp [acc]
          | succ j ihj =>
            change 0 < acc n j + val j n
            omega
        have := hpos e
        omega
  let f : ℕ →. ℕ := fun n => Part.some (acc n (n + 1))
  refine ⟨f, hacc_comp.partrec, fun n => Part.some_dom _, ?_⟩
  intro c hc
  refine ⟨Encodable.encode c, fun n hn m hm => ?_⟩
  by_contra hle
  have hmlt : m < g n + 1 := by omega
  set e : ℕ := Encodable.encode c
  have hcode : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
  have hfast_en : fast (e, n) := ⟨m, hmlt, hcode.symm ▸ hm⟩
  have hval_eq : val e n = acc n (n + 1) := by
    have hmem : acc n (n + 1) ∈ term (e, n) := by
      dsimp only [term]
      simp only [hfast_en, decide_true, Bool.cond_true, hcode, hc]
      exact Part.mem_some _
    exact (Part.get_eq_iff_mem (hterm_dom (e, n))).mpr hmem
  have hlt := hacc_ge n (n + 1) e (by omega)
  omega

end Cslib.BlumCompressionWanted
