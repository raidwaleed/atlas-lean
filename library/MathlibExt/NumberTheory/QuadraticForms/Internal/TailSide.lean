/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferLevel
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PrimeUnit

/-!
# Local hypotheses for a transfer plan

The fast test is optional. A nonzero parameter designates an odd prime at which
the unit-slope argument and the scalar mark certificate apply. Other coordinates
use the general local table, restricted to the residues of squarefree targets.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

def Shortcut (T : Matrix (Fin 3) (Fin 3) ℤ) (q : ℕ) : Prop :=
  q ≠ 0 → ∀ (A : Extension), A.T = T → A.T.PosDef → (∀ i, 2 ∣ A.T i i) →
    ∀ (m : ℕ) (w : ℤ), ¬ (q : ℤ) ∣ A.discriminant * w → A.locallySoluble m w ∧ A.uniqueMark w

theorem shortcut_zero (T : Matrix (Fin 3) (Fin 3) ℤ) : Shortcut T 0 := by
  intro h
  exact (h rfl).elim

theorem shortcut_of_scalar {S : Stage} {G : MarkGrid} {q : ℕ} (hs : S ∈ Dyadic.stagesAtTwo)
    (hp : q.Prime) (hd : Receiver.det S.T = 2 * (q : ℤ)) (ho : IsCoprime (2 : ℤ) q)
    (hg : G.spans S.T = true ∧ Folded.Separates G S.T [] 1) : Shortcut S.T q := by
  intro _ A ha ht he m w hu
  let _ : Fact q.Prime := ⟨hp⟩
  have hz := (Dyadic.seeds_of_mem hs).2
  rw [Receiver.det_eq, ← ha] at hd
  rw [← ha] at hg hz
  exact Dyadic.prime_unit ⟨ht, he, hd, ho⟩ hg.1 hg.2 hz hu

structure Ready (B : LocalBlock) (P : Plan) (q : ℕ) : Prop where
  valid : B.valid
  solve : P.solves B.keys.stage
  fast : Shortcut B.keys.stage.T q
  even : 2 ∣ B.keys.stage.T.det
  pos : B.keys.stage.T.PosDef

def localCheck (B : LocalBlock) (q : ℕ) (A : Extension) (L : ℕ) (w : ℤ) : Bool :=
  if q ≠ 0 ∧ ¬ (q : ℤ) ∣ disc A * w then true
  else decide (0 < L) && Mask.includes (B.localMask A w L) (recurring L B.primes)

variable {B : LocalBlock} {P : Plan} {q m : ℕ} {A : Extension} {w : ℤ}

theorem Ready.local_sound (h : Ready B P q) (ha : A.T = B.keys.stage.T) (hm : Squarefree m)
    {L : ℕ} (hc : localCheck B q A L w = true) : A.locallySoluble m w ∧ A.uniqueMark w := by
  unfold localCheck at hc
  split at hc
  next hf =>
    rw [disc_eq] at hf
    exact h.fast hf.1 A ha (by rw [ha]; exact h.pos) (LocalBlock.basic_sound h.valid.1 ha).2.2.1
      m w hf.2
  next =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact LocalBlock.local_sound h.valid ha (Mask.includes.get hc.2 (recurring_bit hm hc.1 _))

theorem Ready.represents (h : Ready B P q) (ha : A.T = B.keys.stage.T)
    (hn : A.residual m w < 0) (hp : A.locallySoluble m w) (hu : A.uniqueMark w)
    (ht : Plan.squareDivisor B.keys.stage (A.residual m w) ∨ P.permits (A.residual m w)) :
    A.represents m := by
  exact Plan.represents h.solve ha (by rw [ha]; exact h.pos)
    (LocalBlock.basic_sound h.valid.1 ha).2.2.1 hn hp hu ht

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
