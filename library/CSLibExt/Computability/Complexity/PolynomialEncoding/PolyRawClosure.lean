/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Raw polynomial-time tails and left folds of lists

Raw polynomial-time maps (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) are closed under removing
the first element of a list (`PolyRaw.tailList`) and under left folds whose accumulator grows by at
most a constant more than the element read (`PolyRaw.foldlLinear`). Tests and other operations on
lists are in `CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp`.

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.PolyRaw

open MetaMathlibExt BitstringEncoding

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-- **Removing the first element is raw polynomial-time.** If a map $l$ from $\alpha$ to lists is
raw polynomial-time, then so is the map sending $a$ to $l(a)$ without its first element, or to the
empty list when $l(a)$ is empty. -/
theorem tailList {l : α → List β} (hl : PolyRaw l) : PolyRaw (fun a => (l a).tail) :=
  (drop_comp hl (const 1)).congr fun _ => List.drop_one

/-- **Left folds with a shared context and linear growth.** Let $h : \alpha \to
\mathrm{List}\,\delta$ and $i : \alpha \to \gamma$ be raw polynomial-time, let $f$ be a map from
$\alpha \times \gamma \times \delta$ to $\gamma$ such that $((a, c), d) \mapsto f(a, c, d)$ is raw
polynomial-time, and suppose that there is $K \in \mathbb{N}$ with
$|e(f(a, c, d))| \le |e(c)| + |e(d)| + K$ for all $a$, $c$ and $d$, where $e$ is the canonical
bitstring encoding. Then the map sending $a$ to the left fold of $f(a, \cdot, \cdot)$ over the list
$h(a)$, started from $i(a)$, is raw polynomial-time.

Source: derived here. -/
theorem foldlLinear {h : α → List δ} {i : α → γ} {f : α → γ → δ → γ} (hh : PolyRaw h)
    (hi : PolyRaw i) (hf : PolyRaw (fun p : (α × γ) × δ => f p.1.1 p.1.2 p.2)) (K : ℕ)
    (hK : ∀ a c d, (bitEncode (f a c d)).length ≤ (bitEncode c).length + (bitEncode d).length + K) :
    PolyRaw (fun a => (h a).foldl (f a) (i a)) := by
  have hg : PolyRaw (fun p : (α × γ) × δ => (p.1.1, f p.1.1 p.1.2 p.2)) :=
    pair (fst.comp fst) hf
  have key : ∀ (l : List δ) (a : α) (c : γ),
      l.foldl (fun c d => (c.1, f c.1 c.2 d)) (a, c) = (a, l.foldl (f a) c) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons d l ih => intro a c; exact ih _ _
  have hlen : ∀ (l : List δ) (a : α) (c : γ), (bitEncode (l.foldl (f a) c)).length ≤
      (bitEncode c).length + (K + 1) * (bitEncode l).length := by
    intro l
    induction l with
    | nil => intros; simp
    | cons d l ih =>
      intro a c
      have h₁ := ih a (f a c d)
      have h₂ := hK a c d
      simp only [List.foldl_cons, encode_cons, List.length_append, length_delimit] at h₁ h₂ ⊢
      nlinarith
  have h := foldl hg (Polynomial.C (K + 3) * Polynomial.X) (fun c l => by
    obtain ⟨a, c⟩ := c
    rw [key l a c]
    have := hlen l a c
    simp only [encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith)
  refine ((pair (pair PolyRaw.id hi) hh).comp h |>.comp snd).congr fun a => ?_
  simp only [key]

end Cslib.Complexity.PolynomialEncoding.PolyRaw
