/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic

/-!
# Sections of complements

For types `X` and `Y` and an arbitrary set `E ⊆ X × Y`, the section of the complement `Eᶜ` at a
fixed first coordinate `a` is the complement in `Y` of the section `E_a = {y | (a, y) ∈ E}`, and
the section of `Eᶜ` at a fixed second coordinate `b` is the complement in `X` of the section
`E^b = {x | (x, b) ∈ E}`. No measurability is assumed.

Both identities hold element by element: `(a, y) ∈ Eᶜ` means `(a, y) ∉ E`.
-/

@[expose] public section

namespace MathlibExt.MeasureTheory

variable {X Y : Type*}

/-- **Sections of complements.** Let $X$ and $Y$ be sets and let $E\subseteq X\times Y$ be any
subset. For every $a\in X$ the section of the complement $(X\times Y)\setminus E$ at $a$ is
$Y\setminus E_a$, where $E_a=\{y\in Y:(a,y)\in E\}$; for every $b\in Y$ its section at $b$ is
$X\setminus E^b$, where $E^b=\{x\in X:(x,b)\in E\}$. Here `ᶜ` is the complement in the whole
type, so `Sᶜ = Set.univ \ S`.

Source: R. F. Bass, *Real Analysis for Graduate Students*, v5.0, §11.1, proof of Lemma 11.1(1),
p. 91 (not read; unverified). -/
theorem sections_compl (E : Set (X × Y)) :
    (∀ a : X, {y : Y | (a, y) ∈ Eᶜ} = {y : Y | (a, y) ∈ E}ᶜ) ∧
      ∀ b : Y, {x : X | (x, b) ∈ Eᶜ} = {x : X | (x, b) ∈ E}ᶜ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end MathlibExt.MeasureTheory
