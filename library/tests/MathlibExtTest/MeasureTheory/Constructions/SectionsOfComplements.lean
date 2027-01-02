/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Constructions.SectionsOfComplements
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic

open Set MathlibExt.MeasureTheory

-- For the strict upper half-plane `E = {p | p.1 < p.2}` of `ℝ × ℝ`, the section of `Eᶜ` at the
-- first coordinate `a` is the complement of the open ray `Ioi a`, that is `Iic a`.
example (a : ℝ) : {y : ℝ | (a, y) ∈ {p : ℝ × ℝ | p.1 < p.2}ᶜ} = Iic a := by
  rw [(sections_compl {p : ℝ × ℝ | p.1 < p.2}).1 a]
  ext y
  simp

-- For the same `E`, the section of `Eᶜ` at the second coordinate `b` is the complement of the
-- open ray `Iio b`, that is `Ici b`.
example (b : ℝ) : {x : ℝ | (x, b) ∈ {p : ℝ × ℝ | p.1 < p.2}ᶜ} = Ici b := by
  rw [(sections_compl {p : ℝ × ℝ | p.1 < p.2}).2 b]
  ext x
  simp

-- Edge case: for `E = ∅` in `ℕ × ℕ` the section of `Eᶜ` at `0` is the complement of the empty
-- section, the whole of `ℕ`, and not the section of `E` itself, which is empty.
example : {y : ℕ | ((0 : ℕ), y) ∈ (∅ : Set (ℕ × ℕ))ᶜ} = univ ∧
    {y : ℕ | ((0 : ℕ), y) ∈ (∅ : Set (ℕ × ℕ))ᶜ} ≠ {y : ℕ | ((0 : ℕ), y) ∈ (∅ : Set (ℕ × ℕ))} := by
  rw [(sections_compl (∅ : Set (ℕ × ℕ))).1 0]
  refine ⟨by ext; simp, fun h => ?_⟩
  have : (0 : ℕ) ∈ {y : ℕ | ((0 : ℕ), y) ∈ (∅ : Set (ℕ × ℕ))} := h ▸ (by simp)
  simp at this
