/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenTripleSourceStability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Start from actual probabilities on the four latent even-parity states, rather than assuming that
-- the input means are already observed. After three noisy sign reports the first singleton and the
-- complementary pair have the attenuations used by the stability bound.
-- For |u|, |a|, |b|, |c| ≤ 1 these are latent probabilities and independent sign channels.
-- The attenuation identities hold algebraically for all real parameters.
example (a b c u : ℝ) :
    let s := fun z : Bool => if z then (1:ℝ) else -1
    let flip := fun r h y : ℝ => (1+r*h*y)/2
    let raw := fun i j k => ∑ l : Bool,∑ m : Bool,
      (1+s l*u)/4*flip a (s l) (s i)*flip b (s m) (s j)*flip c (s l*s m) (s k)
    (∑ i : Bool,∑ j : Bool,∑ k : Bool,s i*raw i j k)=a*u ∧
      (∑ i : Bool,∑ j : Bool,∑ k : Bool,s j*s k*raw i j k)=b*c*u := by
  intro s flip raw; constructor <;> norm_num [s,flip,raw,Fintype.sum_bool] <;> ring

-- Noiseless channels are allowed: at top parity one half, gain one against gain one half.
example (u v : ℝ) : |u-v|≤3/2*max |u-v/2| |u/2-v| := by
  have h := (even_triple_source_stability (1/2) (by norm_num)).1 1 (by norm_num) (1/2)
    (by norm_num) u v
  have first : (1:ℝ)*u-1/2*v=u-v/2 := by ring
  have second : (1/2:ℝ)/1*u-1/2/(1/2)*v=u/2-v := by ring
  have coefficient : ((1:ℝ)+1/2)/(2*(1/2))=3/2 := by norm_num
  simpa only [first,second,coefficient] using h
