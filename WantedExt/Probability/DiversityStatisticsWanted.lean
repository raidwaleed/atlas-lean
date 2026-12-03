/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer sequences for diversity statistics

Statements from Bradley K. Moon and Noah A. Rosenberg,
"Integer Sequences for Diversity Statistics", *Journal
of Integer Sequences* 29 (2026), Article 26.1.5
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Rosenberg/rosen5.html>).

All results in this module have been proved and re-exported from `MathlibExt.Probability`:
`DiversityStatistics`, `DiversityStatisticsBounds`, `GiniSimpsonAsymptotics`, and
`GiniSimpsonTriangular`.
-/
module

public import MathlibExt.Probability.DiversityStatistics
public import MathlibExt.Probability.DiversityStatisticsBounds
public import MathlibExt.Probability.GiniSimpsonAsymptotics
public import MathlibExt.Probability.GiniSimpsonTriangular
