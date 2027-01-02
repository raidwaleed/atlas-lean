/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

/-
# Binomial sums and supercongruences

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A179537. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:
- [A179537](https://oeis.org/A179537)
- Z.-W. Sun, "Open Conjectures on Congruences", arXiv preprint
  [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) [math.NT], 2009-2011.

Upstream mathematical credits:
- _Zhi-Wei Sun_, Jul 17 2010

OEIS entry credits: _Zhi-Wei Sun_, Jul 18 2010
-/

public import MathlibExt.NumberTheory.OeisA179537
public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.OeisA179537Defs
public import MathlibExt.NumberTheory.OeisA179537WeightedPrimeCongruenceHolds
public import MathlibExt.NumberTheory.OeisA179537SplitPrimeCongruenceHolds

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179537Wanted

end MathlibExt.NumberTheory.OeisA179537Wanted
