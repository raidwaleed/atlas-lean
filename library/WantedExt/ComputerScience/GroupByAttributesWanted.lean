/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.GroupByAttributes

@[expose] public section

namespace WantedExt.ComputerScience.GroupByAttributesWanted

open Cslib.Databases

open Classical in
/-- **Grouping a finite bag by attributes.** Let $R$ be a finite bag of rows with values in $D$
defined exactly on the finite schema $S$. Fix $G \subseteq S$, a list $A=(a_1,\ldots,a_k)$ of
attributes in $S$, and a function $F$ from nonempty finite bags of elements of $D^k$ to $E$.
Write $t[A]=(t(a_1),\ldots,t(a_k))$. For each key $g$ occurring in the projection of $R$ onto
$G$, the multiplicity of $x$ in its argument bag $B_g$ is the sum of $R(t)$ over the rows $t$
with $t|_G=g$ and $t[A]=x$. The grouped bag $\gamma_{G;F}(R)$ contains one copy of
$(g,F(B_g))$ for each such key and no other rows. The second coordinate is a fresh result
attribute. Empty input yields no groups; when $G=\varnothing$, nonempty input yields exactly
one group, keyed by the empty tuple.

For one real argument, write the entries of a group as $x_1,\ldots,x_n$, with repetitions.
Then $n\geq 1$. Count is $n$, sum is $\sum_{i=1}^{n}x_i$, minimum and maximum are
$\min_{1\leq i\leq n}x_i$ and $\max_{1\leq i\leq n}x_i$, and average is
$(\sum_{i=1}^{n}x_i)/n$.

Sources: J. Gray et al., *Data Cube: A Relational Aggregation Operator Generalizing Group-By,
Cross-Tab, and Sub-Totals* (1997); S. Cohen, W. Nutt and Y. Sagiv, *Deciding Equivalences
among Conjunctive Aggregate Queries* (2007); I. Eldar, N. Carmeli and B. Kimelfeld,
*Direct Access for Answers to Conjunctive Queries with Aggregation* (2026). -/
def_wanted groupByAttributes {I D E : Type*} {S G : Finset I} (hG : G ⊆ S)
    (args : List {a : I // a ∈ S}) (R : BagRelation D S)
    (F : {b : (Fin args.length → D) →₀ ℕ // b.support.Nonempty} → E) :
    GroupByAttributesResult hG args R F

end WantedExt.ComputerScience.GroupByAttributesWanted
