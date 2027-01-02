# Alternation-trading proof

An **alternation-trading proof**, or **refutation**, is a derivation that starts and ends with no quantifiers and strictly decreases the final time exponent from the first line to the last. Speedups introduce quantifiers to save time; slowdowns remove them at a cost governed by a real parameter $c$.

In the application to SAT, $c > 1$ and the hypothesis is $\mathrm{SAT} \in \mathrm{DTS}(n^c)$, where $\mathrm{DTS}(n^t)$ denotes deterministic time $n^{t+o(1)}$ and space $n^{o(1)}$ on inputs of length $n$. The definition is syntactic: it acts on exponents, not on languages, and makes sense for every real $c$. Only the slowdown rule uses $c$.

A **line** consists of a finite list of blocks $[(a_1,b_2),\ldots,(a_k,b_{k+1})]$ in order from outermost to innermost, and a time exponent $t$. All these exponents are nonnegative reals. The leading superscript is $b_1=1$. The line represents the notation

$$
{}^1(Q_1 n^{a_1})^{b_2}\cdots (Q_k n^{a_k})^{b_{k+1}}\,\mathrm{DTS}(n^t),
$$

where $Q_i$ is $\exists$ for odd $i$ and $\forall$ for even $i$. The number of alternations is $k$. For $k=0$ the line is simply ${}^1\mathrm{DTS}(n^t)$.

Write $(P;t)$ for a line with block list $P$ and time exponent $t$, and use $P \mathbin{+\!+} S$ for list concatenation. A **step** is one of the following replacements of a line by another line:

- **R0, initial speedup.** From $([];t)$, choose $0<x\le t$ and pass to $([(x,\max\{x,1\}),(0,1)];t-x)$.
- **R1, speedup.** From $(P \mathbin{+\!+} [(a,b)];t)$, choose $0<x\le t$. Replace the last block by the two blocks $(\max\{x,a\},\max\{x,b\})$ and $(0,b)$ in that order, keeping $P$ and reducing the time exponent to $t-x$.
- **R2, slowdown.** From $(P \mathbin{+\!+} [(a,b)];t)$, drop the last block and pass to $(P;\max\{cd,ca,cb,ct\})$, where $d$ is the second exponent of the last block of $P$, or $1$ if $P$ is empty. As for every line, the new time exponent must be nonnegative.

R1 and R2 apply to either innermost quantifier, so these rules include their dual forms. A **derivation** is a finite list of lines in which each consecutive pair is a step for the same $c$, and every line strictly between the first and last has at least one block. The empty list and every singleton are derivations.

A derivation is a **refutation** exactly when it has first line $([];a)$ and last line $([];b)$ with $b<a$. Neither the empty list nor a singleton is a refutation.

## Remarks

In the SAT application with $c>1$, the speedup rules are Nepomnjaščiĭ's method: a time-$n^{a}$ small-space computation is split into $n^x$ blocks, an existential quantifier guesses the intermediate configurations, and a universal quantifier picks one block to check, cutting the deterministic time by a factor of $n^x$. The slowdown rule uses $\mathrm{NTIME}(n) \subseteq \mathrm{DTS}(n^c)$, which follows from $\mathrm{SAT} \in \mathrm{DTS}(n^c)$, to replace the innermost quantifier block and the following deterministic phase by a deterministic computation, paying a factor $c$ in the exponent of the relevant input and running time. As shown by Williams, a refutation proves $\mathrm{DTS}(n^a) \subseteq \mathrm{DTS}(n^b)$ with $b < a$ from the hypothesis, contradicting a time hierarchy theorem, so its existence proves $\mathrm{SAT} \notin \mathrm{DTS}(n^c)$.

Proof annotations record the pattern of inferences, with $1$ for a speedup and $0$ for a slowdown. Two simplifications preserve the existence of refutations: homogeneous refutations, which replace the leading superscripts $1$ and the corresponding constants in the rules by $0$ so that all exponents can be scaled by a positive factor, and reduced refutations, which drop the $a_i$ (at most $b_{i+1}$ on lines reached from an initial line) and keep only lines ${}^{0}\exists^{b_1} \forall^{b_2} \cdots \mathrm{DTS}(n^a)$. The analogous system for $\mathrm{DTISP}(n^c, n^{\epsilon})$ with $\epsilon > 0$ tracks space as well.

## Sources

- Sam Buss and Ryan Williams, *Limits on alternation-trading proofs for time-space lower bounds*, Computational Complexity, 2015, doi:10.1007/s00037-015-0104-9 (authors' revised journal manuscript, Section 2.1, rules R0 to R2 and Definition 2.1) (not read; unverified).
