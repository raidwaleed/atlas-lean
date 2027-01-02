# Termination of flat rewrite systems is undecidable

Whether a finite flat term rewriting system, one whose rules have both sides of height at most one, is terminating is undecidable.

**Theorem (Barguñó, Godoy, Huntingford and Tiwari).** For a finite signature $\Sigma$, let $T(\Sigma, X)$ be the set of terms over $\Sigma$ and the set $X = \{x_0, x_1, \dots\}$ of variables. A finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) $R$ over $\Sigma$ is *terminating* if its rewrite relation $\to_R$ on $T(\Sigma, X)$ is [terminating](../abstract-reduction-system.md): there is no infinite sequence $s_0 \to_R s_1 \to_R s_2 \to_R \cdots$ of terms of $T(\Sigma, X)$. Then the set of pairs $(\Sigma, R)$ of a finite signature $\Sigma$ and a finite [flat term rewriting system](flat-term-rewriting-system.md) $R$ over $\Sigma$ such that $R$ is terminating is not decidable (Theorem 8.2 of the source).

The page assumes that the variables are $x_0, x_1, \dots$, one for each natural number, that the function symbols of every signature are taken from a fixed set $\{g_0, g_1, \dots\}$, one for each natural number, and that the pairs $(\Sigma, R)$, with $\Sigma$ given by its symbols and their arities, are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source obtains Theorem 8.2 by combining Theorem 8.1 with Lemmas 3.2 and 3.3 (p. 19). Its definitions are those above: a signature consists of finitely many function symbols, each with an arity, and a term rewriting system over it of finitely many rules; the signature often goes without saying (p. 3). A system is terminating from a term $s$ if no infinite sequence of rewrite steps starts at $s$, and it is terminating if it is terminating from every term (p. 4).

The source fixes no set of variables, no supply of function symbols and no coding of instances; the page adds the variables $x_0, x_1, \dots$, the symbols $g_0, g_1, \dots$ and the coding above, and takes the signature as part of an instance. By the source, symbols of the signature that occur in none of the rules make no difference to whether a system is terminating, modulo a theory or not (p. 5).

The source's claims beyond the statement above. For flat systems, innermost termination is decidable, even modulo a permutative theory (opening of Section 5, p. 10), in contrast to the theorem above. For a right-flat system modulo a permutative theory, termination from a given term is decidable, and so is innermost termination from a given term (Theorem 4.10, p. 10). If the system is right-shallow and right-linear, both problems are decidable modulo a permutative theory without a given starting term (Theorem 6.4, p. 14).

## Depends on

- [Flat term rewriting system](flat-term-rewriting-system.md)
- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Termination of shallow rewrite systems is undecidable](termination-of-shallow-rewrite-systems-undecidable.md)
- [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md)
- [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md)
- [Flattening turns a shallow rewrite system into a flat one](flattening-a-shallow-rewrite-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, pp. 3–4 (signatures, term rewrite systems, termination and flat systems), Section 3, pp. 5–7 (the independence from unused symbols, steps a) and b), and Lemmas 3.2 and 3.3), Theorem 4.10, p. 10, the opening of Section 5, p. 10, Theorem 6.4, p. 14, and Section 8, pp. 16–19 (Theorem 8.2 and its derivation from Theorem 8.1 and Lemmas 3.2 and 3.3).
