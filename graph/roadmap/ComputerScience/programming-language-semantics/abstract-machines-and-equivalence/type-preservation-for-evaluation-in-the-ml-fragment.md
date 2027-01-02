# Type preservation for evaluation in the ML fragment with integer references

Let $s$ and $s'$ be states, $e$ and $v$ [expressions of the ML fragment](an-ml-fragment-with-integer-references.md) over a set of value identifiers, and $ty$ a [type](types-of-the-ml-fragment-with-integer-references.md). If $s, e \Rightarrow v, s'$ and $\emptyset \vdash e : ty$, then
$\emptyset \vdash v : ty$, where $\emptyset$ is the empty context.

See [Evaluation in the ML fragment with integer references](evaluation-in-the-ml-fragment-with-integer-references.md) for the relation $s, e \Rightarrow v, s'$ and
[Type assignment in the ML fragment with integer references](type-assignment-in-the-ml-fragment-with-integer-references.md) for the relation $\Gamma \vdash e : ty$.

## Sources

- A. M. Pitts, *Operational semantics and program equivalence*, in G. Barthe, P. Dybjer, L. Pinto and J. Saraiva (eds.), *Applied Semantics*, LNCS 2395, Springer, 2002, 378–412, <https://doi.org/10.1007/3-540-45699-6_8>: Appendix A, Theorem A.1 (type soundness).
