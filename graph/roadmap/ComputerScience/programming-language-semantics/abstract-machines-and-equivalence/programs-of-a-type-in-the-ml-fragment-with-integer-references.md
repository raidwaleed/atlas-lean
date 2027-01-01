# Programs of a type in the ML fragment with integer references

Let $V$ be a set of value identifiers, let $ty$ be a [type of the ML fragment](types-of-the-ml-fragment-with-integer-references.md) and let $\emptyset$ be the empty context, which assigns a type to no identifier.
The *programs of type* $ty$ are the [expressions](an-ml-fragment-with-integer-references.md) over $V$ that have type $ty$ in the empty context:

$$\mathrm{Prog}_{ty} = \{e : \emptyset \vdash e : ty\}.$$

See [Type assignment in the ML fragment with integer references](type-assignment-in-the-ml-fragment-with-integer-references.md) for the relation $\Gamma \vdash e : ty$.

## Sources

- A. M. Pitts, *Operational semantics and program equivalence*, in G. Barthe, P. Dybjer, L. Pinto and J. Saraiva (eds.), *Applied Semantics*, LNCS 2395, Springer, 2002, 378–412, <https://doi.org/10.1007/3-540-45699-6_8>: Section 3 (Figures 2 and 3) and Appendix A, Sections A.1–A.4.
