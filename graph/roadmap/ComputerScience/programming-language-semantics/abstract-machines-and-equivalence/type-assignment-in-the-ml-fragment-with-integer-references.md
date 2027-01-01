# Type assignment in the ML fragment with integer references

Let $V$ be a set of value identifiers. A *context* $\Gamma$ is a partial map from $V$ to the [types of the ML fragment](types-of-the-ml-fragment-with-integer-references.md); its domain need not be finite.
Write $\Gamma[x \mapsto ty]$ for the context that assigns $ty$ to $x$ and agrees with $\Gamma$ at every other identifier. The relation $\Gamma \vdash e : ty$, between a context, an
[expression](an-ml-fragment-with-integer-references.md) and a type, is defined inductively by one rule for each form of expression:

- $\Gamma \vdash x : ty$ when $\Gamma$ assigns $ty$ to $x$;
- $\Gamma \vdash \mathrm{true} : \mathrm{bool}$ and $\Gamma \vdash \mathrm{false} : \mathrm{bool}$; $\Gamma \vdash n : \mathrm{int}$ for $n \in \mathbb{Z}$; $\Gamma \vdash () : \mathrm{unit}$; and
  $\Gamma \vdash \ell : \mathrm{int\ ref}$ for every location $\ell$;
- $\Gamma \vdash \mathrm{if}\ e_1\ \mathrm{then}\ e_2\ \mathrm{else}\ e_3 : ty$ when $\Gamma \vdash e_1 : \mathrm{bool}$, $\Gamma \vdash e_2 : ty$ and $\Gamma \vdash e_3 : ty$;
- $\Gamma \vdash (e_1 = e_2) : \mathrm{bool}$, $\Gamma \vdash e_1 + e_2 : \mathrm{int}$ and $\Gamma \vdash e_1 - e_2 : \mathrm{int}$ when $\Gamma \vdash e_1 : \mathrm{int}$ and $\Gamma \vdash e_2 : \mathrm{int}$;
- $\Gamma \vdash {!e} : \mathrm{int}$ when $\Gamma \vdash e : \mathrm{int\ ref}$;
- $\Gamma \vdash (e_1 := e_2) : \mathrm{unit}$ when $\Gamma \vdash e_1 : \mathrm{int\ ref}$ and $\Gamma \vdash e_2 : \mathrm{int}$;
- $\Gamma \vdash \mathrm{ref}\ e : \mathrm{int\ ref}$ when $\Gamma \vdash e : \mathrm{int}$;
- $\Gamma \vdash (e_1 == e_2) : \mathrm{bool}$ when $\Gamma \vdash e_1 : \mathrm{int\ ref}$ and $\Gamma \vdash e_2 : \mathrm{int\ ref}$;
- $\Gamma \vdash (e_1 ; e_2) : ty_2$ when $\Gamma \vdash e_1 : ty_1$ for some type $ty_1$ and $\Gamma \vdash e_2 : ty_2$;
- $\Gamma \vdash (e_1, e_2) : ty_1 * ty_2$ when $\Gamma \vdash e_1 : ty_1$ and $\Gamma \vdash e_2 : ty_2$;
- $\Gamma \vdash \mathrm{fst}\ e : ty_1$ and $\Gamma \vdash \mathrm{snd}\ e : ty_2$ when $\Gamma \vdash e : ty_1 * ty_2$;
- $\Gamma \vdash (\mathrm{fun}(x : ty) \to e) : ty \to ty'$ when $\Gamma[x \mapsto ty] \vdash e : ty'$;
- $\Gamma \vdash (\mathrm{fun}\ f = (x : ty) \to e) : ty \to ty'$ when $\Gamma[f \mapsto (ty \to ty')][x \mapsto ty] \vdash e : ty'$;
- $\Gamma \vdash e_1\ e_2 : ty'$ when $\Gamma \vdash e_1 : ty \to ty'$ and $\Gamma \vdash e_2 : ty$;
- $\Gamma \vdash (\mathrm{let}\ x = e_1\ \mathrm{in}\ e_2) : ty_2$ when $\Gamma \vdash e_1 : ty_1$ and $\Gamma[x \mapsto ty_1] \vdash e_2 : ty_2$.

See [Programs of a type in the ML fragment with integer references](programs-of-a-type-in-the-ml-fragment-with-integer-references.md) for the expressions typed in the empty context.

## Sources

- A. M. Pitts, *Operational semantics and program equivalence*, in G. Barthe, P. Dybjer, L. Pinto and J. Saraiva (eds.), *Applied Semantics*, LNCS 2395, Springer, 2002, 378–412, <https://doi.org/10.1007/3-540-45699-6_8>: Section 3 (Figures 2 and 3) and Appendix A, Sections A.1–A.4.
