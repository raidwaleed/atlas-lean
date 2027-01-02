# Initial state of a GOTO program

Consider a [GOTO program](goto-programs.md) with locations $\ell_0,\ldots,\ell_m$ and registers $v_0,\ldots,v_n$, where $m,n\ge0$. A state consists of a location and of a value in $\mathbb N_0=\{0,1,2,\ldots\}$ for each register. The *initial state* on input $a\in\mathbb N_0$ has the location $\ell_0$ and the values $v_0=a$ and $v_i=0$ for $1\le i\le n$.

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal Stream Logic modulo Theories", FoSSaCS (2022), doi:10.1007/978-3-030-99253-8_17; full version arXiv:2104.14988v2, Appendix C, input initialization, p. 32.
