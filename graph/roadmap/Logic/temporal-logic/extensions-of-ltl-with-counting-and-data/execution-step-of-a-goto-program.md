# Execution step of a GOTO program

Consider a [GOTO program](goto-programs.md) with locations $\ell_0,\ldots,\ell_m$ and registers $v_0,\ldots,v_n$, where $m,n\ge0$. A state $(\ell_j,u)$ consists of a location $\ell_j$ and of values $u=(u_0,\ldots,u_n)$ of the registers in $\mathbb N_0=\{0,1,2,\ldots\}$. If $j<m$, the *execution step* leads from $(\ell_j,u)$ to the following state, according to the instruction at $\ell_j$:

- increment $v_r$: the state $(\ell_{j+1},u')$ with $u'_r=u_r+1$ and $u'_i=u_i$ for $i\ne r$;
- reset $v_r$: the state $(\ell_{j+1},u')$ with $u'_r=0$ and $u'_i=u_i$ for $i\ne r$;
- jump to $\ell_s$ if $v_r=v_t$: the state $(\ell_s,u)$ if $u_r=u_t$, and $(\ell_{j+1},u)$ otherwise.

A state with location $\ell_m$ has no execution step: the program halts there.

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal Stream Logic modulo Theories", FoSSaCS (2022), doi:10.1007/978-3-030-99253-8_17; full version arXiv:2104.14988v2, Appendix C, Definition 5, p. 30.
