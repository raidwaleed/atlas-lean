# Polynomial equations over the natural numbers reduce to replaceAll with one length, character or indexOf test

Let $n\ge1$, and let $f,g$ be polynomials in $n$ variables with natural coefficients. From $f$ and $g$ one can compute a relational constraint $\varphi$ of the single-letter case of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md), with every pattern the letter $a$, with the source variables $x_1,\dots,x_n$ and with assigned variables among which are $y_f$ and $y_g$, such that for every assignment that satisfies $\varphi$ and gives words $x_i=a^{k_i}$ to the source variables,

$$
y_f=a^{f(k_1,\dots,k_n)},\qquad y_g=a^{g(k_1,\dots,k_n)},
$$

and every choice of words in $a^*$ for the source variables extends to exactly one assignment that satisfies $\varphi$. Let $\psi$ be the regular constraint $x_1\in a^*\wedge\dots\wedge x_n\in a^*$, let $\sharp$ be a second letter, and let $z_f,z_g,u_f,u_g$ be fresh variables. Then each of the following is satisfiable if and only if $f(k)=g(k)$ for some $k\in\mathbb N^n$:

1. $\varphi\wedge\psi$ over the alphabet $\{a\}$ together with the equation $|y_f|=|y_g|$ between the lengths, or together with the equation $|y_f|_a=|y_g|_a$ between the numbers of letters $a$;
2. $\varphi\wedge z_f=y_f\circ\sharp\wedge z_g=y_g\circ\sharp\wedge\psi$ over the alphabet $\{a,\sharp\}$ together with $z_f[t]=\sharp[1]\wedge z_g[t]=\sharp[1]$ for an integer variable $t$, where $z[t]$ is the $t$-th letter of $z$, counted from $1$, and an atom is false if a word has no letter at the position;
3. $\varphi\wedge u_f=a\circ y_f\wedge u_g=a\circ y_g\wedge\psi$ over the alphabet $\{a\}$ together with $1\le\mathrm{IndexOf}(u_f,u_g)\le1\wedge1\le\mathrm{IndexOf}(u_g,u_f)\le1$, where $\mathrm{IndexOf}(u,v)$ is the first position, counted from $1$, at which $u$ occurs in $v$, and $0$ if $u$ does not occur in $v$.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [replaceAll of a single letter multiplies unary words](replaceall-of-a-letter-multiplies-unary-words.md): $\mathrm{replaceAll}(a^k,a,a^l)=a^{kl}$, for the products in $f$ and $g$.
- Every polynomial with natural coefficients is a finite sum of monomials $c\,x_1^{e_1}\cdots x_n^{e_n}$ with natural $c$; concatenation of words of $a^*$ adds lengths, $a^pa^q=a^{p+q}$ (plain text).
- A word over $\{a\}$ or with $x\in a^*$ is $a^p$ for a unique $p\ge0$, its length is $p$ and its number of letters $a$ is $p$ (plain text).
- In a straight-line constraint, the assigned variables are determined one after another in assignment order, so an assignment of the source variables extends to at most one, and in fact exactly one, satisfying assignment (plain text, by induction on the assignment order).
- For every $p\ge0$, including $p=0$, the word $a^p\sharp$ has the letter $\sharp$ exactly at position $p+1$, its last position (plain text).
- For $p,q\ge1$, the word $a^p$ occurs in $a^q$ exactly when $p\le q$, and then first at position $1$; the padding $u=a\circ y$ makes both words of the indexOf test nonempty (plain text).

## Expansion

- Formalize the reduction from polynomial equations over the natural numbers to replaceAll with one length, character or indexOf test.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1: Section 9, Theorem 9.4 and Proposition 9.6, and Appendix G (not read; unverified), for the reduction.
- The form given here (concatenation kept, nonempty words in the indexOf test) and the written proof are derived here.
