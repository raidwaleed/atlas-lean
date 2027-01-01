# Howe's key lemma

Consider the terms of the untyped lambda calculus, up to renaming of bound variables. Call-by-value evaluation $e \Downarrow_v v$ of closed terms to
closed values (abstractions) is defined inductively: $v \Downarrow_v v$ for every closed value $v$, and $e_1\, e_2 \Downarrow_v v$ if
$e_1 \Downarrow_v \lambda x.\, e$, $e_2 \Downarrow_v v_2$ and $e[v_2/x] \Downarrow_v v$. A *context* $\vec x$ is a finite, possibly empty list of distinct
variables, and a term in context $\vec x$ is a term whose free variables are among $\vec x$.

- Write $e \Downarrow_v$ if $e \Downarrow_v v$ for some $v$. A relation $S$ on closed terms is an *applicative simulation* if $e_1 \mathrel{S} e_2$ and $e_1 \Downarrow_v \lambda x.\, e_1'$ imply $e_2 \Downarrow_v \lambda x.\, e_2'$ with
  $e_1'[v/x] \mathrel{S} e_2'[v/x]$ for every closed value $v$. The largest one is *applicative similarity* $\lesssim_v$. It is extended to open terms: for
  terms $e$ and $e'$ in context $\vec x$, $\vec x \vdash e \lesssim_v e'$ if $e[\vec v/\vec x] \lesssim_v e'[\vec v/\vec x]$ for all closed values $\vec v$.
- For a relation $R$ on terms in context, its *Howe closure* $R^H$ is defined inductively: $\vec x \vdash y \mathrel{R^H} e$ if $y$ is a variable of
  $\vec x$ and $\vec x \vdash y \mathrel{R} e$; $\vec x \vdash \lambda x.\, e_1 \mathrel{R^H} e_2$ if $x$ is not in $\vec x$, $\vec x, x \vdash e_1 \mathrel{R^H} e_1'$ and $\vec x \vdash \lambda x.\, e_1' \mathrel{R} e_2$; and $\vec x \vdash e_1\, e_2 \mathrel{R^H} e_3$ if $\vec x \vdash e_1 \mathrel{R^H} e_1'$, $\vec x \vdash e_2 \mathrel{R^H} e_2'$ and
  $\vec x \vdash e_1'\, e_2' \mathrel{R} e_3$.

**Lemma.**

1. If $e_1 \Downarrow_v \lambda x.\, e$ and $\emptyset \vdash e_1 \mathrel{(\lesssim_v)^H} e_2$, then $e_2 \Downarrow_v \lambda x.\, e'$ for some $e'$ with
   $\{x\} \vdash e \mathrel{(\lesssim_v)^H} e'$.
2. For every context $\vec x$ and all terms $e$ and $e'$ in context $\vec x$, $\vec x \vdash e \mathrel{(\lesssim_v)^H} e'$ if and only if
   $\vec x \vdash e \lesssim_v e'$. In particular, on closed terms $(\lesssim_v)^H$ coincides with $\lesssim_v$.

## Proof sketch

The open extension of $\lesssim_v$ is reflexive and transitive. It follows that $(\lesssim_v)^H$ is reflexive, contains the open extension of $\lesssim_v$ and is
closed under composition with it on the right. Since the
open extension is reflexive, $(\lesssim_v)^H$ is also compatible: it relates each variable of the context to itself and is preserved by abstraction and application. It is preserved when the context is extended. By induction on the Howe closure, $(\lesssim_v)^H$ is also substitutive for values: if
$\vec x, x \vdash t \mathrel{(\lesssim_v)^H} t'$ and $\emptyset \vdash v \mathrel{(\lesssim_v)^H} v'$ for closed values $v$ and $v'$, then
$\vec x \vdash t[v/x] \mathrel{(\lesssim_v)^H} t'[v'/x]$.

Part 1 is proved by induction on the derivation of $e_1 \Downarrow_v \lambda x.\, e$. If $e_1$ is $\lambda x.\, e$, the definition of the closure gives $e''$
with $\{x\} \vdash e \mathrel{(\lesssim_v)^H} e''$ and $\lambda x.\, e'' \lesssim_v e_2$. The simulation condition gives $e_2 \Downarrow_v \lambda x.\, e'$ with
$\{x\} \vdash e'' \lesssim_v e'$, and composition on the right gives the claim. If $e_1$ is an application, the induction hypotheses for the function, for the
argument and, by substitutivity, for the instantiated body are combined with the simulation condition in the same way.

For part 2, substitutivity and part 1 show that the restriction of $(\lesssim_v)^H$ to closed terms is an applicative simulation, so it is contained in
$\lesssim_v$. For terms in a context, substitute closed values for the variables one after the other. The converse inclusion is stated above.

## Sources

- A. M. Pitts, "Howe's method for higher-order languages", in D. Sangiorgi and J. Rutten (eds.), *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011, Chapter 5, <https://www.cl.cam.ac.uk/~amp12/papers/howmho/howmho.pdf>: Section 5.2 (call-by-value evaluation), Definitions 5.3.1 and 5.4.1, Section 5.5 (rules How1–How3, Lemmas 5.5.1 and 5.5.3, Lemma 5.5.4 and the proof of Theorem 5.5.5). Section 5.9 gives the call-by-name analogue (key lemma 5.78).
