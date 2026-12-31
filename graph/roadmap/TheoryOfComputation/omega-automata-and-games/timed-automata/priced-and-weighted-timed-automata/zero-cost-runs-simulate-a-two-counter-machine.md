# Zero-cost runs of a priced timed automaton simulate a two-counter machine

There is a computable map that sends every two-counter machine $M$, a finite list of instructions that increment a counter, decrement a counter or go elsewhere if it is $0$, or halt, to a [priced timed automaton](priced-timed-automata-with-nonlinear-prices.md) $\mathcal A_M$ with three clocks $x,y,w$ and two of its locations $\ell,\ell'$, with the following properties.

1. Every edge of $\mathcal A_M$ has price $0$, no location has an invariant, every guard is empty or of the form $x\le1$, $x=1$, $y\le1$ or $y=1$, and the price of waiting $t$ time units in a location entered with clock values $x,y,w$ is the square of a polynomial of degree at most one in $x,y,w,t$ with rational coefficients.
2. $\mathcal A_M$ has a run of cost $0$ from $\ell$, with all clocks $0$, to $\ell'$ if and only if $M$ halts when started with both counters at $0$.

A configuration of $M$ with counter values $c$ and $d$ is coded by clock values $(x,y,w)=(2^{-c}+2^{-d},\,2^{-d},\,0)$ at the location of its instruction.

## Depends on

- [Priced timed automata with nonlinear prices](priced-timed-automata-with-nonlinear-prices.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for two-counter machines

## Proof depends on

- [Updating two encoded numbers at zero cost in a priced timed automaton with three clocks](updating-two-encoded-counters-at-zero-cost.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
