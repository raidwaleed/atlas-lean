# A ReLU network runs a Turing machine in real time

There is an algorithm that takes the finite transition table, the start state and the blank symbol of a deterministic single-tape Turing machine $M$, with a tape that is infinite in both directions, and returns the tables of a [rational single-layer network](rational-single-layer-rnn.md) with [ReLU activation](hidden-states-of-a-single-layer-rnn.md) over $\{a\}$ and two of its neurons $i,j$ with the following properties. A step of $M$ replaces the scanned symbol and moves the head by $-1$, $0$ or $1$, and $M$ halts at a configuration for which the table has no entry.

1. All initial values $h_{-1}$ are $0$.
2. For every word $s\in\{a\}^*$ and every $0\le t\le|s|$,

$$
h_{s,t}(i)-h_{s,t}(j)=
\begin{cases}
1 & \text{if }M\text{ first halts on empty input after exactly }t\text{ steps},\\
0 & \text{otherwise}.
\end{cases}
$$

The network computes one step of $M$ at each time. As long as $M$ has not halted, linear functions of the hidden state $h_{s,t}$ give the configuration after $t$ steps: for every state and every triple of symbols a value $1$ or $0$ that tells whether they are the current state and the symbols left of, on and right of the scanned cell, and for each of the two remaining half-tapes $y_1,y_2,\dots$ the number $\sum_{n\ge1}2e(y_n)(2g)^{-n}$, where $g$ is the number of symbols and $e$ numbers them from $0$ to $g-1$ with $e=0$ for the blank.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here. For networks with saturated activation, the page on [the saturated network](saturated-rnn-halting-signal.md) gives the attribution of such a simulation to Siegelmann and Sontag (not read; unverified).
