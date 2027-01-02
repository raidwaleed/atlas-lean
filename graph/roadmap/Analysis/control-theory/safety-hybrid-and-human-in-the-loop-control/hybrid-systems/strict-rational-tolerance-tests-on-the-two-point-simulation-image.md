# Strict rational tolerance tests on the two-point simulation image

Fix a rational tolerance $0 < \epsilon < \tfrac12$. The input consists of a
[linear stochastic hybrid system with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md),
a state $s$ with rational coordinates, a singleton set $B$ of target locations and a
rational number $p$. The system has five real variables and slopes in $\{1,2\}$.
Integers and rationals are encoded in binary. Let $r=\Pr_s(\mathsf F B)$ be the
probability of visiting $B$ at the initial state or after some finite number of steps.

For each such fixed $\epsilon$, the following [decision problem](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
is undecidable:

$$
|r-p| < \epsilon.
$$

This remains true with $p=1$ and with the system, state and target restricted to
outputs of the [two-counter simulation](counter-machines-simulated-by-stochastic-hybrid-systems.md),
where $r\in\{0,1\}$. The question asks for a yes or no answer about the supplied center,
not for a numerical approximation to $r$.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Reachability tests for a stochastic hybrid system](stochastic-reachability/reachability-tests-for-a-stochastic-hybrid-system.md), with tolerance fixed rather than supplied

## Proof depends on

- [The avoid-set membership test already decides nonhalting](the-avoid-set-membership-test-already-decides-nonhalting.md), on the simulation image
- [Two-counter machines are simulated almost surely by stochastic hybrid systems](counter-machines-simulated-by-stochastic-hybrid-systems.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- The strict tolerance reduction is derived here.
