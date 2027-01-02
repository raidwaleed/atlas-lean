# One counter instruction in five increasing variables

Use five nonnegative real variables $r,x_1,x_2,y,z$ and write $c_i=x_i-r$, $u=y-r$ and $b=z-r$. Encode two natural numbers $N_1,N_2$ by

$$0<b\le 1/8,\qquad |c_i-N_i|+2b\le 1/4\quad(i=1,2),$$

without a condition on $u$. For each increment or conditional decrement of a two-register Minsky program there is an effectively specified finite block in the linear stochastic hybrid model with exponential delays. It uses slopes one and two, no resets, and a unique enabled edge everywhere. From any such encoding it exits almost surely in finitely many steps. On every completed passage it selects the prescribed successor label and encodes the updated counters with $0<b'<b/2$. The error in the **change** of each counter difference is less than $b$.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Steering a clock difference into an open interval](steering-a-clock-difference-into-an-open-interval.md): first move the auxiliary difference alone, then, when required, move it together with one counter difference. Each target uses only frozen differences and rational constants.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): there are only finitely many calls in a block, and the nonexit event for each entered call is null even at a history-dependent entry.

## Expansion

At the instruction label give all five variables slope one. An increment chooses $s=1$. For a conditional decrement of counter $i$, the guards $2c_i<1$ and $2c_i\ge1$ choose $s=0$ and $s=-1$, respectively. Indeed zero gives $c_i\le1/4$, while a positive integer gives $c_i\ge3/4$. Keep the branch and its successor in the finite control.

For $s\ne0$, steer $u$ alone into $(0,b)$, then steer $u$ into $(s,s+b)$ with $c_i$ in its group. Keep $b$ and the other counter difference fixed. If the two exit values of $u$ are $v$ and $w$, the net change of $c_i$ is $w-v$, so $|(w-v)-s|<b$. Even arbitrarily large excursions cancel in this subtraction. For $s=0$ omit both moves.

On every branch, steer $u$ alone into $(0,b/2)$, then steer $b$ alone into $(0,u)$, keeping both counter differences fixed. This gives $0<2b'<b$. For each counter the new absolute error is at most the old one plus $b$, so adding $2b'$ gives at most the old error plus $2b$. This proves the invariant without assuming accumulated rounding errors decrease. The five variables themselves never decrease; only their differences can do so.

## Sources

- The result is derived here.
