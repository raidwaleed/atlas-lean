# One light, two switches: identifying Bernoulli probabilities

Let $\Theta$ be a set of parameters and $\Omega$ a measurable space. For every $\theta\in\Theta$ let $P_\theta$ be a probability measure on $\Omega$ and let $p(\theta),q(\theta)\in[0,1]$. Let $A,B:\Omega\to\{0,1\}$ be random variables (it is enough that, for every $\theta$, they are measurable up to a $P_\theta$-null set) that, for every $\theta$, are independent under $P_\theta$ and have the [Bernoulli laws](../../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md) with success probabilities $p(\theta)$ and $q(\theta)$. Put $Y=AB$. Then, for all $\theta,\theta'\in\Theta$:

1. the law of $Y$ is the same under $P_\theta$ and $P_{\theta'}$ if and only if $p(\theta)q(\theta)=p(\theta')q(\theta')$; in particular the law of $Y$ [identifies](identification-and-non-identification/is-identified-by.md) the product $pq$;
2. the law of $(A,Y)$ identifies $p$: if it is the same under $P_\theta$ and $P_{\theta'}$, then $p(\theta)=p(\theta')$;
3. if $p(\theta)>0$ and the law of $(A,Y)$ is the same under $P_\theta$ and $P_{\theta'}$, then $p(\theta)=p(\theta')$ and $q(\theta)=q(\theta')$;
4. if $p(\theta)=0$, then the law of $(A,Y)$ under $P_\theta$ is the point mass at $(0,0)$, whatever $q(\theta)$ is.

See [Identification interval for two possibly dependent switches](identification-interval-for-two-dependent-switches.md) for the same records without independence.

## Remarks

In these remarks the parameters are all pairs $(p,q)\in[0,1]^2$, and $A$ (the first switch), $B$ (the second switch) and $Y$ (the light) are as above. The remarks are not part of the formal statement.

### First record: the light alone

The light is on precisely for $(A,B)=(1,1)$. Independence gives $P(Y=1)=pq$, so $Y$ is Bernoulli with success probability $r=pq$. If $0<r<1$, the entire class of pairs giving this law is $(u,r/u)$ for $r\le u\le 1$. For $r=0$ the class consists of the two coordinate axes in the unit square; for $r=1$ it is just $(1,1)$. Neither coordinate is identifiable on the full square, since [equal laws with different values refute identification](identification-and-non-identification/not-is-identified-by-of-eq-of-ne.md), although both are determined at the last law.

Consider $(p,q)=(1/2,1/2)$ and $(1/4,1)$. Both give mass $1/4$ to one and $3/4$ to zero. For an ordered sample of $n$ independent, identically distributed (IID) records with $k$ ones, the [Bernoulli likelihood](../../likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/bernoulli-mle/bernoulli-likelihood-eq-pow.md) is $r^k(1-r)^{n-k}$. The two pairs therefore agree on **every** possible sample, not just the sample at hand. Even the infinite IID sequence has the same law: every finite cylinder probability agrees. Knowing $r$ exactly still leaves its whole class.

For example, with one success in four trials both pairs maximize the likelihood, since [the maximizing Bernoulli probability](../../likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/bernoulli-mle/bernoulli-likelihood-lt-of-ne.md) is $r=1/4$. A fitting routine can return one pair without identifying it. A prior may favor one pair over another; for these two possibilities their likelihood ratio is one, so the data cannot supply that preference.

### Second record: the first switch and the light

Fill in the observable cells before reading the last column. Why is the second row impossible, regardless of independence?

| $A$ | $Y$ | Probability under independence |
|---:|---:|---:|
| 0 | 0 | $1-p$ |
| 0 | 1 | $0$ |
| 1 | 0 | $p(1-q)$ |
| 1 | 1 | $pq$ |

The $A=1$ rows sum to $p$. If $p>0$, their last cell divided by that sum gives $q=P(Y=1\mid A=1)$. Thus equal joint laws force equal pairs there. The two pairs above now have different $(1,0)$ cell masses: $1/4$ and $0$. At $p=0$ all mass is at $(0,0)$, so the class is $\{0\}\times[0,1]$. The ratio is undefined, not an estimate of zero. Making $p$ small and positive makes informative trials rare; making it zero removes them from the model altogether.

Independence **between trials** is a separate assumption, used for the sample likelihood and not for this cell calculation.

Keep $p=P(A=1)$ and $q=P(B=1)$ but no longer assume the two switches are independent. The light still identifies $s=P(A=1,B=1)$, not in general $pq$. The augmented record still identifies $p$ and $s$, and $s/p=P(B=1\mid A=1)$ when $p>0$. Reading that conditional probability as the *marginal* $q$ was the step that needed independence.

To see what remains hidden, let $t=P(A=0,B=1)$. The augmented record cannot split its $(0,0)$ cell of mass $1-p$ by the value of $B$. Any $0\le t\le1-p$ gives the same $(A,Y)$ law, and $q=s+t$. Thus its possible values fill $[s,s+1-p]$. At $p=1$ the interval collapses because $Y=B$; at $p=0$ it is the full unit interval. 

## Sources

- Durham University, [*Probability 1*, Chapter 3, “Conditional probability and independence”](https://maths.dur.ac.uk/users/clare.wallace/Prob1/03-conditional.html#sec-secconditional), §3.1 (definition of conditional probability for positive conditioning mass) and §3.3 (independence of events). The two record laws follow by grouping the four binary cells.
- University of Western Ontario, [*Statistics 3858: Statistical Models, Parameter Space and Identifiability*](https://www.stats.uwo.ca/faculty/kulperger/SS3858/Handouts/Ch8-StatModels.pdf#page=1), Definition 1 and equation (1), including its discrete analogue (p. 1), and Definition 2 (p. 5): one marginal law specifies every IID sample law, and identifiability asks whether distinct parameters give distinct laws.
- Diana Cole, [*Identifiability*](https://www.kent.ac.uk/smsas/personal/djc24/DianaCole_Identifiability_Mexico2017.pdf#page=5), §§1.1 and 1.3–1.4, slides 5 and 8–10, for the product-only parameterization, likelihood ridge and prior information. The switch probabilities here are a worked example, not estimates from Cole's data.
