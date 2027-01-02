# Robust Bayesian inference for set-identified models

When a structural parameter is only set-identified, the prior of the reduced-form parameter is proper, absolutely continuous and concentrated on the reduced forms the model generates, the reduced-form and parameter-of-interest maps are measurable, and the identified sets are closed, replacing the unrevisable conditional prior of the structural parameter given the reduced-form parameter by the class of all conditional priors supported on the identified set gives posterior lower and upper probabilities equal to the posterior probabilities that the random identified set lies in, or meets, the event of interest.

## Idea

The likelihood depends on the structural parameter only through the reduced-form parameter, so the sample carries no information that distinguishes structural parameters within one identified set. Allowing every conditional prior that respects the identified set turns the posterior of the reduced-form parameter into a distribution over identified sets, and robust posterior statements become statements about that random set.

## Statements

- [Posterior lower and upper probabilities as containment and hitting probabilities](posterior-lower-and-upper-probabilities.md)
- [Set-identified model with a reduced-form map](set-identified-model.md)
- [Identified sets and point identification](identified-sets-and-point-identification.md)
- [Multiple-prior class of a reduced-form prior](multiple-prior-class.md)
- [Posterior class of the parameter of interest](posterior-class-of-the-parameter-of-interest.md)
- [Conjugacy of posterior lower and upper probabilities](conjugacy-of-posterior-lower-and-upper-probabilities.md)

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>, Section 2 and Appendix A.
