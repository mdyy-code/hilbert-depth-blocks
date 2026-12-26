# Prior work on disjoint blocks

Literature note added 27 December 2026. This supplements the initial research draft.

- The exponent-one case is [Bălănescu and Cimpoeaş, Conjecture 3.4](https://arxiv.org/abs/2306.11015). Their two-block result already suffices to deduce this case by pairing even block sizes and multiplying the nonnegative series with the remaining individual blocks. A single block of arbitrary positive degree was handled by [Bruns, Krattenthaler and Uliczka, Theorem 1.2](https://arxiv.org/abs/1002.1400).
- The series in the greedy decomposition of Section 4 is also obtained from [Crupi and Ficarra, Corollary 2.4](https://arxiv.org/pdf/2208.02181#page=6). Take the alternating graded Betti sum and divide by the ambient polynomial ring denominator. A generator with last index $j$ and total spread $C$ contributes $z^d(1-z)^{j-1-C}/(1-z)^n$. Thus the series formula has a prior derivation. Our proof by counting gives a direct route to the coefficient distribution.
- The odd central moment principle has earlier formulations. In addition to Bélisle, see [Alsmeyer, Theorem 2](https://www.uni-muenster.de/Stochastik/alsmeyer/Publikationen/Problem234.pdf#page=2) for the discrete case and the historical discussion on the following page.
- For context on limitations of a first-coefficient bound, [Chen, Counterexample 3.1](https://arxiv.org/pdf/1308.3205#page=18) addresses the broader conjecture for stable ideals generated in a single degree. Our hypotheses on the factors are essential to the argument.

The main candidates for new results are the rational threshold for products with independent powers, rounding the total only once, and the theorem on mixed products of principal vector-spread Borel ideals on disjoint variables. No assertion of priority is made. The paper and Lean development are linked in the [README](README.md).
