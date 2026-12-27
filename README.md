# Occupancy from repeated surveys under heterogeneous detection

[Preprint](paper/occupancy.pdf) · [中文导读](README.zh.md) · [Replication guide](experiments/README.md) · [Verification record](verification.json)

A survey with no detections can mean absence, or repeated misses at an occupied site. What can repeated counts tell us when detection probabilities vary across sites?

We observe $n$ independent sites. At each site, $K$ visits have a common success probability $P$ and are independent given $P$. The target is $\Pr(P>0)$. This interpretation assumes that unoccupied sites cannot yield detections and every occupied site has positive detectability.

## Main results

* **A bound at every low probability.** Suppose $\Pr(P\le t\mid P>0)\le G(t)$, where $G$ is nondecreasing, equals one from one onward, and $G(2t)\le A G(t)$. With $H=K\min(K,\log(en))$, the minimax mean absolute and root mean square errors are of order $n^{-1/2}+G(1/H)$ up to factors depending on $A$. A single [count estimator](paper/risk.tex) attains both rates without knowing $G$. With an exactly known count law the worst diameter has order $G(1/K^2)$.
* **Prediction beyond the data.** For at least one success in $N>K$ attempts, the [bounds](paper/forecasts.tex) replace the tail term by $G(1/H)\exp(-cH/N)$ with different positive constants in the two exponents. A joint guarantee covers all longer horizons and infinity. This also concerns pass@$N$ when tasks are independent draws and attempts on each task have a fixed success probability and are conditionally independent. [Prior work](paper/background.tex) already gives exponential scales for unrestricted mixtures.
* **A bound at one threshold.** If at most a fraction $\eta$ of occupied sites have $P<a$, the supremum of the occupancy gap between two models with the same count law is $\eta+(1-\eta)\operatorname{sech}^2(K\operatorname{atanh}\sqrt a)$. For positive $\eta$ the supremum is approached but never attained. The [fixed-law results](paper/identify.tex) specify additional conditions on compatibility and endpoints.

## A three-visit illustration

In 191 complete mallard records from [unmarked 1.5.2](https://github.com/cran/unmarked/blob/1.5.2/man/mallard.Rd), 39 sites had at least one detection. Under a hypothetical threshold $a=0.10$ without exceptions, treating the empirical count law as exact gives an occupancy range of 22.04% to 32.69%. A conservative 95% outer interval spans 14.02% to 68.96% under the sampling assumptions. The threshold is a sensitivity parameter. Only eight aggregate counts enter the calculation. See the [example](paper/example.tex) for assumptions, missing observations and interpretation.

Rate optimality can coexist with poor finite-sample performance. With 1,000 sites, occupancy 0.6 and a conditional distribution function $\sqrt t$ on the unit interval, the [larger-degree rule](paper/degree.tex) before projection at 12 visits has RMSE 0.1954 versus 0.1497 for the simple detection proportion. At 256 visits the values are 0.03631 and 0.03670.

## Reproduction

Use Python 3.10 or newer with assertions enabled. All numerical scripts use only the standard library. For the proof checker use Lean 4.11.0 and a built [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/20c73142afa995ac9c8fb80a9bb585a55ca38308). Run from the repository root.

```sh
python check.py --lean /path/to/lean --mathlib /path/to/mathlib4

python -B experiments/mallard.py
python -B experiments/verify.py
python -B experiments/degree.py
python -B experiments/horizons.py
```

[Occupancy.lean](lean/Occupancy.lean) has 27 declaration checks. They include three-visit polynomial certificates, finite mixtures, a sharp hard-threshold pair, and a two-point risk inequality. The general minimax, extrapolation and arbitrary-degree identification proofs are in the paper. See [scope](paper/checks.tex).

With Lake use `lake update`, `lake exe cache get` and `lake env python check.py`. In [paper](paper/), run `pdflatex main.tex` until cross-references stabilize.

The paper is open for review. These checks do not establish priority or external peer review.

[Research index](https://github.com/vivilfollow925925-bit/eureka-research)
