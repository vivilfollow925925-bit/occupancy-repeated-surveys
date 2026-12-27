# Repeated surveys and heterogeneous detection

This directory reproduces the three-visit illustration and selected checks for *Occupancy from repeated surveys under heterogeneous detection*. The scripts use Python 3.10 or later with the standard library. All inputs are supplied as aggregate counts. The scripts make no network requests, require no installation and write their results to standard output. Run them in this directory with assertions enabled.

```sh
python -B mallard.py
python -B verify.py
python -B degree.py
python -B horizons.py
```

Compare the output with [mallard_results.txt](mallard_results.txt), [checks_results.txt](checks_results.txt), [degree_results.txt](degree_results.txt) and [horizons_results.txt](horizons_results.txt), respectively. A failed assertion stops the corresponding check. Line endings may vary by platform.

## Data provenance and aggregation

The input is the `mallard.y` repeated count matrix in [unmarked 1.5.2](https://github.com/cran/unmarked/tree/1.5.2). The [documentation](https://github.com/cran/unmarked/blob/1.5.2/man/mallard.Rd) cites [Kéry, Royle and Schmid (2005)](https://doi.org/10.1890/04-1120). See [Fiske and Chandler (2011)](https://www.jstatsoft.org/article/view/v043i10) for the package. The [package description](https://github.com/cran/unmarked/blob/1.5.2/DESCRIPTION) declares GPL version 3 or later. The dataset documentation does not list a separate data license. The original package, raw data, site identifiers, covariates and locations are omitted.

For provenance, the [source RData file](https://github.com/cran/unmarked/blob/1.5.2/data/mallard.RData) has 5,644 bytes and SHA-256 digest `d23f7cae05d8f98cb8cff8338319e7f387d27a25f7db6c98351709a4c3af4798`. The original matrix had 239 sites, three columns, and 58 missing entries. Discarding all 48 rows with any missing value left 191 complete records. For each retained site, replace each count by one if positive and zero otherwise, preserving the original column order. Pool identical histories.

| History | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Complete sites | 152 | 3 | 5 | 1 | 3 | 4 | 8 | 15 |

This yields 152, 11, 13 and 15 sites with zero through three detections. Missing visits are never recoded as nondetections. The scripts start from these pooled histories. They do not reprocess or validate the original file.

## Reading the output

In [mallard.py](mallard.py), `a` is the per-visit detection threshold and `eta` bounds the fraction of occupied sites below that threshold. Both are sensitivity parameters. The first four values after each parameter pair give the endpoints of the occupancy range and the occupied fraction among zero histories, treating the empirical count frequencies as exact. A supremum can be unattainable. The final four values give conservative 95% outer intervals under the stated survey model. Values are printed to six decimal places.

The code verifies the two-node extremizers and uses rational arithmetic for the moment bounds. Three nested binomial proportions describe the count probabilities. Each Clopper–Pearson tail receives probability 1/120. Endpoints are rounded outward to a grid of spacing $2^{-32}$. For each fixed polynomial the code takes the worst value over all eight vertices, then optimizes over the grid 0.01 through 1 in steps of 0.01. Upper certificates require $t\ge a$ in this implementation to keep their low-tail contribution nonnegative.

The exchangeability diagnostic enumerates permutations within the one- and two-detection groups via two multinomial distributions. It reports the inclusive upper-tail probability for the sum of their Pearson statistics. The test cannot establish the required assumptions. Interpretation requires closure, no false positives, strictly positive detectability at occupied sites, conditionally independent visits with a common site probability and independent identically distributed sites. Generalization beyond complete records would require assumptions about missingness.

## Numerical scope

[verify.py](verify.py) includes the adaptive estimator `estimate(K, counts)`. The function accepts integer detection counts from zero through `K`. The paper's tuning is intended for rate bounds and can be conservative at small sample sizes. The mallard intervals use the explicit three-visit certificates.

The adaptive check constructs coefficients from a cosine expansion and independently evaluates the defining Chebyshev recurrence. It checks 510 rational identities. Other checks cover 486 single-power identities, four exact soft-threshold examples approaching the upper endpoint, 10,500 polynomial grid and node combinations, a failing choice of upper tuning, and six binomial endpoints. The 50 matched pairs and nine total variation checks use floating point. All checks cover selected cases only.

[degree.py](degree.py) uses rational binomial mixture probabilities to compute pre-projection mean squared errors for 18 designs and laws. Its second calculation checks the expected loss directly. At small sample sizes correcting counts can increase error relative to the proportion with detections.

[horizons.py](horizons.py) compares the interpolation identity with exact propagation of a sequence of geometric waiting times for 30 rational node sets and 21 horizons per set. For the upper bound it computes random walk probabilities by recursion, then compares the Bernstein expansion against the trigonometric formula on 65 grid points for each of 24 designs. These latter checks use floating point and test the representation on the local interval, with absolute tolerance 1e-10. The small degrees are illustrative. Direct simulation of large prediction horizons is unnecessary for the proofs.
