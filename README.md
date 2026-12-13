# Selective Conformal Risk Control and Estimated-Censoring Survival Bounds (Lean 4)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of **16 comparator-checked theorems** (`ConformalSurvival.*`, `SafeSurv-SCRC`) for finite-law selective conformal risk control, discrete set-preserving $p$-to-$e$ calibration, inverse-probability-of-censoring-weighted (IPCW) survival analysis with estimated censoring propensities, and finite-tree online optional stopping.

## Main Formalized Contributions (4 Primary Theorems)

1. **Sharp Separation Under Estimated Censoring (`ConformalSurvival.estimated_censoring_finite_sample_bound`, `ConformalSurvival.latent_failure_bound`)**:
   Under finite-law coarsening `Census P z D G c` ($0 < c \le G(z) \le 1$, $\mathbb{E}[D h(z)] = \mathbb{E}[G(z) h(z)]$), arbitrary positive estimator $H > 0$, binary exceptional set $A$ covering all violations $q H > G(z)$ (`ApproxG (G ∘ z) H A q`, $0 < q \le 1$), and bounded latent loss $L(z) \in [0, B]$ ($B \ge 0$), the formalization distinguishes two exact finite-sample regimes when $H$ may depend arbitrarily on censoring $D$ and outcomes $T$:
   - **General dependent failure event** ($\mathbb{E}[A] \le \delta$):
     $$\mathbb{E}[L(z)] \;\le\; \frac{\mathbb{E}[D L(z) / H]}{q} + B\,\frac{\delta}{c}.$$
   - **Latent-measurable failure envelope** ($A = \mathrm{bad} \circ z$ with $\mathbb{E}[\mathrm{bad}(z)] \le \delta$):
     $$\mathbb{E}[L(z)] \;\le\; \frac{\mathbb{E}[D L(z) / H]}{q} + B\,\delta.$$
   Without the extra latent-measurability or $(D/G)$-weighting condition, the simple $B\delta$ penalty is false in general: `deliverable/test_conformal_survival.py` verifies the exact rational counterexample ($F = B = q = 1$, $G = 1/5$, $H = 1$ on $D = 1$ and $H = G$ otherwise, giving observed IPCW mean $1/5$ and $\delta = 1/5$ yet $\mathbb{E}[F] = 1 > 2/5$).

2. **Joint Selective & Estimated-Censoring Risk Control (`ConformalSurvival.joint_selective_censored_risk_bound`)**:
   Unifies binary abstention/selection `S : Z → ℝ` ($\mathbb{E}[S(z)] > 0$), estimated-censoring IPCW, a selective e-value envelope (`SelectiveE P (S ∘ z) E`, $\mathrm{ipw}(D, H, L \circ z) \le r E$ on $S(z) = 1$, $r \ge 0$), and a **$(D/G)$-weighted conditional failure budget** $\mathbb{E}[\mathrm{ipw}(D, G \circ z, (S \circ z) A)] \le \delta\,\mathbb{E}[S(z)]$: whenever $r/q + B\delta \le a$, the true conditional risk among accepted cases satisfies
   $$\operatorname{risk}(P, S \circ z, L \circ z) \;\le\; a.$$
   An ordinary conditional failure probability $d$ implies this budget with $\delta = d/c$, or $\delta = d$ for a latent-measurable failure envelope.

3. **Concrete 5-Atom Existential Separation Witness (`ConformalSurvival.safesurv_dominates_naive_baselines`)**:
   On a single 5-atom finite law (`demoP = ![1/40, 5/40, 2/40, 12/40, 20/40]`, $c = 1/6$, $q = 4/5$, $A \equiv 0$), threshold $b = 5$ satisfies marginal risk $1/5$, apparent observed error per accepted case $3/20$, and observed-only conditional risk $1/5$, yet suffers true conditional risk **$2/5$** ($2\times$ target) among accepted cases; the SafeSurv-certified threshold $b = 3$ achieves true accepted risk **$1/10 \le 1/5$** (`r = 4/25`, `r/q = 1/5`). This is an existential separation witness between two thresholds on one law, not a claim of universal dominance over plug-in estimators.

## Supporting Structural Lemmas (12 Comparator Declarations)

Motivated by Vovk & Wang (2021), Angelopoulos et al. (ICLR 2024), Candès, Lei, & Ren (JRSS B 2023), Davidov et al. (ICLR 2025), Gauthier, Bach, & Jordan (2025), and Xu, Guo, & Wei (2025), the repository also certifies 12 supporting finite-law results:

- **Selective risk envelopes & bias sharpness** (`Selection.lean`): `selective_conformal_erisk_control`, `selection_inflation`, `naive_selection_bias_sharpness` (explicit 4-atom extremal law attaining $\min(1, a/p)$ for every $a, p \in (0, 1)$).
- **Discrete set-preserving $p$-to-$e$ calibration** (`GridProof.lean`): `superuniform_calibration`, `set_preserving_calibrator_admissibility`, `calibrator_pareto_dominance` (uniqueness of `stepE a` on grid $U$ for $a \in U$), and `two_threshold_impossibility` (no single calibrator hits two distinct grid targets $a < b$ tightly).
- **Exact finite IPCW identity & lower survival control** (`Censoring.lean`): `ipcw_censored_survival_validity`, `lower_survival_control` (event ties $T \le C$ retained, strict violation $T < b$).
- **Abstention tradeoff & finite-tree optional stopping** (`Online.lean`): `abstention_risk_tradeoff_monotonicity` (antitone upper-tail regressions lower both risk and mean width at fixed rules), `survival_factor_valid` (abstention holds wealth $1$, acceptance bets on normalized IPCW loss), and `online_selective_survival_anytime` (alert probability $\le a k$ at stopping rule on any locally fair finite binary tree `OnlineSurvTree`).

## Scope, Synthetic Benchmark, and Honesty Notes

- **Lean verification scope**: All 16 comparator declarations (`comparator.json`) concern finite probability laws. They do **not** certify predictor training, general Kaplan–Meier or Cox convergence, i.i.d. split-calibration exchangeability, the Chebyshev pilot margin, or the Python code.
- **Synthetic oncology illustration (`deliverable/benchmark_oncology_survival.py`)**: Uses strictly synthetic stratified data (`seed=193`, $n = 10{,}000$ per split, $\alpha = 1/5$, $\delta = 1/50$, reverse Kaplan–Meier pilot of $50{,}000$ cases per accepted stratum, $6{,}594$ accepted test cases including $2{,}602$ censored): naive lower bound `13` (`31.5%` population risk), IPCW plug-in `10` (`19.0%`), SafeSurv-SCRC `7` (`12.0%`). Note that the plug-in method also meets the $20\%$ target on this synthetic instance, and the stratum-0 CDF at `7` was tuned from `38%` to `33%` after an initial check so that all three methods pick distinct thresholds. **No human clinical data or clinical validation is claimed.**
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `ConformalSurvival.lean`, `ConformalSurvival/*.lean`). `Challenge.lean` intentionally contains **16 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (16 declarations)
lake comparator --config comparator.json

# 3. Run standalone exact-Fraction tests (6 groups, 27 adversarial mutations) and synthetic benchmark
python3 -B deliverable/test_conformal_survival.py
python3 -B deliverable/benchmark_oncology_survival.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Standalone exact-`Fraction` certificate engine, 27-mutation test suite, and synthetic benchmark in [`deliverable/`](deliverable/)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
