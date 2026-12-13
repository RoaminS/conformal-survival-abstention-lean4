module
public import Mathlib
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

/-- Probability weights on a finite sample space. -/
def IsProbDist (P : Ω → ℝ) : Prop := (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1

/-- Finite expectation. -/
def avg (P Y : Ω → ℝ) : ℝ := ∑ i, P i * Y i

/-- Indicator-valued function. -/
def Bit (S : Ω → ℝ) : Prop := ∀ i, S i = 0 ∨ S i = 1

/-- Loss curves antitone in conservatism. -/
def LossFamily (L : ℝ → Ω → ℝ) (B : ℝ) : Prop :=
  (∀ t i, L t i ∈ Set.Icc 0 B) ∧ ∀ i, Antitone (fun t => L t i)

/-- Conditional mean on selected cases, used only with positive denominator. -/
def risk (P S L : Ω → ℝ) : ℝ := avg P (S * L) / avg P S

/-- E-value valid under the selected law. -/
def SelectiveE (P S E : Ω → ℝ) : Prop :=
  Bit S ∧ 0 < avg P S ∧ (∀ i, 0 ≤ E i) ∧ avg P (S * E) ≤ avg P S

/-- Four joint masses in order 11, 10, 01, 00. -/
def extremal (a p : ℝ) : Fin 4 → ℝ :=
  ![min a p, p - min a p, a - min a p, 1 - max a p]

/-- Prefix mass through u, ties included. -/
def pref (U : Finset ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ v ∈ U, if v ≤ u then w v else 0

/-- Right endpoints of cells with strictly positive lengths w. -/
def Grid (U : Finset ℝ) (w : ℝ → ℝ) : Prop :=
  1 ∈ U ∧ ∀ u ∈ U, 0 < u ∧ u ≤ 1 ∧ 0 < w u ∧ pref U w u = u

/-- Super-uniform probability mass on U. -/
def IsSuperUniform (U : Finset ℝ) (m : ℝ → ℝ) : Prop :=
  (∑ u ∈ U, m u) = 1 ∧ ∀ u ∈ U, 0 ≤ m u ∧ pref U m u ≤ u

/-- Weighted finite calibration cost. -/
def cost (U : Finset ℝ) (w f : ℝ → ℝ) : ℝ := ∑ u ∈ U, w u * f u

/-- Antitone p-to-e map with unit budget. -/
def Cal (U : Finset ℝ) (w f : ℝ → ℝ) : Prop :=
  (∀ u ∈ U, 0 ≤ f u) ∧ AntitoneOn f (↑U : Set ℝ) ∧ cost U w f ≤ 1

/-- Single-target calibrator. -/
def stepE (a u : ℝ) : ℝ := if u ≤ a then 1 / a else 0

/-- Event observed by censoring time, with event ties retained. -/
def seen (T C : Ω → ℝ) (i : Ω) : ℝ := if T i ≤ C i then 1 else 0

/-- Lower survival bound violation. -/
def miss (T b : Z → ℝ) (x : Z) : ℝ := if T x < b x then 1 else 0

/-- Inverse observation weighting with denominator H. -/
def ipw (D H L : Ω → ℝ) (i : Ω) : ℝ := D i * L i / H i

/-- Finite conditional mean of D given latent state z, with positivity. -/
def Census (P : Ω → ℝ) (z : Ω → Z) (D : Ω → ℝ) (G : Z → ℝ) (c : ℝ) : Prop :=
  IsProbDist P ∧ Bit D ∧ 0 < c ∧ (∀ x, c ≤ G x ∧ G x ≤ 1) ∧
  ∀ h : Z → ℝ, avg P (D * (h ∘ z)) = avg P ((G * h) ∘ z)

/-- Exceptional set A covers all violations of the relative lower bound. -/
def ApproxG (g H A : Ω → ℝ) (q : ℝ) : Prop :=
  Bit A ∧ 0 < q ∧ q ≤ 1 ∧ (∀ i, 0 < H i) ∧ ∀ i, A i = 0 → q * H i ≤ g i

/-- Accept at scores at least t. -/
def accept (X : Ω → ℝ) (t : ℝ) (i : Ω) : ℝ := if t ≤ X i then 1 else 0

/-- Antitone regression reproducing all upper-tail totals. -/
def TailModel (P X Y : Ω → ℝ) (m : ℝ → ℝ) : Prop :=
  Antitone m ∧ ∀ t, avg P (accept X t * Y) = avg P (accept X t * (m ∘ X))

/-- Abstention holds wealth, acceptance bets on the observed weighted loss. -/
def factor (s d : Bool) (l h r : ℝ) : ℝ :=
  if s then (if d then l / h / r else 0) else 1

/-- A finite adaptive binary experiment. Stop is decided before the branch. -/
inductive OnlineSurvTree where
  | leaf
  | fork (stop : Bool) (p u v : ℝ) (left right : OnlineSurvTree)

/-- Local nonnegative factors with conditional mean at most one. -/
def Fair : OnlineSurvTree → Prop
  | .leaf => True
  | .fork _ p u v l r => 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧
      p * u + (1 - p) * v ≤ 1 ∧ Fair l ∧ Fair r

/-- Probability of reaching the alert level at the specified stopping rule. -/
def alert (a k : ℝ) : OnlineSurvTree → ℝ
  | .leaf => if 1 / a ≤ k then 1 else 0
  | .fork stop p u v l r => if stop then (if 1 / a ≤ k then 1 else 0)
      else p * alert a (k * u) l + (1 - p) * alert a (k * v) r

/-- Five-atom law for the separation example. -/
def demoP : Fin 5 → ℝ := ![1/40, 5/40, 2/40, 12/40, 20/40]
/-- Latent strata with the first two atoms pooled. -/
def demoZ : Fin 5 → Fin 4 := ![0,0,1,2,3]
/-- Survival time by stratum. -/
def demoT : Fin 4 → ℝ := ![4,2,9,9]
/-- Event indicator reconstructed from censoring times. -/
def demoD := seen (demoT ∘ demoZ) ![10,1,10,10,10]
/-- True observation probabilities. -/
def demoG : Fin 4 → ℝ := ![1/6,1,1,1]
/-- Estimated observation probabilities. -/
def demoH : Fin 5 → ℝ := ![1/5,1/5,1,1,1]
/-- Acceptance rule by stratum. -/
def demoS : Fin 4 → ℝ := ![1,1,1,0]
/-- Error at constant lower bound b. -/
def demoL (b : ℝ) := miss demoT (fun _ => b) ∘ demoZ
/-- Selected certificate for the conservative bound. -/
def demoE (i : Fin 5) : ℝ := 25/4 * demoL 3 i

/-- A selected e-envelope controls the conditional mean. -/
theorem selective_conformal_erisk_control {P S E L : Ω → ℝ} {a : ℝ}
    (hp : IsProbDist P) (he : SelectiveE P S E) (ha : 0 < a) (_ha1 : a < 1)
    (_hl : ∀ i, 0 ≤ L i) (h : ∀ i, S i = 1 → L i ≤ a * E i) :
    risk P S L ≤ a := by sorry

/-- Universal inflation bound for unit-bounded losses. -/
theorem selection_inflation {P S L : Ω → ℝ} (hp : IsProbDist P)
    (hs : Bit S) (hm : 0 < avg P S) (hl : ∀ i, L i ∈ Set.Icc (0 : ℝ) 1) :
    risk P S L ≤ min 1 (avg P L / avg P S) := by sorry

/-- Attainment at every interior pair of marginal risk and acceptance rate. -/
theorem naive_selection_bias_sharpness (a p : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hp : 0 < p) (hp' : p < 1) :
    let P := extremal a p
    let S : Fin 4 → ℝ := ![1,1,0,0]
    let L : Fin 4 → ℝ := ![1,0,1,0]
    IsProbDist P ∧ avg P S = p ∧ avg P L = a ∧ risk P S L = min 1 (a / p) := by sorry

/-- Budget on exact cell lengths suffices for every super-uniform mass. -/
theorem superuniform_calibration {U : Finset ℝ} {w m f : ℝ → ℝ}
    (hg : Grid U w) (hm : IsSuperUniform U m) (hf : Cal U w f) :
    cost U m f ≤ 1 := by sorry

/-- Every strict e-acceptance set is exactly a p-tail with cutoff at most a. -/
theorem set_preserving_calibrator_admissibility {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a : ℝ} (ha : 0 < a) (_ha' : a < 1) :
    ∃ t ∈ insert (0 : ℝ) U, 0 ≤ t ∧ t ≤ a ∧ ∀ u ∈ U, (f u < 1 / a ↔ t < u) := by sorry

/-- Unique optimizer on the grid, characterized by rejection of the target itself. -/
theorem calibrator_pareto_dominance {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a : ℝ} (ha : a ∈ U) :
    Cal U w (stepE a) ∧ (∀ u ∈ U, (stepE a u < 1 / a ↔ a < u)) ∧
    (1 / a ≤ f a ↔ ∀ u ∈ U, f u = stepE a u) := by sorry

/-- Two distinct grid targets cannot both be tight. -/
theorem two_threshold_impossibility {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a < b) (h : 1 / a ≤ f a) : f b < 1 / b := by sorry

variable {P D H A : Ω → ℝ} {z : Ω → Z} {G L : Z → ℝ} {c q B δ a : ℝ}

/-- Exact inverse weighting of every latent loss. -/
theorem ipcw_censored_survival_validity (hc : Census P z D G c) (F : Z → ℝ) :
    avg P (ipw D (G ∘ z) (F ∘ z)) = avg P (F ∘ z) := by sorry

/-- A weighted budget controls strict lower-bound violations with observed ties. -/
theorem lower_survival_control {T b : Z → ℝ} {C : Ω → ℝ}
    (hc : Census P z (seen (T ∘ z) C) G c)
    (h : avg P (ipw (seen (T ∘ z) C) (G ∘ z) (miss T b ∘ z)) ≤ a) :
    avg P (miss T b ∘ z) ≤ a := by sorry

/-- Fully dependent estimate and exceptional set, with ordinary failure probability. -/
theorem estimated_censoring_finite_sample_bound (hc : Census P z D G c)
    (hh : ApproxG (G ∘ z) H A q) (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B)
    (hb : 0 ≤ B) (hd : avg P A ≤ δ) :
    avg P (L ∘ z) ≤ avg P (ipw D H (L ∘ z)) / q + B * (δ / c) := by sorry

/-- No positivity penalty on the error probability for a latent failure envelope. -/
theorem latent_failure_bound {bad : Z → ℝ} (hc : Census P z D G c)
    (hh : ApproxG (G ∘ z) H (bad ∘ z) q) (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B)
    (hb : 0 ≤ B) (hd : avg P (bad ∘ z) ≤ δ) :
    avg P (L ∘ z) ≤ avg P (ipw D H (L ∘ z)) / q + B * δ := by sorry

/-- Selected IPCW e-envelope with a weighted conditional failure budget. -/
theorem joint_selective_censored_risk_bound {S : Z → ℝ} {E : Ω → ℝ} {r : ℝ}
    (hc : Census P z D G c) (hh : ApproxG (G ∘ z) H A q)
    (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B) (hb : 0 ≤ B) (hs : Bit S)
    (he : SelectiveE P (S ∘ z) E) (hr : 0 ≤ r)
    (henv : ∀ i, (S ∘ z) i = 1 → ipw D H (L ∘ z) i ≤ r * E i)
    (hd : avg P (ipw D (G ∘ z) ((S ∘ z) * A)) ≤ δ * avg P (S ∘ z))
    (hadj : r / q + B * δ ≤ a) :
    risk P (S ∘ z) (L ∘ z) ≤ a := by sorry

/-- Thresholding lowers both means when both regressions are antitone. -/
theorem abstention_risk_tradeoff_monotonicity {P X L W : Ω → ℝ} {m n : ℝ → ℝ}
    {l h : ℝ} (hp : IsProbDist P) (hl : l ≤ h)
    (pl : 0 < avg P (accept X l)) (ph : 0 < avg P (accept X h))
    (hm : TailModel P X L m) (hn : TailModel P X W n) :
    risk P (accept X h) L ≤ risk P (accept X l) L ∧
    risk P (accept X h) W ≤ risk P (accept X l) W := by sorry

/-- Finite optional stopping for locally fair factors, starting at capital k. -/
theorem online_selective_survival_anytime (t : OnlineSurvTree) {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (ht : Fair t) : alert a k t ≤ a * k := by sorry

/-- Selected IPCW loss normalized by its budget gives a fair one-step factor. -/
theorem survival_factor_valid {P L H : Ω → ℝ} (s d : Ω → Bool) {r : ℝ}
    (hp : IsProbDist P) (hr : 0 < r)
    (hl : ∀ i, 0 ≤ L i) (hh : ∀ i, 0 < H i)
    (hb : avg P (fun i => if s i then (if d i then L i / H i else 0) else 0) ≤
      r * avg P (fun i => if s i then 1 else 0)) :
    (∀ i, 0 ≤ factor (s i) (d i) (L i) (H i) r) ∧
    avg P (fun i => factor (s i) (d i) (L i) (H i) r) ≤ 1 := by sorry

/-- A common law separates marginal and observed-only acceptance from safe control. -/
theorem safesurv_dominates_naive_baselines :
    let S := demoS ∘ demoZ
    Census demoP demoZ demoD demoG (1/6) ∧
    ApproxG (demoG ∘ demoZ) demoH 0 (4/5) ∧
    avg demoP (demoL 5) = 1/5 ∧
    risk demoP S (demoD * demoL 5) = 3/20 ∧
    risk demoP (S * demoD) (demoL 5) = 1/5 ∧
    risk demoP S (demoL 5) = 2/5 ∧
    SelectiveE demoP S demoE ∧
    (∀ i, ipw demoD demoH (demoL 3) i ≤ 4/25 * demoE i) ∧
    risk demoP S (demoL 3) = 1/10 ∧ risk demoP S (demoL 3) ≤ 1/5 := by sorry

end ConformalSurvival
end
