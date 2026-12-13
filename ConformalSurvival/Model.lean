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

end ConformalSurvival
end
