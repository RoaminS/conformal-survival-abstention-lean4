module
public import ConformalSurvival.Model
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

lemma monoAvg {P F H : Ω → ℝ} (hp : IsProbDist P) (h : ∀ i, F i ≤ H i) :
    avg P F ≤ avg P H :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

lemma scaleAvg (P F : Ω → ℝ) (r : ℝ) :
    avg P (fun i => r * F i) = r * avg P F := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype Ω] in
lemma bitNN {S : Ω → ℝ} (h : Bit S) (i : Ω) : 0 ≤ S i := by
  rcases h i with e | e <;> simp [e]

lemma envelope {P S E L : Ω → ℝ} {a : ℝ} (hp : IsProbDist P)
    (he : SelectiveE P S E) (ha : 0 ≤ a) (h : ∀ i, S i = 1 → L i ≤ a * E i) :
    avg P (S * L) ≤ a * avg P S := by
  calc
    _ ≤ avg P (fun i => a * (S * E) i) := by
      apply monoAvg hp
      intro i
      rcases he.1 i with e | e
      · simp [e]
      · simpa [e] using h i e
    _ = _ := scaleAvg _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left he.2.2.2 ha

/-- A selected e-envelope controls the conditional mean. -/
theorem selective_conformal_erisk_control {P S E L : Ω → ℝ} {a : ℝ}
    (hp : IsProbDist P) (he : SelectiveE P S E) (ha : 0 < a) (_ha1 : a < 1)
    (_hl : ∀ i, 0 ≤ L i) (h : ∀ i, S i = 1 → L i ≤ a * E i) :
    risk P S L ≤ a := by
  exact (div_le_iff₀ he.2.1).2 (envelope hp he ha.le h)

/-- Universal inflation bound for unit-bounded losses. -/
theorem selection_inflation {P S L : Ω → ℝ} (hp : IsProbDist P)
    (hs : Bit S) (hm : 0 < avg P S) (hl : ∀ i, L i ∈ Set.Icc (0 : ℝ) 1) :
    risk P S L ≤ min 1 (avg P L / avg P S) := by
  apply le_min
  · apply (div_le_iff₀ hm).2
    rw [one_mul]
    apply monoAvg hp
    intro i
    rcases hs i with h | h <;> simp [h, (hl i).2]
  · apply div_le_div_of_nonneg_right _ hm.le
    apply monoAvg hp
    intro i
    rcases hs i with h | h <;> simp [h, (hl i).1]

/-- Attainment at every interior pair of marginal risk and acceptance rate. -/
theorem naive_selection_bias_sharpness (a p : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hp : 0 < p) (hp' : p < 1) :
    let P := extremal a p
    let S : Fin 4 → ℝ := ![1,1,0,0]
    let L : Fin 4 → ℝ := ![1,0,1,0]
    IsProbDist P ∧ avg P S = p ∧ avg P L = a ∧ risk P S L = min 1 (a / p) := by
  dsimp only
  constructor
  · constructor
    · intro i
      fin_cases i <;> simp [extremal] <;> grind
    · simp [extremal, Fin.sum_univ_succ]
      rcases le_total a p with h|h
      · rw [min_eq_left h, max_eq_right h]; ring
      · rw [min_eq_right h, max_eq_left h]; ring
  · simp [risk, avg, extremal, Fin.sum_univ_succ]
    rcases le_total a p with h|h
    · have h' : a / p ≤ 1 := (div_le_iff₀ hp).2 (by simpa using h)
      simp [min_eq_left h, h']
    · have h' : 1 ≤ a / p := (le_div_iff₀ hp).2 (by simpa using h)
      simp [min_eq_right h, hp.ne', h']

end ConformalSurvival
end
