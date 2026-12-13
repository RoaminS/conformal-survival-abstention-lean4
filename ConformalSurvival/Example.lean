module
public import ConformalSurvival.Model
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

set_option maxHeartbeats 4000000

set_option maxHeartbeats 1600000 in
lemma demoCensus : Census demoP demoZ demoD demoG (1/6) := by
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [demoP]
  · norm_num [demoP, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [demoD, seen, demoZ, demoT]
  · intro i
    fin_cases i <;> norm_num [demoG]
  · intro h
    norm_num [avg, Fin.sum_univ_succ, demoD, seen, demoG, demoP, demoZ, demoT]
    ring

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
    risk demoP S (demoL 3) = 1/10 ∧ risk demoP S (demoL 3) ≤ 1/5 := by
  dsimp only
  refine ⟨demoCensus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => Or.inl rfl, by norm_num, by norm_num, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [demoH]
    · intro i _
      fin_cases i <;> norm_num [demoG, demoH, demoZ]
  all_goals
    norm_num [SelectiveE, Bit, Fin.forall_fin_succ, risk, avg, Fin.sum_univ_succ,
      demoL, miss, demoD, seen, demoE, demoS, demoT, demoP, demoZ, demoH, ipw]

end ConformalSurvival
end
