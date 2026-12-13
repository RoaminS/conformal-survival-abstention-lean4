module
public import ConformalSurvival.Selection
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

lemma tailBound {P X Y : Ω → ℝ} {m : ℝ → ℝ} {l h : ℝ}
    (hp : IsProbDist P) (hm : TailModel P X Y m) (hl : l ≤ h)
    (pl : 0 < avg P (accept X l)) (ph : 0 < avg P (accept X h)) :
    risk P (accept X h) Y ≤ risk P (accept X l) Y := by
  unfold risk
  rw [hm.2 h, hm.2 l]
  let r := avg P (accept X h * (m ∘ X)) / avg P (accept X h)
  have hr : r ≤ m h := by
    apply (div_le_iff₀ ph).2
    rw [← scaleAvg]
    apply monoAvg hp
    intro i
    by_cases hi : h ≤ X i
    · simpa [accept, hi] using hm.1 hi
    · simp [accept, hi]
  have aux : avg P (accept X h * (m ∘ X)) + r * avg P (accept X l) ≤
      avg P (accept X l * (m ∘ X)) + r * avg P (accept X h) := by
    rw [← scaleAvg, ← scaleAvg]
    unfold avg
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp.1 i)
    by_cases hi : h ≤ X i
    · simp [accept, hi, hl.trans hi]
    · by_cases hi' : l ≤ X i
      · simpa [accept, hi, hi'] using hr.trans (hm.1 (le_of_not_ge hi))
      · simp [accept, hi, hi']
  have he : r * avg P (accept X h) = avg P (accept X h * (m ∘ X)) :=
    div_mul_cancel₀ _ ph.ne'
  rw [he, add_comm _ (avg P (accept X h * (m ∘ X)))] at aux
  exact (le_div_iff₀ pl).2 (le_of_add_le_add_left aux)

/-- Thresholding lowers both means when both regressions are antitone. -/
theorem abstention_risk_tradeoff_monotonicity {P X L W : Ω → ℝ} {m n : ℝ → ℝ}
    {l h : ℝ} (hp : IsProbDist P) (hl : l ≤ h)
    (pl : 0 < avg P (accept X l)) (ph : 0 < avg P (accept X h))
    (hm : TailModel P X L m) (hn : TailModel P X W n) :
    risk P (accept X h) L ≤ risk P (accept X l) L ∧
    risk P (accept X h) W ≤ risk P (accept X l) W := by
  exact ⟨tailBound hp hm hl pl ph, tailBound hp hn hl pl ph⟩

lemma alertMarkov {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    (if 1 / a ≤ k then (1 : ℝ) else 0) ≤ a * k := by
  split
  · next h => rw [mul_comm]; exact (div_le_iff₀ ha).mp h
  · exact mul_nonneg ha.le hk

/-- Finite optional stopping for locally fair factors, starting at capital k. -/
theorem online_selective_survival_anytime (t : OnlineSurvTree) {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (ht : Fair t) : alert a k t ≤ a * k := by
  induction t generalizing k with
  | leaf => exact alertMarkov ha hk
  | fork stop p u v l r il ir =>
    obtain ⟨hp, hp', hu, hv, hav, hl, hr⟩ := ht
    cases stop
    · simp only [alert, Bool.false_eq_true, ite_false]
      calc
        _ ≤ p * (a * (k * u)) + (1 - p) * (a * (k * v)) :=
          add_le_add (mul_le_mul_of_nonneg_left (il (mul_nonneg hk hu) hl) hp)
            (mul_le_mul_of_nonneg_left (ir (mul_nonneg hk hv) hr) (sub_nonneg.mpr hp'))
        _ = a * k * (p * u + (1 - p) * v) := by ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ha.le hk) hav
    · simpa [alert] using (alertMarkov ha hk)

/-- Selected IPCW loss normalized by its budget gives a fair one-step factor. -/
theorem survival_factor_valid {P L H : Ω → ℝ} (s d : Ω → Bool) {r : ℝ}
    (hp : IsProbDist P) (hr : 0 < r)
    (hl : ∀ i, 0 ≤ L i) (hh : ∀ i, 0 < H i)
    (hb : avg P (fun i => if s i then (if d i then L i / H i else 0) else 0) ≤
      r * avg P (fun i => if s i then 1 else 0)) :
    (∀ i, 0 ≤ factor (s i) (d i) (L i) (H i) r) ∧
    avg P (fun i => factor (s i) (d i) (L i) (H i) r) ≤ 1 := by
  constructor
  · intro i
    have := hl i
    have := hh i
    unfold factor
    split_ifs <;> positivity
  · let S : Ω → ℝ := fun i => if s i then 1 else 0
    let Y : Ω → ℝ := fun i => if s i then (if d i then L i / H i else 0) else 0
    have eq : avg P (fun i => factor (s i) (d i) (L i) (H i) r) =
        (∑ i, P i) - avg P S + avg P Y / r := by
      unfold avg
      rw [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases hs : s i <;> cases hd : d i <;> simp [factor, S, Y, hs, hd]
      all_goals ring
    rw [eq, hp.2]
    have h : avg P Y / r ≤ avg P S := (div_le_iff₀ hr).2 (by rw [mul_comm]; exact hb)
    linarith

end ConformalSurvival
end
