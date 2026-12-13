module
public import ConformalSurvival.Model
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

lemma prefixCompare (U : Finset ℝ) (m w f : ℝ → ℝ)
    (hc : ∀ u ∈ U, pref U m u ≤ pref U w u)
    (hn : ∀ u ∈ U, 0 ≤ f u) (hf : AntitoneOn f (↑U : Set ℝ)) :
    cost U m f ≤ cost U w f := by
  induction U using Finset.strongInductionOn generalizing f with
  | _ U ih =>
    by_cases h : U.Nonempty
    · let b := U.max' h
      have hb : b ∈ U := max'_mem _ _
      have top : ∀ x ∈ U, x ≤ b := fun x hx => le_max' U x hx
      have total (v : ℝ → ℝ) : pref U v b = ∑ x ∈ U, v x :=
        sum_congr rfl fun x hx => by simp [top x hx]
      have ht := hc b hb
      rw [total, total] at ht
      let g := fun x => f x - f b
      have decomp (v : ℝ → ℝ) :
          cost U v f = cost (U.erase b) v g + (∑ x ∈ U, v x) * f b := by
        have hz : cost (U.erase b) v g = cost U v g := by
          unfold cost
          simpa only [show v b * g b = 0 by simp [g], add_zero] using
            (Finset.sum_erase_add U (fun x => v x * g x) hb)
        rw [hz]
        simp [cost, g, mul_sub, sum_sub_distrib, sum_mul]
      rw [decomp m, decomp w]
      apply add_le_add _ (mul_le_mul_of_nonneg_right ht (hn b hb))
      apply ih _ (erase_ssubset hb)
      · intro u hu
        obtain ⟨hne, hu'⟩ := mem_erase.mp hu
        have hu'' := lt_of_le_of_ne (top u hu') hne
        have eq (v : ℝ → ℝ) : pref (U.erase b) v u = pref U v u := by
          unfold pref
          simpa only [show (if b ≤ u then v b else 0) = 0 by simp [hu''.not_ge], add_zero] using
            (Finset.sum_erase_add U (fun x => if x ≤ u then v x else 0) hb)
        rw [eq, eq]
        exact hc u hu'
      · intro u hu
        have hu' := (mem_erase.mp hu).2
        exact sub_nonneg.mpr (hf hu' hb (top u hu'))
      · intro u hu v hv huv
        exact sub_le_sub (hf (mem_erase.mp hu).2 (mem_erase.mp hv).2 huv) le_rfl
    · simp [cost, not_nonempty_iff_eq_empty.mp h]

/-- Budget on exact cell lengths suffices for every super-uniform mass. -/
theorem superuniform_calibration {U : Finset ℝ} {w m f : ℝ → ℝ}
    (hg : Grid U w) (hm : IsSuperUniform U m) (hf : Cal U w f) :
    cost U m f ≤ 1 := by
  apply le_trans _ hf.2.2
  exact prefixCompare U m w f (fun u hu =>
    (hm.2 u hu).2.trans_eq (hg.2 u hu).2.2.2.symm) hf.1 hf.2.1

lemma price {U : Finset ℝ} {w : ℝ → ℝ} (hg : Grid U w)
    {t : ℝ} (ht : t ∈ U) (a : ℝ) :
    (∑ u ∈ U, w u * (if u ≤ t then 1 / a else 0)) = t / a := by
  calc
    _ = pref U w t / a := by
      unfold pref
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      split <;> simp [div_eq_mul_inv]
    _ = _ := by rw [(hg.2 t ht).2.2.2]

lemma paid {U : Finset ℝ} {w f : ℝ → ℝ} (_hg : Grid U w) (hf : Cal U w f)
    {a t : ℝ} (ht : t ∈ U) (hr : 1 / a ≤ f t) :
    ∀ u ∈ U, (if u ≤ t then 1 / a else 0) ≤ f u := by
  intro u hu
  split
  · next h => exact hr.trans (hf.2.1 hu ht h)
  · exact hf.1 u hu

/-- Every strict e-acceptance set is exactly a p-tail with cutoff at most a. -/
theorem set_preserving_calibrator_admissibility {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a : ℝ} (ha : 0 < a) (_ha' : a < 1) :
    ∃ t ∈ insert (0 : ℝ) U, 0 ≤ t ∧ t ≤ a ∧ ∀ u ∈ U, (f u < 1 / a ↔ t < u) := by
  let R := U.filter fun u => 1 / a ≤ f u
  by_cases h : R.Nonempty
  · let t := R.max' h
    obtain ⟨ht, hr⟩ := mem_filter.mp (show t ∈ R from max'_mem _ _)
    refine ⟨t, mem_insert_of_mem ht, (hg.2 t ht).1.le, ?_, ?_⟩
    · suffices t / a ≤ 1 by simpa using (div_le_iff₀ ha).mp this
      rw [← price hg ht]
      exact le_trans (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
        (paid hg hf ht hr u hu) (hg.2 u hu).2.2.1.le) hf.2.2
    · intro u hu
      constructor
      · intro he
        exact lt_of_not_ge fun hut => he.not_ge (hr.trans (hf.2.1 hu ht hut))
      · intro htu
        exact lt_of_not_ge fun he =>
          htu.not_ge (le_max' R u (mem_filter.mpr ⟨hu, he⟩))
  · refine ⟨0, mem_insert_self _ _, le_rfl, ha.le, fun u hu => ⟨fun _ =>
      (hg.2 u hu).1, fun _ => lt_of_not_ge fun he =>
      h ⟨u, mem_filter.mpr ⟨hu, he⟩⟩⟩⟩

/-- Unique optimizer on the grid, characterized by rejection of the target itself. -/
theorem calibrator_pareto_dominance {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a : ℝ} (ha : a ∈ U) :
    Cal U w (stepE a) ∧ (∀ u ∈ U, (stepE a u < 1 / a ↔ a < u)) ∧
    (1 / a ≤ f a ↔ ∀ u ∈ U, f u = stepE a u) := by
  have hp := (hg.2 a ha).1
  have hpos : 0 < 1 / a := by positivity
  have hc : cost U w (stepE a) = 1 :=
    (price hg ha a).trans (div_self hp.ne')
  refine ⟨⟨?_, ?_, hc.le⟩, ?_, ?_⟩
  · intro u _
    unfold stepE
    split <;> positivity
  · intro x _ y _ hxy
    unfold stepE
    split_ifs <;> grind
  · intro u _
    unfold stepE
    split <;> grind
  · constructor
    · intro hr u hu
      have dom : ∀ v ∈ U, stepE a v ≤ f v := paid hg hf ha hr
      apply le_antisymm _ (dom u hu)
      by_contra! h
      have lt : cost U w (stepE a) < cost U w f := by
        apply sum_lt_sum
        · exact fun v hv => mul_le_mul_of_nonneg_left (dom v hv) (hg.2 v hv).2.2.1.le
        · exact ⟨u, hu, mul_lt_mul_of_pos_left h (hg.2 u hu).2.2.1⟩
      exact (lt.trans_le hf.2.2).ne hc
    · intro h
      rw [h a ha]
      simp [stepE]

/-- Two distinct grid targets cannot both be tight. -/
theorem two_threshold_impossibility {U : Finset ℝ} {w f : ℝ → ℝ}
    (hg : Grid U w) (hf : Cal U w f) {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a < b) (h : 1 / a ≤ f a) : f b < 1 / b := by
  rw [(calibrator_pareto_dominance hg hf ha).2.2.mp h b hb, stepE, ite_eq_right hab.not_ge]
  exact one_div_pos.mpr (hg.2 b hb).1

end ConformalSurvival
end
