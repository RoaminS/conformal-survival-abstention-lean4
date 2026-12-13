module
public import ConformalSurvival.Selection
@[expose] public section

/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace ConformalSurvival
open Finset

variable {Ω Z : Type} [Fintype Ω]

variable {P D H A : Ω → ℝ} {z : Ω → Z} {G L : Z → ℝ} {c q B δ a : ℝ}

lemma gpos (hc : Census P z D G c) (x : Z) : 0 < G x :=
  hc.2.2.1.trans_le (hc.2.2.2.1 x).1

/-- Exact inverse weighting of every latent loss. -/
theorem ipcw_censored_survival_validity (hc : Census P z D G c) (F : Z → ℝ) :
    avg P (ipw D (G ∘ z) (F ∘ z)) = avg P (F ∘ z) := by
  have eq := hc.2.2.2.2 (fun x => F x / G x)
  have he : G * (fun x => F x / G x) = F := by
    funext x
    simp [mul_div_cancel₀ _ (gpos hc x).ne']
  rw [he] at eq
  simpa only [avg, ipw, Pi.mul_apply, Function.comp_apply, mul_div_assoc] using eq

/-- A weighted budget controls strict lower-bound violations with observed ties. -/
theorem lower_survival_control {T b : Z → ℝ} {C : Ω → ℝ}
    (hc : Census P z (seen (T ∘ z) C) G c)
    (h : avg P (ipw (seen (T ∘ z) C) (G ∘ z) (miss T b ∘ z)) ≤ a) :
    avg P (miss T b ∘ z) ≤ a := by
  rwa [ipcw_censored_survival_validity hc] at h

lemma comparePoint {d g h x y s : ℝ} (hd : 0 ≤ d) (hg : 0 < g) (hh : 0 < h)
    (hq : 0 < q) (hx : x ∈ Set.Icc (0 : ℝ) B) (hs : 0 ≤ s)
    (hy : y = 0 ∨ y = 1) (good : y = 0 → q * h ≤ g) :
    d * (s * x) / g ≤ (d * (s * x) / h) / q + B * (d * (s * y) / g) := by
  have hn := mul_nonneg hd (mul_nonneg hs hx.1)
  rcases hy with he | he
  · have hle := good he
    rw [he, mul_zero, mul_zero, zero_div, mul_zero, add_zero, div_div, mul_comm h q]
    exact div_le_div_of_nonneg_left hn (mul_pos hq hh) hle
  · rw [he, mul_one]
    apply le_add_of_nonneg_of_le (div_nonneg (div_nonneg hn hh.le) hq.le)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hg.le
    calc
      _ ≤ d * (s * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2 hs) hd
      _ = _ := by ring

lemma transfer (hc : Census P z D G c) (hh : ApproxG (G ∘ z) H A q)
    (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B) (S : Z → ℝ) (hs : ∀ x, 0 ≤ S x) :
    avg P ((S ∘ z) * (L ∘ z)) ≤ avg P ((S ∘ z) * ipw D H (L ∘ z)) / q +
      B * avg P (ipw D (G ∘ z) ((S ∘ z) * A)) := by
  change avg P ((S * L) ∘ z) ≤ _
  rw [← ipcw_censored_survival_validity hc (S * L)]
  unfold avg
  rw [sum_div, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have aux := mul_le_mul_of_nonneg_left (comparePoint (bitNN hc.2.1 i)
    (gpos hc (z i)) (hh.2.2.2.1 i) hh.2.1 (hl (z i)) (hs (z i))
    (hh.1 i) (hh.2.2.2.2 i)) (hc.1.1 i)
  simp only [ipw, Pi.mul_apply, Function.comp_apply]
  convert aux using 1
  ring

lemma plainTransfer (hc : Census P z D G c) (hh : ApproxG (G ∘ z) H A q)
    (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B) :
    avg P (L ∘ z) ≤ avg P (ipw D H (L ∘ z)) / q + B * avg P (ipw D (G ∘ z) A) := by
  have ht := transfer hc hh hl (fun _ => 1) (by simp)
  have he : (fun _ : Z => (1 : ℝ)) ∘ z = 1 := rfl
  simpa only [he, one_mul] using ht

/-- Fully dependent estimate and exceptional set, with ordinary failure probability. -/
theorem estimated_censoring_finite_sample_bound (hc : Census P z D G c)
    (hh : ApproxG (G ∘ z) H A q) (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B)
    (hb : 0 ≤ B) (hd : avg P A ≤ δ) :
    avg P (L ∘ z) ≤ avg P (ipw D H (L ∘ z)) / q + B * (δ / c) := by
  apply (plainTransfer hc hh hl).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hb
  apply le_trans _ (div_le_div_of_nonneg_right hd hc.2.2.1.le)
  unfold avg
  rw [sum_div]
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hc.1.1 i)
  have hn := bitNN hh.1 i
  have h := div_le_div_of_nonneg_left hn hc.2.2.1 (hc.2.2.2.1 (z i)).1
  rcases hc.2.1 i with e | e
  · simpa [ipw, e] using (div_nonneg hn hc.2.2.1.le)
  · simpa [ipw, e] using h

/-- No positivity penalty on the error probability for a latent failure envelope. -/
theorem latent_failure_bound {bad : Z → ℝ} (hc : Census P z D G c)
    (hh : ApproxG (G ∘ z) H (bad ∘ z) q) (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B)
    (hb : 0 ≤ B) (hd : avg P (bad ∘ z) ≤ δ) :
    avg P (L ∘ z) ≤ avg P (ipw D H (L ∘ z)) / q + B * δ := by
  have h := plainTransfer hc hh hl
  rw [ipcw_censored_survival_validity hc bad] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hb))

/-- Selected IPCW e-envelope with a weighted conditional failure budget. -/
theorem joint_selective_censored_risk_bound {S : Z → ℝ} {E : Ω → ℝ} {r : ℝ}
    (hc : Census P z D G c) (hh : ApproxG (G ∘ z) H A q)
    (hl : ∀ x, L x ∈ Set.Icc (0 : ℝ) B) (hb : 0 ≤ B) (hs : Bit S)
    (he : SelectiveE P (S ∘ z) E) (hr : 0 ≤ r)
    (henv : ∀ i, (S ∘ z) i = 1 → ipw D H (L ∘ z) i ≤ r * E i)
    (hd : avg P (ipw D (G ∘ z) ((S ∘ z) * A)) ≤ δ * avg P (S ∘ z))
    (hadj : r / q + B * δ ≤ a) :
    risk P (S ∘ z) (L ∘ z) ≤ a := by
  apply (div_le_iff₀ he.2.1).2
  apply (transfer hc hh hl S (bitNN hs)).trans
  apply le_trans (add_le_add (div_le_div_of_nonneg_right
    (envelope hc.1 he hr henv) hh.2.1.le) (mul_le_mul_of_nonneg_left hd hb))
  apply le_trans _ (mul_le_mul_of_nonneg_right hadj he.2.1.le)
  exact le_of_eq (by ring)

end ConformalSurvival
end
