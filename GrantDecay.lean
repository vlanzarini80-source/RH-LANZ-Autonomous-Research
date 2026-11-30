
import Mathlib
import GrantMode3

open Filter
open scoped Topology

namespace LNZGrant
namespace ExponentialDecay

set_option maxHeartbeats 400000

-- GRANT-P2.4b.2a
-- Exponential Decay Formal Verification

theorem scaled_nat_atTop
    (lam : ℝ)
    (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ => lam * (n : ℝ))
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (b / lam)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hb : b < (N : ℝ) * lam :=
    (div_lt_iff₀ hlam).mp hN
  have hm :
      (N : ℝ) * lam ≤ (n : ℝ) * lam :=
    mul_le_mul_of_nonneg_right hnR hlam.le
  calc
    b ≤ (N : ℝ) * lam := hb.le
    _ ≤ (n : ℝ) * lam := hm
    _ = lam * (n : ℝ) := mul_comm _ _

theorem exponential_decay
    (lam : ℝ)
    (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ =>
        Real.exp (-(lam * (n : ℝ))))
      atTop (𝓝 0) := by
  exact
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (scaled_nat_atTop lam hlam)

-- General bounded modulation.
-- Explicit majorant prevents metavariable inference errors.

theorem bounded_modulation_decay
    (A lam : ℝ)
    (u : ℕ → ℝ)
    (hlam : 0 < lam)
    (hu : ∀ n, |u n| ≤ 1) :
    Tendsto
      (fun n : ℕ =>
        A * Real.exp (-(lam * (n : ℝ))) * u n)
      atTop (𝓝 0) := by
  have hbound :
      Tendsto
        (fun n : ℕ =>
          |A| * Real.exp (-(lam * (n : ℝ))))
        atTop (𝓝 0) := by
    have hc :
        Tendsto
          (fun _ : ℕ => |A|)
          atTop (𝓝 |A|) :=
      tendsto_const_nhds
    simpa only [mul_zero] using
      hc.mul (exponential_decay lam hlam)

  have hnorm :
      ∀ n : ℕ,
        ‖A * Real.exp (-(lam * (n : ℝ))) * u n‖ ≤
          |A| * Real.exp (-(lam * (n : ℝ))) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h :=
      mul_le_mul_of_nonneg_left
        (hu n)
        (mul_nonneg
          (abs_nonneg A)
          (Real.exp_pos (-(lam * (n : ℝ)))).le)
    simpa only [mul_one] using h

  exact squeeze_zero_norm hnorm hbound

theorem damped_cosine_decay
    (A lam omega phi : ℝ)
    (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ =>
        A * Real.exp (-(lam * (n : ℝ))) *
          Real.cos (omega * (n : ℝ) + phi))
      atTop (𝓝 0) := by
  apply bounded_modulation_decay
    A lam
    (fun n : ℕ =>
      Real.cos (omega * (n : ℝ) + phi))
    hlam
  intro n
  exact abs_le.mpr
    ⟨Real.neg_one_le_cos _,
      Real.cos_le_one _⟩

theorem damped_sine_decay
    (A lam omega phi : ℝ)
    (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ =>
        A * Real.exp (-(lam * (n : ℝ))) *
          Real.sin (omega * (n : ℝ) + phi))
      atTop (𝓝 0) := by
  apply bounded_modulation_decay
    A lam
    (fun n : ℕ =>
      Real.sin (omega * (n : ℝ) + phi))
    hlam
  intro n
  exact abs_le.mpr
    ⟨Real.neg_one_le_sin _,
      Real.sin_le_one _⟩

-- Previously verified geometric parameters.

theorem alpha1_decay :
    Tendsto
      (fun n : ℕ =>
        Real.exp
          (-(DecayAudit.alpha1 * (n : ℝ))))
      atTop (𝓝 0) := by
  exact exponential_decay
    DecayAudit.alpha1
    DecayAudit.alpha1_pos

theorem beta1c_decay :
    Tendsto
      (fun n : ℕ =>
        Real.exp
          (-(DecayAudit.beta1c * (n : ℝ))))
      atTop (𝓝 0) := by
  exact exponential_decay
    DecayAudit.beta1c
    DecayAudit.beta1c_pos

theorem theta3c_decay :
    Tendsto
      (fun n : ℕ =>
        Real.exp
          (-(DecayAudit.theta3c * (n : ℝ))))
      atTop (𝓝 0) := by
  exact exponential_decay
    DecayAudit.theta3c
    DecayAudit.theta3c_pos

end ExponentialDecay
end LNZGrant

#print axioms LNZGrant.ExponentialDecay.scaled_nat_atTop
#print axioms LNZGrant.ExponentialDecay.exponential_decay
#print axioms LNZGrant.ExponentialDecay.bounded_modulation_decay
#print axioms LNZGrant.ExponentialDecay.damped_cosine_decay
#print axioms LNZGrant.ExponentialDecay.damped_sine_decay
#print axioms LNZGrant.ExponentialDecay.alpha1_decay
#print axioms LNZGrant.ExponentialDecay.beta1c_decay
#print axioms LNZGrant.ExponentialDecay.theta3c_decay
