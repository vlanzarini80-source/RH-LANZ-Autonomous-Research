
import Mathlib
import GrantMode3
import GrantDecay
import GrantDampedAssembly

open Filter
open scoped Topology

namespace LNZGrant
namespace ResidualAudit

set_option maxHeartbeats 400000

noncomputable def conicalCorrection
    (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 6 ≤ n ∧ n ≤ 11 then g n else 0

theorem conical_eventually_zero
    (g : ℕ → ℝ) :
    ∀ᶠ n in (atTop : Filter ℕ),
      conicalCorrection g n = 0 := by
  filter_upwards [eventually_ge_atTop (12 : ℕ)] with n hn
  have h : ¬ (6 ≤ n ∧ n ≤ 11) := by
    omega
  simp [conicalCorrection, h]

theorem conical_decay
    (g : ℕ → ℝ) :
    Tendsto (conicalCorrection g)
      atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [conical_eventually_zero g] with n hn
  exact hn.symm

noncomputable def decimalCorrection : ℝ :=
  -((60 : ℝ) / 61) / (2 * 12 * 23)

theorem decimal_exact :
    decimalCorrection = -(5 : ℝ) / 2806 := by
  norm_num [decimalCorrection]

theorem decimal_negative :
    decimalCorrection < 0 := by
  norm_num [decimalCorrection]

noncomputable def residualBaseline : ℝ :=
  (1 : ℝ) / 2 + decimalCorrection

theorem baseline_not_half :
    residualBaseline ≠ (1 : ℝ) / 2 := by
  unfold residualBaseline
  have h := decimal_negative
  linarith

noncomputable def residual
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (DampedAssembly.dampedTotal
    p1 p2 q1 q2 s1 s2 omega1 omega2 n
    + conicalCorrection g n)
    + residualBaseline

theorem residual_limit
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ) :
    Tendsto
      (residual
        p1 p2 q1 q2 s1 s2 omega1 omega2 g)
      atTop (𝓝 residualBaseline) := by
  have hd :=
    DampedAssembly.dampedTotal_decay
      p1 p2 q1 q2 s1 s2 omega1 omega2
  have hc := conical_decay g
  have hb :
      Tendsto
        (fun _ : ℕ => residualBaseline)
        atTop (𝓝 residualBaseline) :=
    tendsto_const_nhds
  unfold residual
  simpa only [add_zero, zero_add] using
    (hd.add hc).add hb

theorem odd_one_atTop :
    Tendsto (fun k : ℕ => 4 * k + 1)
      atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  omega

theorem odd_three_atTop :
    Tendsto (fun k : ℕ => 4 * k + 3)
      atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  omega

theorem convergent_residual_gap
    (R : ℕ → ℝ) (L : ℝ)
    (hR : Tendsto R atTop (𝓝 L)) :
    Tendsto
      (fun k : ℕ =>
        R (4 * k + 1) - R (4 * k + 3))
      atTop (𝓝 0) := by
  have h1 := hR.comp odd_one_atTop
  have h3 := hR.comp odd_three_atTop
  simpa only [Function.comp_apply, sub_self] using
    h1.sub h3

theorem assembled_gap_limit
    (c1 c3 c4 c5 : ℝ)
    (R : ℕ → ℝ) (L : ℝ)
    (hR : Tendsto R atTop (𝓝 L)) :
    Tendsto
      (fun k : ℕ =>
        (mode3 c1 grantC2 c3 c4 c5 grantC6
          (4 * k + 1) + R (4 * k + 1))
        -
        (mode3 c1 grantC2 c3 c4 c5 grantC6
          (4 * k + 3) + R (4 * k + 3)))
      atTop (𝓝 (2 * (grantC2 - grantC6))) := by
  have hr := convergent_residual_gap R L hR
  have hc :
      Tendsto
        (fun _ : ℕ => 2 * (grantC2 - grantC6))
        atTop (𝓝 (2 * (grantC2 - grantC6))) :=
    tendsto_const_nhds
  have hsum := hc.add hr
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [] with k
  rw [← grant_p2_2_odd_gap
    c1 grantC2 c3 c4 c5 grantC6 k]
  ring

theorem assembled_no_common_limit
    (c1 c3 c4 c5 : ℝ)
    (R : ℕ → ℝ) (L : ℝ)
    (hR : Tendsto R atTop (𝓝 L))
    (T : ℝ) :
    ¬ (
      Tendsto
        (fun k : ℕ =>
          mode3 c1 grantC2 c3 c4 c5 grantC6
            (4 * k + 1) + R (4 * k + 1))
        atTop (𝓝 T)
      ∧
      Tendsto
        (fun k : ℕ =>
          mode3 c1 grantC2 c3 c4 c5 grantC6
            (4 * k + 3) + R (4 * k + 3))
        atTop (𝓝 T)) := by
  intro h
  have hz := h.1.sub h.2
  rw [sub_self] at hz
  have hg :=
    assembled_gap_limit c1 c3 c4 c5 R L hR
  have he := tendsto_nhds_unique hg hz
  have hp := grant_p2_3_gap_positive
  linarith

theorem residual_model_no_common_limit
    (c1 c3 c4 c5 : ℝ)
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ) (T : ℝ) :
    ¬ (
      Tendsto
        (fun k : ℕ =>
          mode3 c1 grantC2 c3 c4 c5 grantC6
            (4 * k + 1)
          + residual
              p1 p2 q1 q2 s1 s2 omega1 omega2
              g (4 * k + 1))
        atTop (𝓝 T)
      ∧
      Tendsto
        (fun k : ℕ =>
          mode3 c1 grantC2 c3 c4 c5 grantC6
            (4 * k + 3)
          + residual
              p1 p2 q1 q2 s1 s2 omega1 omega2
              g (4 * k + 3))
        atTop (𝓝 T)) := by
  exact assembled_no_common_limit
    c1 c3 c4 c5
    (residual
      p1 p2 q1 q2 s1 s2 omega1 omega2 g)
    residualBaseline
    (residual_limit
      p1 p2 q1 q2 s1 s2 omega1 omega2 g)
    T

end ResidualAudit
end LNZGrant

#print axioms LNZGrant.ResidualAudit.conical_eventually_zero
#print axioms LNZGrant.ResidualAudit.conical_decay
#print axioms LNZGrant.ResidualAudit.decimal_exact
#print axioms LNZGrant.ResidualAudit.decimal_negative
#print axioms LNZGrant.ResidualAudit.baseline_not_half
#print axioms LNZGrant.ResidualAudit.residual_limit
#print axioms LNZGrant.ResidualAudit.odd_one_atTop
#print axioms LNZGrant.ResidualAudit.odd_three_atTop
#print axioms LNZGrant.ResidualAudit.convergent_residual_gap
#print axioms LNZGrant.ResidualAudit.assembled_gap_limit
#print axioms LNZGrant.ResidualAudit.assembled_no_common_limit
#print axioms LNZGrant.ResidualAudit.residual_model_no_common_limit
