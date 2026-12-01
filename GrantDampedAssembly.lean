import Mathlib
import GrantDecay

open Filter
open scoped Topology

namespace LNZGrant
namespace DampedAssembly

open ExponentialDecay

set_option maxHeartbeats 400000

noncomputable def harmonicMode
    (a b lam omega : ℝ)
    (n : ℕ) : ℝ :=
  a * Real.exp (-(lam * (n : ℝ))) *
      Real.cos (omega * (n : ℝ) + 0)
  +
  b * Real.exp (-(lam * (n : ℝ))) *
      Real.sin (omega * (n : ℝ) + 0)

theorem harmonicMode_decay
    (a b lam omega : ℝ)
    (hlam : 0 < lam) :
    Tendsto
      (harmonicMode a b lam omega)
      atTop (𝓝 0) := by
  have hc :=
    damped_cosine_decay a lam omega 0 hlam
  have hs :=
    damped_sine_decay b lam omega 0 hlam
  unfold harmonicMode
  simpa only [add_zero] using hc.add hs

noncomputable def mode1
    (p1 p2 omega1 : ℝ) (n : ℕ) : ℝ :=
  harmonicMode p1 p2
    DecayAudit.alpha1 omega1 n

noncomputable def mode2
    (q1 q2 omega2 : ℝ) (n : ℕ) : ℝ :=
  harmonicMode q1 q2
    DecayAudit.beta1c omega2 n

noncomputable def mode4
    (s1 s2 : ℝ) (n : ℕ) : ℝ :=
  harmonicMode s1 s2
    DecayAudit.theta3c (Real.pi / 2) n

theorem mode1_decay
    (p1 p2 omega1 : ℝ) :
    Tendsto (mode1 p1 p2 omega1)
      atTop (𝓝 0) := by
  exact harmonicMode_decay
    p1 p2 DecayAudit.alpha1 omega1
    DecayAudit.alpha1_pos

theorem mode2_decay
    (q1 q2 omega2 : ℝ) :
    Tendsto (mode2 q1 q2 omega2)
      atTop (𝓝 0) := by
  exact harmonicMode_decay
    q1 q2 DecayAudit.beta1c omega2
    DecayAudit.beta1c_pos

theorem mode4_decay
    (s1 s2 : ℝ) :
    Tendsto (mode4 s1 s2)
      atTop (𝓝 0) := by
  exact harmonicMode_decay
    s1 s2 DecayAudit.theta3c
    (Real.pi / 2)
    DecayAudit.theta3c_pos

noncomputable def dampedTotal
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (n : ℕ) : ℝ :=
  mode1 p1 p2 omega1 n +
  mode2 q1 q2 omega2 n +
  mode4 s1 s2 n

theorem dampedTotal_decay
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ) :
    Tendsto
      (dampedTotal
        p1 p2 q1 q2 s1 s2 omega1 omega2)
      atTop (𝓝 0) := by
  have h1 := mode1_decay p1 p2 omega1
  have h2 := mode2_decay q1 q2 omega2
  have h4 := mode4_decay s1 s2
  unfold dampedTotal
  simpa only [add_zero] using
    (h1.add h2).add h4

end DampedAssembly
end LNZGrant

#print axioms LNZGrant.DampedAssembly.harmonicMode_decay
#print axioms LNZGrant.DampedAssembly.mode1_decay
#print axioms LNZGrant.DampedAssembly.mode2_decay
#print axioms LNZGrant.DampedAssembly.mode4_decay
#print axioms LNZGrant.DampedAssembly.dampedTotal_decay
