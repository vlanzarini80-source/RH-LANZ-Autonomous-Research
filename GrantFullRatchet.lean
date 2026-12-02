
import Mathlib
import GrantResidual

open Filter
open scoped Topology

namespace LNZGrant
namespace FullRatchet

set_option maxHeartbeats 400000

noncomputable def assembledRatchet
    (c1 c3 c4 c5 : ℝ)
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  mode3 c1 grantC2 c3 c4 c5 grantC6 n +
    ResidualAudit.residual
      p1 p2 q1 q2 s1 s2 omega1 omega2 g n

theorem assembledRatchet_gap
    (c1 c3 c4 c5 : ℝ)
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ) :
    Tendsto
      (fun k : ℕ =>
        assembledRatchet
          c1 c3 c4 c5
          p1 p2 q1 q2 s1 s2 omega1 omega2
          g (4 * k + 1)
        -
        assembledRatchet
          c1 c3 c4 c5
          p1 p2 q1 q2 s1 s2 omega1 omega2
          g (4 * k + 3))
      atTop (𝓝 (2 * (grantC2 - grantC6))) := by
  unfold assembledRatchet
  exact ResidualAudit.assembled_gap_limit
    c1 c3 c4 c5
    (ResidualAudit.residual
      p1 p2 q1 q2 s1 s2 omega1 omega2 g)
    ResidualAudit.residualBaseline
    (ResidualAudit.residual_limit
      p1 p2 q1 q2 s1 s2 omega1 omega2 g)

theorem assembledRatchet_no_limit
    (c1 c3 c4 c5 : ℝ)
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ)
    (L : ℝ) :
    ¬ Tendsto
      (assembledRatchet
        c1 c3 c4 c5
        p1 p2 q1 q2 s1 s2 omega1 omega2 g)
      atTop (𝓝 L) := by
  intro h
  have h1 :=
    h.comp ResidualAudit.odd_one_atTop
  have h3 :=
    h.comp ResidualAudit.odd_three_atTop
  apply ResidualAudit.residual_model_no_common_limit
    c1 c3 c4 c5
    p1 p2 q1 q2 s1 s2 omega1 omega2 g L
  constructor
  · simpa only [Function.comp_apply, assembledRatchet]
      using h1
  · simpa only [Function.comp_apply, assembledRatchet]
      using h3

theorem assembledRatchet_not_half
    (c1 c3 c4 c5 : ℝ)
    (p1 p2 q1 q2 s1 s2 omega1 omega2 : ℝ)
    (g : ℕ → ℝ) :
    ¬ Tendsto
      (assembledRatchet
        c1 c3 c4 c5
        p1 p2 q1 q2 s1 s2 omega1 omega2 g)
      atTop (𝓝 ((1 : ℝ) / 2)) := by
  exact assembledRatchet_no_limit
    c1 c3 c4 c5
    p1 p2 q1 q2 s1 s2 omega1 omega2
    g ((1 : ℝ) / 2)

end FullRatchet
end LNZGrant

#print axioms LNZGrant.FullRatchet.assembledRatchet_gap
#print axioms LNZGrant.FullRatchet.assembledRatchet_no_limit
#print axioms LNZGrant.FullRatchet.assembledRatchet_not_half
