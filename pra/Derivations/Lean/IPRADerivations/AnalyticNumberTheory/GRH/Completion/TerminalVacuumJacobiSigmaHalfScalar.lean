import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaScalarComparison

/-! A primitive-recursive inverse for the scalar which normalizes
the sigma derivative. Undo the damping and restore the derivative
of the chart at the real half-period. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfScalar

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartTransitionInverse (inverseF)
open TerminalVacuumJacobiSigmaChartZero (derivativeF derivativeData derivative_unit)
open TerminalVacuumJacobiSigmaNormalize (scalarF scalar undo undo_name damping_name undo_damping)
open TerminalVacuumJacobiSigmaUniformUnit (inverse_name derivative_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restoreF := multiplyF inverseF derivativeF

def restore (d H : PTm n) :=
  multiplyData inverseF derivativeF (undo d H) (derivativeData d H)

theorem restore_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN restoreF (restore d H) :=
  multiply_fast _ _ _ _ (undo_name d H hd) (derivative_name d H hd)

theorem restore_unit (d H z : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF restoreF) oneF
      (multiplyData scalarF restoreF (scalar d H) (restore d H)) z := by
  ipra_name_ring with [undo_name d H hd,damping_name d H hd,undo_damping d H hd,
    inverse_name d H hd,derivative_name d H hd,derivative_unit d H hd]
    using [scalarF,scalar,restoreF,restore]

#print axioms restore_name
#print axioms restore_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfScalar
