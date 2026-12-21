import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-! The Jacobi windows originally used a positive numerator cap. The general
Gaussian geometric estimate also allows a zero numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGeometricWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)

export LeanProofs.IPRA.Analysis.GaussianGeometricSumBounds (cappedDecay subst_cappedDecay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Geometric summation with a positive numerator cap on each row. -/
theorem sum_capped (f : PTm 2) (K x A D : PTm n)
    (_hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      cappedDecay f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f K x) (num 8*A) (num 7*D) :=
  GaussianGeometricSumBounds.sum_capped_on f K x A D hD rows

#print axioms sum_capped

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGeometricWindow
