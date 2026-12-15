import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicProjection
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! Realize the coefficient homomorphism to the truncated characteristic-p packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries
  (projectBody project_body projectJet subst_projectJet project_jet_at shrink_scalar)

theorem projection_hom (p Q D I R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R) :
    Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I) := by
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hQ
  refine Prf.andI ((project_body _ _ _).eqTrans (project_zero _ _ _ _ hD)) ?_
  refine Prf.andI ((project_body _ _ _).eqTrans (project_unit _ _ _ _ _ _ _ hp hQ hi hD hR)) ?_
  refine Prf.andI ?_ ?_
  · ipra_enter with [pos,big,hd,hD] using [subst_homAdd,dvd]
    unfold homAdd
    refine (project_body _ _ _).eqTrans ?_
    exact (project_sum _ _ _ _ _ _ pos big hd hD).eqTrans
      (sum_congr _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)
  · ipra_enter with [hp,hQ,hd,hi,hD,hR,low] using [subst_homMul,dvd,subst_lowZero]
    unfold homMul
    refine (project_body _ _ _).eqTrans ?_
    exact (project_monic_mul _ _ _ _ _ _ _ _ _ hp hQ hd hi hD hR low).eqTrans
      (mul_pair_congr _ _ _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)

#print axioms projection_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
