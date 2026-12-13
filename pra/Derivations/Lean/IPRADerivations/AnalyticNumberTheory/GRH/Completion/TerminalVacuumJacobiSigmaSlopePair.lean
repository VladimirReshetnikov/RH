import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaTransportLaw

/-! The real and imaginary cross terms at a lattice point grow
at most linearly in the size of the displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopePair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_tri zabs_scale zabs_neg)
open TerminalVacuumJacobiHermitianBasis (realCoordinate realPair imagPair imag_orientation)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (d : PTm n) (u v : ZT n) := zabs (realCoordinate u v)+d*zabs v

theorem real_bound (d : PTm n) (a b u v : ZT n) :
    Γ ⊢[PRAAx] le (zabs (realPair d a b u v)) (mass d u v*size a b) := by
  let x := realCoordinate u v
  let y := realCoordinate a b
  have h : Γ ⊢[PRAAx] le (zabs (realPair d a b u v))
      (zabs (x*y)+zabs (ZT.ofNat d*(v*b))) := zabs_tri (ZT.toZ_add _ _)
  refine le_trans (le_congr (.eqRefl _) (congrAdd (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul x y)
    ((zabs_scale _ _).eqTrans (congrMul (.eqRefl _) (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul v b)))) h) ?_
  change Γ ⊢[PRAAx] le _ ((zabs x+d*zabs v)*(zabs y+zabs b))
  ipra_le!

theorem imag_bound (a b u v : ZT n) :
    Γ ⊢[PRAAx] le (two*zabs (-pairing a b u v)) (size u v*size a b) := by
  let x := realCoordinate u v
  let y := realCoordinate a b
  have h : Γ ⊢[PRAAx] le (zabs (ZT.ofNat two*(-pairing a b u v))) (zabs (x*b)+zabs (-(v*y))) := by
    refine zabs_tri ?_
    have e := ZT.toZ_eq (imag_orientation (Γ := Γ) a b u v)
    simp only [imagPair,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_neg,x,y] at e ⊢
    linear_combination -e
  refine le_trans (le_congr (zabs_scale _ _) (congrAdd (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul x b)
    ((zabs_neg _).eqTrans (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul v y))) h) ?_
  change Γ ⊢[PRAAx] le _ ((zabs x+zabs v)*(zabs y+zabs b))
  ipra_le!

#print axioms real_bound
#print axioms imag_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopePair
