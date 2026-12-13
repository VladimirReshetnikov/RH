import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftSpacing

/-! The interpolation weights for one coordinate depend on its spacing
and grid index only. No retained-word digit enters the weight. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open ImageReadout (inverse subst_inverse)
open TerminalFillingPolynomialProduct (filling_polynomial_length)
open TerminalFillingPaddedCoefficients (interpolate_coefficient)
open GaussianTranslatedNonconstant (recode recode_eq)
open private contributionBody contribution_at gridContribution from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (W l H u : PTm n) := qmul (gate W l) (inverse H (quo l W) u)
ipra_subst kernel

def term (W l H P u : PTm n) := qmul (kernel W l H u) (evaluate P (gridPoint u))
ipra_subst term

theorem term_at (W l H P u : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody contributionBody) u
      (pairT (gate W l) (pairT P (pairT H (quo l W)))) ≐ term W l H P u := by
  refine (GaussianRationalFiniteSum.multiply_body_at _ _ _ _).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (contribution_at P H (quo l W) u)).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqTrans
    (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm

theorem interpolate (W l H D b r : PTm n)
    (hD : Γ ⊢[PRAAx] le (fillingHorizon D b r) H) (hl : Γ ⊢[PRAAx] le (quo l W) H) :
    let P := fillingPolynomial D b r
    Γ ⊢[PRAAx] spaced W l P (fillingHorizon D b r) ≐
      GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.multiplyBody contributionBody)
        (succ H) (pairT (gate W l) (pairT P (pairT H (quo l W)))) := by
  intro P
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _).eqSymm
  refine qmul_congr (.eqRefl _) ?_
  exact (recode_eq _ (filling_coefficient_canonical D b r _)).eqSymm.eqTrans
    (interpolate_coefficient P H _ (filling_polynomial_length D b r) hD hl)

#print axioms term_at
#print axioms interpolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
