import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageLive
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

/-! The natural lift of a canonical real integral Gaussian coefficient
represents the same integer at full prime power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalHorner (qzero subst_qzero canonical)
open GaussianTranslatedNonconstant (recode recode_eq)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_residue (p k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] SourceCoefficientReductionIntegerReading.integral x)
    (hc : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (rem (integerLift (pw p k) x) (pw p k))) x := by
  refine q_agree_trans hp (visible_remainder p k _ _ hp (.eqRefl _)) ?_
  exact q_agree_congr (.eqRefl _) (hi.eqSymm.eqTrans (recode_eq x hc))
    (q_agree_embed hp (basis_agreement p k (fstT (fstT (recode x))) hp))

theorem coefficient_residue (p k F b r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let c := exponentCoefficient (fillingPolynomial F b r) (fillingHorizon F b r) e
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (rem (integerLift (pw p k) c) (pw p k))) c :=
  integer_residue _ _ _ hp (SourceCoefficientReductionIntegralCoefficients.filling_coefficient_integral F b r e)
    (filling_coefficient_canonical F b r e)

#print axioms integer_residue
#print axioms coefficient_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
