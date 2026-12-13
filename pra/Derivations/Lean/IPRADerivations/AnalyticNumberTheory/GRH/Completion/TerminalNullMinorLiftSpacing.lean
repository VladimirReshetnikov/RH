import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftResidue

/-! The sparse lift has one visible coefficient at each multiple of its
spacing and zero elsewhere. Keep the indicator as a scalar for interpolation. -/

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
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gate (W l : PTm n) := visibleNat (eqb (rem l W) zero)
ipra_subst gate

def spaced (W l P d : PTm n) := qmul (gate W l) (exponentCoefficient P d (quo l W))
ipra_subst spaced

theorem cell_residue (p k F W l D b r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let P := fillingPolynomial D b r
    let d := fillingHorizon D b r
    Γ ⊢[PRAAx] qAgrees p k
      (visibleNat (entry (polynomialVector (pw p k) F W P d) l)) (spaced W l P d) := by
  intro P d
  have e := (visible_congr (polynomial_vector_at (pw p k) F W P d l hl)).eqTrans
    (visible_mul _ _)
  refine q_agree_congr e.eqSymm (.eqRefl _) ?_
  exact q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
    (q_agree_self _ _ hp) (coefficient_residue p k D b r _ hp)

#print axioms cell_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
