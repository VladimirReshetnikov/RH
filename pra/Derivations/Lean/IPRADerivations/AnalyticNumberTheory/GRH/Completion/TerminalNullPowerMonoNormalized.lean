import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayPaidFactor

/-! Replacing one input by its reduced coordinates allows the scalar on the second input to move outside the product. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_mul (p F S H U U' V c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] U' ≐ scalarVector (pw p (succ H)) F one U) :
    Γ ⊢[PRAAx] liftMul p F S H U (scalarVector (pw p (succ H)) F c V) ≐
      scalarVector (pw p (succ H)) F c (liftMul p F S H U' V) := by
  ipra_rw [eq,ReplayLinear.paid_product p F S H U V one c hp hF,one_mul]
    using [subst_scalarVector,subst_liftMul]

#print axioms normalized_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
