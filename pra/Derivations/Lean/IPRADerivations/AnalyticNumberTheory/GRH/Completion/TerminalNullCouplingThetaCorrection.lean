import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar

/-! Compute the integral exponential correction at a prime-power precision in a monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At precision p^k, the m-th coefficient of
exp((X^(p+1+I) / p) T). Split off the exact p-part of the
denominator before taking a residue, even if m is large. -/
def correction (p k F R S X U C m : PTm n) :=
  scalarVector (pw p k) F (scalarResidue p k (expRatio p (factorialCost p m) m))
    (paidPower (pw p k) F R S X U p C m)
ipra_subst correction [subst_scalarVector,subst_scalarResidue,subst_expRatio,
  subst_factorialCost,subst_paidPower]

theorem correction_cleared (p k F R S X U D I C m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U) :
    Γ ⊢[PRAAx] scalarVector (pw p k) F (divisor p m) (correction p k F R S X U C m) ≐
      monicPower (pw p k) F R S X (rootExponent p I m) := by
  have pos := le_trans Common.one_le_two hq
  exact (scalar_vector_multiply _ _ _ _ _ pos).eqTrans
    ((scalar_residue_congr _ _ _ _ _ pos (correction_ratio p k m hp)).eqTrans
      (correction_power _ _ _ _ _ _ _ _ _ _ _ hp hs hq hF hR root).eqSymm)

/-- Rescale the correction at any precision. This does not cancel a
possibly singular scalar in the quotient. -/
theorem correction_weighted (p k F R S X U D I C d m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (factorialCost p m) d) :
    let q := pw p k
    Γ ⊢[PRAAx] scalarVector q F (scalarResidue p k (expRatio p d m))
        (monicPower q F R S X (rootExponent p I m)) ≐
      scalarVector q F (pw p d) (correction p k F R S X U C m) := by
  intro q
  have e := correction_power q F R S X U p D I C m hp hs hq hF hR root
  ipra_rw [e] using [subst_scalarVector]
  exact scalar_product_congr _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    (correction_scale p k d m hp h)

#print axioms correction_cleared
#print axioms correction_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
