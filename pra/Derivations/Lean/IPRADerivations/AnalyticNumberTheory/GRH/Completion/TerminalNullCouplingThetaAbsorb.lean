import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrection

/-! Absorb a divisible error term in the integral prefactor of the exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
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
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Suppose the m-th power of the error has a factor X^(I*m), with A
the residual coefficient. Replace the contribution of this term in
the cleared exponential by a common scalar times an integral vector. -/
theorem absorb (p k F R S X U D I C d m A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (factorialCost p m) d) :
    let q := pw p k
    let E := monicMul q F R S (monicPower q F R S X (I*m)) A
    Γ ⊢[PRAAx] scalarVector q F (scalarResidue p k (expRatio p d m))
        (monicMul q F R S (monicPower q F R S X ((p+one)*m)) E) ≐
      scalarVector q F (pw p d) (monicMul q F R S (correction p k F R S X U C m) A) := by
  intro q E
  have pos := le_trans Common.one_le_two hq
  have split : Γ ⊢[PRAAx] rootExponent p I m ≐ (p+one)*m + I*m := by
    unfold rootExponent
    ipra_ring
  have add := (monic_power_add q F R S X ((p+one)*m) (I*m) hq hF hR).eqSymm
  have powers : Γ ⊢[PRAAx] monicMul q F R S (monicPower q F R S X ((p+one)*m)) E ≐
      monicMul q F R S (monicPower q F R S X (rootExponent p I m)) A := by
    refine (monic_raw_residue_tensor_assoc q F R S _ _ _ hq hF hR).eqSymm.eqTrans
      (product_congr _ _ _ (add.eqTrans ?_) (.eqRefl _))
    ipra_rw [split] using [subst_monicPower]
  ipra_rw [powers] using [subst_scalarVector]
  refine (monic_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  exact (product_congr _ _ _
    (correction_weighted p k F R S X U D I C d m hp hs hq hF hR root h) (.eqRefl _)).eqTrans
      (monic_scalar_left _ _ _ _ _ _ _ pos)

#print axioms absorb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
