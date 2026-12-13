import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstLinear

/-! Each nonempty final-letter block is multiplication by its vector at the shifted coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_shift (p F S H P Q v j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hv : Γ ⊢[PRAAx] lt v (count Q)) (fit : Γ ⊢[PRAAx] le (exponent Q v) j)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (chunk p F S H P Q v j l) q ≐
      entry (liftMul p F S H (vector Q v) (coeff q F P (monus j (exponent Q v)))) l := by
  intro q
  refine Prf.eqTrans ?_ ((entry_congr (mul_coeff p F S H _ _ _ hp hF) (.eqRefl _)).eqTrans
    (weighted_vector_at _ _ _ _ _ _ _ hl)).eqSymm
  refine congrAp2 remF (sum_congr_bounded _ _ _ _ _ ?_) (.eqRefl _)
  ipra_enter [hw] with [hv,fit] using [subst_count,subst_product,subst_mulData,subst_vector,subst_exponent]
  refine (block_entry _ _ _ _ _ _ _ _ _ _ hv hw).eqTrans (Prf.eqTrans ?_
    (select_coordinate _ _ _ _ _ _ _ _ _).eqSymm)
  exact congrMul (select_shift _ _ _ fit) (.eqRefl _)

theorem block_linear (p F S H P M d N i v j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hv : Γ ⊢[PRAAx] lt v N)
    (fit : Γ ⊢[PRAAx] le (pw (succ d) v) j) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (chunk p F S H P (linear M d N i) v j l) q ≐
      entry (liftMul p F S H (cell M i v) (coeff q F P (monus j (pw (succ d) v)))) l := by
  intro q
  have ok := lt_congr (.eqRefl _) (linear_count M d N i).eqSymm hv
  have e := linear_exponent M d N i v hv
  refine (block_shift _ _ _ _ _ _ _ _ _ hp hF ok (le_congr e.eqSymm (.eqRefl _) fit) hl).eqTrans ?_
  ipra_rw [linear_vector M d N i v hv,e] using [subst_entry,subst_liftMul,subst_coeff]

#print axioms block_shift
#print axioms block_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
