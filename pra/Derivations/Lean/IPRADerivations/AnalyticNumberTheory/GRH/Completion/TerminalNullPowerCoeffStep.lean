import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffValues

/-! Simultaneously advance every packed coefficient of the linear power by one degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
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
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_step (p F S H M d N i X a k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (ih : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] coefficientLaw p F S H M d N i X a (succ k) j := by
  dsimp only [coefficientLaw]
  ipra_enter [deg] with [hp,hF,row,ih,hk,hj]
  ipra_rw [power_succ] using [subst_coeff]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hF,row,ih,hk,hj,deg] using [subst_prime,subst_normalizedRow,
    subst_allCoefficients,totalDegree,subst_degreeCounts,subst_power,subst_linear,subst_liftMonomial,
    subst_multinomial,subst_coeff,subst_product,subst_scalarVector]
  ipra_scope l sh Δ shifting [p,F,S,H,M,d,N,i,X,a,k,j]
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H')
  have pos := le_congr (.eqRefl _) deg.eqSymm (Common.one_le_succ _)
  have h := block_values p' F' S' H' M' d' N' i' X' a' k' j' l hp hF row ih hk hj deg hl
  exact (assemble_blocks _ _ _ _ _ _ _ _ _ _ _ _ hq (Common.one_le_succ _) hj hl pos
    (linear_count _ _ _ _) h).eqTrans (scalar_vector_at _ _ _ _ _ hl).eqSymm

theorem advance_coefficients (p F S H M d N i X a k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (ih : Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a (succ k) := by
  refine all_coefficients_of _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hF,row,ih,hk] using [subst_prime,subst_normalizedRow,subst_allCoefficients]
  exact coefficient_step _ _ _ _ _ _ _ _ _ _ _ _ hp hF row ih hk hj

#print axioms coefficient_step
#print axioms advance_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
