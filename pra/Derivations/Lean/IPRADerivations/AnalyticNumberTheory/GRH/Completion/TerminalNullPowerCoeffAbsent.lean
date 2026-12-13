import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerDigitsPositive

/-! A missing digit contributes no terms to a collected power coefficient. -/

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
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partner_absent (p F S H M d N i u k v j l : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hv : Γ ⊢[PRAAx] lt v N)
    (z : Γ ⊢[PRAAx] entry (degreeCounts (succ d) j N) v ≐ zero) :
    let Q := linear M d N i
    Γ ⊢[PRAAx] chunk p F S H (power p F S H Q k) (linear M d N u) v j l ≐ zero := by
  intro Q
  have hv' := lt_congr (.eqRefl _) (linear_count M d N u).eqSymm hv
  refine sum_zero_of_bounded _ _ _ ?_
  unfold Q
  ipra_enter [hw] with [hk,hv,hv',z] using [subst_product,subst_linear,subst_power,subst_count,
    subst_degreeCounts,subst_entry]
  ipra_scope w sh Δ shifting [p,F,S,H,M,d,N,i,u,k,v,j]
  refine (block_entry _ _ _ _ _ _ _ _ _ _ hv' hw).eqTrans (mul_eq_zero_of_left ?_)
  ipra_rw [linear_exponent M' d' N' u' v' hv] using [subst_eqb]
  refine eqb_of_ne (.impI ?_)
  have pos := power_digit_positive p' F' S' H' M' d' N' i' k' w j' v' hk.wk hv.wk hw.wk .hyp0
  exact (OrderTactics.ne_zero_of_one_le pos).impE z.wk


theorem block_absent (p F S H M d N i k v j l : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hv : Γ ⊢[PRAAx] lt v N)
    (z : Γ ⊢[PRAAx] entry (degreeCounts (succ d) j N) v ≐ zero) :
    let Q := linear M d N i
    Γ ⊢[PRAAx] chunk p F S H (power p F S H Q k) Q v j l ≐ zero :=
  partner_absent p F S H M d N i i k v j l hk hv z

#print axioms partner_absent
#print axioms block_absent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
