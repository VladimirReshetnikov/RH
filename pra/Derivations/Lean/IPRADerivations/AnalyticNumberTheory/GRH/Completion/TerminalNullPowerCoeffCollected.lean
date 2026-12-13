import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffPartner
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerContractionColumn

/-! Sum every common source column for a specified positive partner digit. -/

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
open MinorSubst (address subst_address)
open ReplayLinear (strip subst_strip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem collected_partner (p F S H M d Q b m s t r k j l v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount Q b)))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount Q b)) (slotCount Q b) ≐ succ k)
    (hv : Γ ⊢[PRAAx] lt v (slotCount Q b)) (hl : Γ ⊢[PRAAx] lt l F)
    (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts (succ d) j (slotCount Q b)) v)) :
    let q := pw p (succ H)
    let N := slotCount Q b
    let A := degreeCounts (succ d) (monus j (pw (succ d) v)) N
    let X := strip q F M Q b m s r
    let Y := strip q F M Q b m t r
    Γ ⊢[PRAAx] rem (columnBlock p F S H M d N b m s t r k j l v) q ≐
      entry (couplingCoefficient p F S H A X Y N v m) l := by
  dsimp only [columnBlock]
  refine column_contraction _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl ?_
  ipra_enter [ha] with [hp,hF,hk,hj,deg,hv,hl,pos] using [subst_prime,subst_slotCount,subst_columnData,
    subst_strip,subst_degreeCounts,subst_entry,subst_multinomial,totalDegree]
  ipra_scope a sh Δ shifting [p,F,S,H,M,d,Q,b,m,s,t,r,k,j,l,v]
  exact partner_block p' F' S' H' M' d' Q' b' m' s' t' r' k' j' l' v' a hp hF hk hj deg hv hl pos ha

#print axioms collected_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
