import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerContractionStrip

/-! The partner variable multiplies the coefficient at its predecessor label. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

theorem partner_block (p F S H M d Q b m s t r k j l v a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount Q b)))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount Q b)) (slotCount Q b) ≐ succ k)
    (hv : Γ ⊢[PRAAx] lt v (slotCount Q b)) (hl : Γ ⊢[PRAAx] lt l F)
    (pos : Γ ⊢[PRAAx] le one (entry (degreeCounts (succ d) j (slotCount Q b)) v))
    (ha : Γ ⊢[PRAAx] lt a m) :
    let q := pw p (succ H)
    let N := slotCount Q b
    let A := degreeCounts (succ d) (monus j (pw (succ d) v)) N
    let X := strip q F M Q b m s r
    let Y := strip q F M Q b m t r
    Γ ⊢[PRAAx] rem (inst2 columnBody a (columnData p F S H M d N b m s t r k j l v)) q ≐
      entry (scalarVector q F (multinomial A N) (monomialTerm p F S H A X Y N v a)) l := by
  intro q N A X Y
  have hb := Common.one_le_succ (Γ := Γ) d
  have fit := place_le_index _ _ _ _ hb hj hv pos
  have law := power_coefficient p F S H M d N (address b m s r a) X a k (monus j (pw (succ d) v))
    hp hF (strip_row q F M Q b m s r a ha) (le_of_lt hk)
    (lt_of_le_of_lt (Common.monus_le_self _ _) hj) (lower_degree _ _ _ _ _ hb hj hv pos deg)
  have label := normalized_at _ _ _ _ _ _ _ _ (strip_row q F M Q b m t r a ha) hv
  refine (congrAp2 remF (column_body_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (block_linear p F S H (primary p F S H M d N b m s r k a) M d N (address b m t r a)
    v j l hp hF hv fit hl).eqTrans (entry_congr ?_ (.eqRefl _))
  refine (product_congr _ _ _ (.eqRefl _) law).eqTrans ?_
  refine (normalized_mul _ _ _ _ _ _ _ _ hp hF label).eqTrans ?_
  dsimp only [monomialTerm]
  ipra_rw [lift_comm p F S H (cell Y v a) (liftMonomial p F S H X a A N) hp hF]
    using [subst_scalarVector]

#print axioms partner_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
