import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitInput

/-! Multiplication by the canonical input retains the residue of every direction coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (unitWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_certified)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_unit (p F S H X l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (liftMul p F S H X (coordinateVector F zero)) l ≐
      rem (entry X l) (pw p (succ H)) := by
  let P := liftPacket p F S H
  let q := pw p (succ H)
  let W := prescribedMonicWord p (succ H) F
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt W (pw q F) := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  have cert := raw_packet_tensor_unit_certified q F (liftTensor p F H) S
    (monic_tensor_unit_search_succeeds q F W hq hF fit)
  have f := lift_fields (Γ := Γ) p F S H
  have left := lift_comm p F S H X (coordinateVector F zero) hp hF
  have act : Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F zero) X ≐ liftMul p F S H (unit P) X :=
    HeckeColengthResidueAlgebra.product_congr _ _ _ (lift_unit_monomial p F S H hp hF).eqSymm (.eqRefl X)
  refine (entry_congr (left.eqTrans act) (.eqRefl l)).eqTrans ?_
  exact (certified_left_unit_at P (liftTensor p F H) (unitWord P) X l (lift_positive p F S H hp) cert
    (lt_congr (.eqRefl _) f.andE₂.eqSymm hl)).eqTrans (congrAp2 remF (.eqRefl _) f.andE₁)

theorem slope_unit (p F S H Y Q b m i k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (slope p F S H Y (unitTable F (volume Q b m)) b m i k) l ≐
      rem (entry (cell (block Y b i) (slotOrdinal b i) k) l) (pw p (succ H)) := by
  unfold slope
  ipra_rw [unit_table_at F _ _ (linear_index_lt Q b m i k hi hk)] using [subst_liftMul,subst_entry]
  exact direction_unit p F S H _ l hp hF hl

#print axioms direction_unit
#print axioms slope_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
