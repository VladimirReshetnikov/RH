import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearInput

/-! Compute the terms in the literal matrix product on the powered input.
Only the input vector is scaled. The product remains a lifted product. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (pointTerm point_term assignment assignment_coordinate)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at carryDotSum)
open HeckeColengthPackedMinor (modulus width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def args (p F S H Y X Q b m i d z l : PTm n) :=
  let v := input (pw p (succ H)) F X (volume Q b m) d z
  dotData (liftPacket p F S H) (liftTensor p F H) (block Y b i)
    (ReplaySource.vector v b m (slotSite b i) (MinorSubst.slotRow b i)) (slotOrdinal b i) zero l
ipra_subst args [ReplaySource.subst_vector,MinorSubst.subst_slotRow]

theorem dot_term (p F S H Y X Q b m i d z l a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) (ha : Γ ⊢[PRAAx] lt a m)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] inst2 dotBody a (args p F S H Y X Q b m i d z l) ≐
      rem (pw z (pw (succ d) (linearIndex b m i a)) * entry (slope p F S H Y X b m i a) l)
        (pw p (succ H)) := by
  unfold args
  refine (dot_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  have e := input_cell (pw p (succ H)) F X Q b m d z i a hi ha
  exact lift_scale_right_at p F S H (cell (block Y b i) (slotOrdinal b i) a)
    (entry X (linearIndex b m i a)) _ _ l hp hF hl (ReplaySource.from_scalar _ _ _ _ _ e)

theorem replay_dot (p F S H Y X Q b m i d z l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (ReplaySource.value p F S H Y
      (input (pw p (succ H)) F X (volume Q b m) d z) b m i) l ≐
      rem (ap2 (sumF dotBody) m (args p F S H Y X Q b m i d z l)) (pw p (succ H)) := by
  have fields := lift_fields (Γ := Γ) p F S H
  have pos := lift_positive p F S H hp
  have inside := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  unfold ReplaySource.value ReplaySource.dot
  refine (entry_congr (ReplaySource.row_as_sum _ _ _ _ _ _ _ pos).eqSymm (.eqRefl _)).eqTrans ?_
  exact (dot_at _ _ _ _ _ _ _ _ inside).eqTrans (congrAp2 remF (.eqRefl _) fields.andE₁)

#print axioms dot_term
#print axioms replay_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
