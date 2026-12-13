import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitComponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDot

/-! Compare one term of a replayed dot product with the evaluation power at
the same source address. The direction label selects its output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (powerSites subst_powerSites)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitArgs (p F S H Q b m d z Y s i k l : PTm n) :=
  dotData (liftPacket p F S H) (liftTensor p F H) Y
    (ReplaySource.vector (unitValues p F H Q b m d z) b m s i) k zero l
ipra_subst unitArgs [ReplaySource.subst_vector]

theorem unit_dot_term (p F S H Q b m d z Y s i k l a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (hl : Γ ⊢[PRAAx] lt l F) (ha : Γ ⊢[PRAAx] lt a m) (he : Γ ⊢[PRAAx] lt e F)
    (row : Γ ⊢[PRAAx] cell Y k a ≐ coordinateVector F e) :
    Γ ⊢[PRAAx] qAgrees p (succ H)
      (visibleNat (inst2 dotBody a (unitArgs p F S H Q b m d z Y s i k l)))
      (qmul (visibleNat (eqb l e)) (cell (entry (powerSites (succ d) (visibleNat z) Q b m) s) i a)) := by
  refine q_agree_congr (visible_congr (Prf.eqSymm ?_)) (.eqRefl _)
    (unit_read p F S H Q b m d z s i a e hp hs hi ha he l hl)
  unfold unitArgs
  refine (dot_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact entry_congr (product_congr _ _ _ row
    (ReplaySource.vector_at _ _ _ _ _ _ ha)) (.eqRefl _)

theorem unit_dot_remainder (p F S H Q b m d z Y s i k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k) l ≐
      rem (ap2 (sumF dotBody) m (unitArgs p F S H Q b m d z Y s i k l)) (pw p (succ H)) := by
  have fields := lift_fields (Γ := Γ) p F S H
  have inside := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  unfold ReplaySource.dot
  refine (entry_congr (ReplaySource.row_as_sum _ _ _ _ _ _ _
    (lift_positive p F S H hp)).eqSymm (.eqRefl _)).eqTrans ?_
  exact (dot_at _ _ _ _ _ _ _ _ inside).eqTrans (congrAp2 remF (.eqRefl _) fields.andE₁)

#print axioms unit_dot_term
#print axioms unit_dot_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
