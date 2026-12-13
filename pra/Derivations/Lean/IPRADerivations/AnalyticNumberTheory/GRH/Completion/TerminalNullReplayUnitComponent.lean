import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInput

/-! Read the selected coefficient of a single powered source variable.
The reading at every other coordinate vanishes. -/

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
open MinorSubst (powerSites)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitValues (p F H Q b m d z : PTm n) :=
  input (pw p (succ H)) F (unitTable F (volume Q b m)) (volume Q b m) d z
ipra_subst unitValues

def unitComponent (p F S H Q b m d z s i a e l : PTm n) :=
  entry (liftMul p F S H (coordinateVector F e)
    (entry (unitValues p F H Q b m d z) (address b m s i a))) l
ipra_subst unitComponent

variable (p F S H Q b m d z s i a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (ha : Γ ⊢[PRAAx] lt a m) (he : Γ ⊢[PRAAx] lt e F)

include hp hs hi ha he

theorem unit_component (l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] unitComponent p F S H Q b m d z s i a e l ≐
      rem (pw z (pw (succ d) (address b m s i a)) * eqb l e) (pw p (succ H)) := by
  refine (entry_congr (unit_product _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi ha he)
    (.eqRefl l)).eqTrans ?_
  exact (scalar_vector_at _ _ _ _ _ hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (coordinate_vector_at _ _ _ hl)) (.eqRefl _))

theorem unit_selected :
    Γ ⊢[PRAAx] unitComponent p F S H Q b m d z s i a e e ≐
      rem (pw z (pw (succ d) (address b m s i a))) (pw p (succ H)) := by
  refine (unit_component _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi ha he _ he).eqTrans ?_
  exact congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (by ipra_ring)) (.eqRefl _)

theorem unit_absent (l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) (miss : Γ ⊢[PRAAx] neg (l ≐ e)) :
    Γ ⊢[PRAAx] unitComponent p F S H Q b m d z s i a e l ≐ zero := by
  refine (unit_component _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi ha he _ hl).eqTrans ?_
  exact (congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_ne miss)).eqTrans (mul_zero _))
    (.eqRefl _)).eqTrans (rem_zero _)

theorem unit_read (l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] qAgrees p (succ H) (visibleNat (unitComponent p F S H Q b m d z s i a e l))
      (qmul (visibleNat (eqb l e)) (cell (entry (powerSites (succ d) (visibleNat z) Q b m) s) i a)) := by
  refine q_agree_congr (.eqRefl _) ?_ (visible_remainder _ _ _ _ hp
    (unit_component _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi ha he l hl))
  exact (visible_mul _ _).eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_congr (.eqRefl _) (SourceEvaluation.power_entry _ _ _ _ _ _ _ _ hs hi ha).eqSymm))

#print axioms unit_component
#print axioms unit_selected
#print axioms unit_absent
#print axioms unit_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
