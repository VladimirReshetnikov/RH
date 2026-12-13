import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomial

/-! Choose the degree-zero coordinate at every source address. After multiplying
by a Kronecker basis vector, the evaluation power is carried by that coordinate. -/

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
open TerminalJetResidueProducts (scaledCoordinates)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitTable (F U : PTm n) := sequence (var 1) U (coordinateVector F zero)
ipra_subst unitTable

theorem unit_table_at (F U j : PTm n) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] entry (unitTable F U) j ≐ coordinateVector F zero := by
  refine (sequence_decode (var 1) hj).eqTrans ?_
  ipra_eval []

theorem unit_input_at (q F U d z j : PTm n) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] entry (input q F (unitTable F U) U d z) j ≐
      scalarVector q F (pw z (pw (succ d) j)) (coordinateVector F zero) := by
  refine (input_at q F _ U d z j hj).eqTrans ?_
  ipra_rw [unit_table_at F U j hj] using [subst_scalarVector]

theorem monomial_times_scalar (p F S H e c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] lt e F) :
    Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F e)
      (scalarVector (pw p (succ H)) F c (coordinateVector F zero)) ≐
      scalarVector (pw p (succ H)) F c (coordinateVector F e) := by
  refine ReplaySource.lifted_to_scalar p F S H c _ _ ⟨_,_,rfl⟩ ?_
  unfold scaledCoordinates
  ipra_enter [hl] with [hp,he] using [subst_entry,subst_liftMul,subst_coordinateVector,
    subst_scalarVector,subst_prime]
  ipra_scope l sh Δ shifting [p,F,S,H,e,c]
  have hF := le_trans (Common.one_le_succ e') he
  have m := lift_mul_monomial p' F' S' H' e' zero hp
    (lt_congr (add_zero e').eqSymm (.eqRefl _) he)
  ipra_rw [add_zero] at m using [subst_coordinateVector]
  refine (lift_scale_right_at p' F' S' H' (coordinateVector F' e') _ _ c' l hp hF hl
    (scalar_vector_coordinates _ _ _ _)).eqTrans ?_
  exact congrAp2 remF (congrMul (.eqRefl _) (entry_congr m (.eqRefl _))) (.eqRefl _)

theorem unit_product (p F S H Q b m d z s i a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (ha : Γ ⊢[PRAAx] lt a m) (he : Γ ⊢[PRAAx] lt e F) :
    let j := address b m s i a
    let U := volume Q b m
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F e)
      (entry (input q F (unitTable F U) U d z) j) ≐
      scalarVector q F (pw z (pw (succ d) j)) (coordinateVector F e) := by
  intro j U q
  exact (product_congr _ _ _ (.eqRefl _)
    (unit_input_at q F U d z j (address_lt _ _ _ _ _ _ hs hi ha))).eqTrans
    (monomial_times_scalar _ _ _ _ _ _ hp he)

#print axioms unit_table_at
#print axioms unit_input_at
#print axioms monomial_times_scalar
#print axioms unit_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
