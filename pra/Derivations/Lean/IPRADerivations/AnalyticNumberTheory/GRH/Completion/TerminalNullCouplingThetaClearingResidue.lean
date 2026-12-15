import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalarDrop
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClearingResidue
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Read a rescaled coefficient from a local derivative residue

Compare the two integral rational products before reduction. This
allows an arbitrary residue representative for the original product. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open RationalArithmetic (multiply)
open RationalFactorialIntegral (change_factor factorial_clear factorial_bound)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open ModularArithmetic (clearingResidue)
open Valuation (val)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open GaussianRationalSyntheticBounds (natCode_multiply natCode_congr)
open ModularArithmetic (clearing_identity clearing_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem regroup (a b x : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode a) x) (natCode b) ≐ multiply (natCode (a*b)) x := by
  refine (multiply_associative _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) (multiply_commutative _ _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr (natCode_multiply _ _) (.eqRefl _))

theorem scalar_clearing (p h k a x r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] le (val p a) k)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode a) x))
    (hr : Γ ⊢[PRAAx] agreesAt p h (multiply (natCode a) x) (natCode r)) :
    Γ ⊢[PRAAx] scalarResidue p h (multiply (natCode (pw p k)) x) ≐ clearingResidue p h k a r := by
  let b := quo a (pw p (val p a))
  let t := pw p (monus k (val p a))
  have iy := change_factor p _ _ x hp ha
    (Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) k))
    (le_congr (.eqRefl _) (RationalPrimeValuation.val_prime_power p k hp).eqSymm hk) hi
  have eq := (regroup (Γ := Γ) (pw p k) b x).eqTrans
    ((multiply_congr (natCode_congr (clearing_identity p k a hp hk)) (.eqRefl x)).eqTrans
      (regroup a t x).eqSymm)
  have left := agree_congr eq (.eqRefl _)
    (VectorJet.multiply_natural b hp (scalar_residue p h _ hp iy))
  have both := agree_chain hp (VectorJet.reverse_agreement hp left) (VectorJet.multiply_natural t hp hr)
  exact clearing_residue p h k a r _ hp hh ha (scalar_residue_lt p h _ hp)
    (SourceEvaluation.residues hp (q_agree_embed hp both))

#print axioms scalar_clearing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
