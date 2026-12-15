import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionFactorial

/-! Recover the rational target by cancelling a unit coordinate, without assuming target integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Project onto a coordinate where the twisting element has unit
entry u, and use the same inverse for all rows. -/
def untwist (p d u : PTm n) := scalarResidue p d (inverseNat u)
ipra_subst untwist [subst_scalarResidue,subst_inverseNat]

theorem cancel_twist (p d u y z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] le one u) (unit : Γ ⊢[PRAAx] neg (dvd p u))
    (hy : Γ ⊢[PRAAx] wellFormed y)
    (e : Γ ⊢[PRAAx] agreesAt p d (multiply y (natCode u)) (natCode z)) :
    Γ ⊢[PRAAx] agreesAt p d y (natCode (untwist p d u * z)) := by
  have hi : Γ ⊢[PRAAx] integral p (inverseNat u) := integral_normalize _ _ _ hp hu unit
  have h := agree_integral_factor hp hi e
  have cancel := (multiply_commutative _ _).eqTrans ((multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl y) (inverse_nat u hu)).eqTrans (multiply_one_right y hy)))
  exact agree_chain hp (agree_congr cancel (.eqRefl _) h)
    (VectorJet.multiply_natural z hp (scalar_residue p d _ hp hi))

#print axioms cancel_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
