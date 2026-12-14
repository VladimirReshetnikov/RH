import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinPower

/-! The two factors of a single term in the binomial expansion of the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The m-th summand for the uncorrected exponent after clearing
by p^d. The argument A is a coefficient of the m-th power. -/
def piece (p k F R S X d m A : PTm n) :=
  let q := pw p k
  scalarVector q F (weight p k d m)
    (monicMul q F R S (monicPower q F R S X ((p+one)*m)) A)
ipra_subst piece [subst_weight,subst_scalarVector,subst_monicMul,subst_monicPower]

def errorPiece (p k F R S X U C j B : PTm n) :=
  monicMul (pw p k) F R S (correction p k F R S X U C j) B
ipra_subst errorPiece [subst_monicMul,subst_correction]

theorem scalar_right_congr (q F a : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarVector q F a A ≐ scalarVector q F a B := by
  ipra_rw [e] using [subst_scalarVector]

/-- First take out the binomial multiplicity. The fixed parameter
power can then be split between the two factors. -/
theorem piece_pair (p k F R S X d I i j A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let mul := monicMul q F R S
    let P := monicPower q F R S X
    Γ ⊢[PRAAx] piece p k F R S X d (i+j)
        (scalarVector q F (binom (i+j) i) (mul A (mul (P (I*j)) B))) ≐
      scalarVector q F (weight p k d (i+j)) (scalarVector q F (binom (i+j) i)
        (mul (mul (P ((p+one)*i)) A) (mul (P (rootExponent p I j)) B))) := by
  intro q mul P
  refine scalar_right_congr _ _ _ ((monic_scalar_right q F R S _ _ _
    (le_trans Common.one_le_two hq) hF).eqTrans ?_)
  exact scalar_right_congr _ _ _ (bin_power q F R S X p I i j A B hq hF hR)

#print axioms scalar_right_congr
#print axioms piece_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
