import IPRADerivations.Algebra.FiniteSeries.PrefixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExponentialAdd

/-! Sum the perturbed exponential with a shared cutoff on total order. -/

set_option autoImplicit false
set_option maxHeartbeats 1710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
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
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Truncate after order m. At each left index i the correction is
summed through m − i, keeping exactly the pairs of total order ≤ m. -/
theorem exponential_total (p k F R S X U D I C d A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) :
    let q := pw p k
    let B := perturbation p k F R S X I E
    let x := mainData p k F R S X d A
    let y := residualData p k F R S X U C E
    let z := mainData p k F R S X d (sumVector q F A B)
    Γ ⊢[PRAAx] residueVectorSumFold mainBody q F (succ m) z ≐
      cauchy mainBody (prefixBody residualBody) q F R S x (prefixData q F y) m := by
  dsimp only
  refine triangle_sum mainBody residualBody mainBody _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  unfold rowsThrough
  ipra_enter [hi] with [hp,hs,hq,hF,hR,root,h] using [subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_mainData,subst_perturbation,subst_residualData,subst_sumVector,pw]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,U,D,I,C,d,A,E]
  have leq := Common.le_of_lt_succ hi
  exact (main_at _ _ _ _ _ _ _ _ _).eqTrans
    (exponential_add p' k' F' R' S' X' U' D' I' C' d' A' E' i hp hs hq hF hR root
      (le_trans (add_le_add₂ leq leq) h))

#print axioms exponential_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
