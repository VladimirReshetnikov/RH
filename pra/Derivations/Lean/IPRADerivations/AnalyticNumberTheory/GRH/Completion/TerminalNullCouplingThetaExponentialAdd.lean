import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAction

/-! The binomial expansion and the correction identity give the exponential addition law at each admissible order. -/

set_option autoImplicit false
set_option maxHeartbeats 2010000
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
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_self')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_cell (p k F R S X U D I C d A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) (i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let q := pw p k
    let B := perturbation p k F R S X I E
    let x := mainData p k F R S X d A
    let y := residualData p k F R S X U C E
    Γ ⊢[PRAAx] piece p k F R S X d m (inst2 rowBody i (rowData q F R S A B m)) ≐
      inst2 (crossBody mainBody residualBody) i (crossData q F R S x y m) := by
  intro q B x y
  refine (piece_congr _ _ _ _ _ _ _ (.eqRefl _) (row_body_at q F R S A B m i)).eqTrans ?_
  refine (split_cell p k F R S X U D I C d A E m i hp hs hq hF hR root h
    (Common.le_of_lt_succ hi)).eqTrans ?_
  exact ((cross_at mainBody residualBody q F R S x y m i).eqTrans
    (mul_pair_congr q F R S (main_at _ _ _ _ _ _ _ _ _) (residual_at _ _ _ _ _ _ _ _ _ _))).eqSymm

/-- Add X^I E to the exponent. Each cleared coefficient of the new
exponential is a Cauchy product at the same precision. -/
theorem exponential_add (p k F R S X U D I C d A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) :
    let q := pw p k
    let B := perturbation p k F R S X I E
    let x := mainData p k F R S X d A
    let y := residualData p k F R S X U C E
    Γ ⊢[PRAAx] mainTerm p k F R S X d (sumVector q F A B) m ≐
      cauchy mainBody residualBody q F R S x y m := by
  dsimp only [mainTerm]
  refine (piece_congr _ _ _ _ _ _ _ (.eqRefl _) (binomial _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine fold_action _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hp,hs,hq,hF,hR,root,h] using [subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_weight,subst_rowData,subst_perturbation,subst_crossData,
    subst_mainData,subst_residualData,pw]
  exact read_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hq hF hR root h _ hi

#print axioms exponential_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
