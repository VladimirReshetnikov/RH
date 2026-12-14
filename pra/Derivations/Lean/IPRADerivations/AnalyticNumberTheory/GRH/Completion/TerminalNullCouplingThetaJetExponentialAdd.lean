import IPRADerivations.Algebra.FiniteSeries.IteratedProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetFactors

/-! Exponential addition for coefficient tables at independent series degree and exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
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

private theorem jet_read_cell (p k F R S X U D I C d N A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) (i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    let x := jetMainData p k F R S X d N A
    let y := jetResidualData p k F R S X U C N E
    Γ ⊢[PRAAx] jetPiece p k F R S X d N m (inst2 jetRowBody i (tripleData q F R S N A B m)) ≐
      inst2 (jetCrossBody jetMainBody jetResidualBody) i (jetCrossData q F R S N x y m) := by
  intro q B x y
  refine (jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_row_body q F R S N A B m i)).eqTrans ?_
  refine (jet_split_cell p k F R S X U D I C d N A E m i hp hs hq hF hR root h
    (Common.le_of_lt_succ hi)).eqTrans ?_
  exact ((jet_cross_at jetMainBody jetResidualBody q F R S N x y m i).eqTrans
    (jet_mul_congr q F R S N (jet_main_at _ _ _ _ _ _ _ _ _ _)
      (jet_residual_at _ _ _ _ _ _ _ _ _ _ _))).eqSymm

/-- Each order of the perturbed exponential agrees through all N
retained series coefficients. The clearing power depends on m alone. -/
theorem jet_exponential_add (p k F R S X U D I C d N A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    let x := jetMainData p k F R S X d N A
    let y := jetResidualData p k F R S X U C N E
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N (jetAdd q F N A B) m ≐
      jetCauchy jetMainBody jetResidualBody q F R S N x y m := by
  dsimp only [jetMainTerm]
  refine (jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) (jet_binomial _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine jet_sum_action _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hp,hs,hq,hF,hR,root,h] using [subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_weight,subst_tripleData,subst_jetPerturbation,subst_jetCrossData,
    subst_jetMainData,subst_jetResidualData,pw]
  exact jet_read_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hq hF hR root h _ hi

#print axioms jet_exponential_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
