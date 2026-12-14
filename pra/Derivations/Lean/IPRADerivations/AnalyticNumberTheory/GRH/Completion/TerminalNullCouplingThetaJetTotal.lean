import IPRADerivations.Algebra.FiniteSeries.TotalOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetExponentialAdd

/-! Sum the order identities through m with all N series coefficients retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

def jetExponential (p k F R S X d N A m : PTm n) :=
  jetSum jetMainBody (pw p k) F N (succ m) (jetMainData p k F R S X d N A)
ipra_subst jetExponential [subst_jetSum,subst_jetMainData]

def jetCorrection (p k F R S X U C N E m : PTm n) :=
  jetSum jetResidualBody (pw p k) F N (succ m) (jetResidualData p k F R S X U C N E)
ipra_subst jetCorrection [subst_jetSum,subst_jetResidualData]

theorem jet_exponential_sum (p k F R S X U D I C d N A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    let x := jetMainData p k F R S X d N A
    let y := jetResidualData p k F R S X U C N E
    Γ ⊢[PRAAx] jetExponential p k F R S X d N (jetAdd q F N A B) m ≐
      jetCauchy jetMainBody (jetPrefixBody jetResidualBody) q F R S N x (jetPrefixData q F N y) m := by
  dsimp only
  refine jet_triangle_sum _ _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  unfold jetRowsThrough
  ipra_enter [hi] with [hp,hs,hq,hF,hR,root,h] using [subst_prime,TerminalJetExponential.subst_scales,
    subst_monicPower,subst_scalarVector,subst_jetMainData,subst_jetPerturbation,
    subst_jetResidualData,subst_jetAdd,pw]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,U,D,I,C,d,N,A,E]
  have leq := Common.le_of_lt_succ hi
  exact (jet_main_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (jet_exponential_add p' k' F' R' S' X' U' D' I' C' d' N' A' E' i hp hs hq hF hR root
      (le_trans (add_le_add₂ leq leq) h))

#print axioms jet_exponential_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
