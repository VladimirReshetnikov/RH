import IPRADerivations.Algebra.FiniteSeries.CoefficientBinomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMulPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate

/-! The weighted binomial cell at position i factors at the complementary indices i and m minus i. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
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
open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mainTerm (p k F R S X d A i : PTm n) :=
  piece p k F R S X d i (monicPower (pw p k) F R S A i)
ipra_subst mainTerm [subst_piece,subst_monicPower]

def residualTerm (p k F R S X U C E j : PTm n) :=
  errorPiece p k F R S X U C j (monicPower (pw p k) F R S E j)
ipra_subst residualTerm [subst_errorPiece,subst_monicPower]

def perturbation (p k F R S X I E : PTm n) :=
  monicMul (pw p k) F R S (monicPower (pw p k) F R S X I) E
ipra_subst perturbation [subst_monicMul,subst_monicPower]

theorem piece_congr (p k F R S X d : PTm n) {m n' A B : PTm n}
    (e : Γ ⊢[PRAAx] m ≐ n') (f : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] piece p k F R S X d m A ≐ piece p k F R S X d n' B := by
  ipra_rw [e,f] using [subst_piece]

private theorem binom_index (i : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] binom a i ≐ binom b i := by
  ipra_rw [h] using [binom,bden,fact]

theorem split_cell (p k F R S X U D I C d A E m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d) (hi : Γ ⊢[PRAAx] le i m) :
    let q := pw p k
    let B := perturbation p k F R S X I E
    Γ ⊢[PRAAx] piece p k F R S X d m (cell q F R S A B m i) ≐
      monicMul q F R S (mainTerm p k F R S X d A i)
        (residualTerm p k F R S X U C E (monus m i)) := by
  intro q B
  have e := eq_add_of_le hi
  have ev := error_power q F R S X I E (monus m i) hq hF hR
  refine (piece_congr p k F R S X d e (scalar_congr q F (binom_index i e)
    (mul_pair_congr q F R S (.eqRefl (monicPower q F R S A i)) ev))).eqTrans ?_
  exact separate p k F R S X U D I C d i (monus m i) _ _ hp hs hq hF hR root
    (le_congr (congrAdd e e) (.eqRefl _) h)

#print axioms piece_congr
#print axioms split_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
