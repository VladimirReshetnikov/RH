import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitCell

/-! Two coefficient programs for the Cauchy product of the main and residual exponentials. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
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

/-- Parameters of the main exponential after clearing by p^d. -/
def mainData (p k F R S X d A : PTm n) :=
  pairT (pairT (pairT p k) (pairT F R)) (pairT (pairT S X) (pairT d A))
ipra_subst mainData

def mainBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  mainTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (sndT e) (var 0)

theorem main_at (p k F R S X d A i : PTm n) :
    Γ ⊢[PRAAx] inst2 mainBody i (mainData p k F R S X d A) ≐ mainTerm p k F R S X d A i := by
  ipra_eval [mainBody,mainData,subst_mainTerm]

/-- The correction uses the root unit U and the digit-sum scale C.
Its parameters do not depend on d. -/
def residualData (p k F R S X U C E : PTm n) :=
  pairT (mainData p k F R S X U C) E
ipra_subst residualData [subst_mainData]

def residualBody : PTm 2 :=
  let v := fstT (var 1)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  residualTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (var 1)) (var 0)

theorem residual_at (p k F R S X U C E j : PTm n) :
    Γ ⊢[PRAAx] inst2 residualBody j (residualData p k F R S X U C E) ≐
      residualTerm p k F R S X U C E j := by
  ipra_eval [residualBody,residualData,mainData,subst_residualTerm]

#print axioms main_at
#print axioms residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
