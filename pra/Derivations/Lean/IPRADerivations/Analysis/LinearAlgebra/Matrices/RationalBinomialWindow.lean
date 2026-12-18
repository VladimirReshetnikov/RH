import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBinomialPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumBlocks

/-!
# A fixed number of summands for the matrix binomial expansion

For every r < N the same length N suffices to compute (I+A)ʳ.
Terms above r vanish by the guarded definition of the binomial
coefficient.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBinomialPower

open_ipra
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb_above)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_zero_right matAdd_congr_matEq)
open RationalCyclicAction (power subst_power)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m r N : PTm n}

def terms : PTm 2 :=
  let a := var (n := 2) 1
  term (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0)

def inputs (A m r : PTm n) := pairT A (pairT m r)
ipra_subst inputs

theorem terms_at (A m r i : PTm n) :
    Γ ⊢[PRAAx] inst2 terms i (inputs A m r) ≐ term A m r i := by
  ipra_eval [terms,inputs,subst_term]

theorem terms_sum (A m r N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum terms N (inputs A m r) m) (partialSum A m r N) m m := by
  ipra_binduct N using [subst_matEq,subst_matSum,subst_inputs,subst_partialSum]
  · ipra_rw [sum_zero] using [subst_matEq]
    exact matSum_zero _ _ _
  · ipra_step [ih] using [subst_matEq,subst_matSum,subst_inputs,subst_partialSum]
    ipra_rw [sum_succ] using [subst_matEq]
    exact matEq_trans (matSum_succ _ _ _ _) (matAdd_congr_matEq ih (matEq_of_eq (terms_at _ _ _ _)))

private theorem extend (ih : Γ ⊢[PRAAx] lt r N ⟶ matEq (partialSum A m r N)
    (power (matAdd (identityMat m) A m m) m r) m m)
    (b : Γ ⊢[PRAAx] lt r (succ N)) :
    Γ ⊢[PRAAx] matEq (partialSum A m r (succ N)) (power (matAdd (identityMat m) A m m) m r) m m := by
  ipra_cases Order.lt_succ_cases b as [high,eq] with [ih]
  · ipra_rw [sum_succ] using [subst_matEq]
    unfold term
    ipra_rw [gb_above high] using [subst_matEq,subst_matAdd,subst_scaleMat,subst_natCode]
    exact matEq_trans (matAdd_congr_matEq (ih.impE high) (scale_zero _ _ _)) (matAdd_zero_right _ _ _)
  · ipra_rw [← eq] using [subst_matEq,subst_partialSum]
    exact expansion _ _ _

theorem expansion_upto (A m : PTm n) (b : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] matEq (matSum terms N (inputs A m r) m) (power (matAdd (identityMat m) A m m) m r) m m := by
  refine matEq_trans (terms_sum _ _ _ _) ?_
  suffices aux : Γ ⊢[PRAAx] lt r N ⟶ matEq (partialSum A m r N)
      (power (matAdd (identityMat m) A m m) m r) m m from aux.impE b
  ipra_binduct N using [subst_matEq,subst_partialSum,subst_power,subst_matAdd,subst_identityMat]
  · exact .impI (le_lt_absurd _ (zero_le _) Prf.hyp0)
  · ipra_step [ih] using [subst_matEq,subst_partialSum,subst_power,subst_matAdd,subst_identityMat]
    exact .impI (extend ih.wk Prf.hyp0)

#print axioms terms_at
#print axioms terms_sum
#print axioms expansion_upto

end LeanProofs.IPRA.Analysis.RationalBinomialPower
