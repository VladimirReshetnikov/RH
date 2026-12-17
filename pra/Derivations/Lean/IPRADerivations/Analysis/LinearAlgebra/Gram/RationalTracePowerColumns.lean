import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrbitUnit

/-! # The degree-one generator of an integral power basis -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat subst_colOfMat
  inRegAlg isRatAlg inRegAlg_congr_matEq inRegAlg_regRep regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h j : PTm n}

theorem generator_step (basis : Γ ⊢[PRAAx] powerBasis E h) (hj : Γ ⊢[PRAAx] lt (succ j) h) :
    Γ ⊢[PRAAx] matEq (matMul (entry E one) (stdCol h j) h h one) (stdCol h (succ j)) h one := by
  have hh : Γ ⊢[PRAAx] lt one h := by ipra_le! with [hj]
  have low : Γ ⊢[PRAAx] lt j h := le_trans (le_succ_self _) hj
  have row : Γ ⊢[PRAAx] powerRow E h one := by
    ipra_elim basis at one with [hh] using [powerBasis,subst_powerRow]
  have sum : Γ ⊢[PRAAx] one+j ≐ succ j := by ipra_ring
  have ltj := lt_congr sum.eqSymm (.eqRefl _) hj
  refine matEq_trans (matMul_stdCol _ _ _ _ low) ?_
  ipra_rw [← sum] using [subst_matEq,subst_stdCol]
  ipra_elim row at j with [low,ltj] using [powerRow,subst_matEq,subst_colOfMat,subst_entry,subst_stdCol]

theorem generator_column (basis : Γ ⊢[PRAAx] powerBasis E h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul (power (entry E one) h j) (stdCol h zero) h h one)
      (stdCol h j) h one := by
  ipra_binduct_upto j using [subst_matEq,subst_matMul,subst_power,subst_entry,subst_stdCol]
  · ipra_rw [power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_left _ _ _
  · ipra_step [ih,hi] with [basis,hj] using [subst_powerBasis,subst_matEq,subst_matMul,subst_power,
      subst_entry,subst_stdCol]
    ipra_rw [power_succ] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ ih) (generator_step basis (lt_of_le_of_lt hi hj)))

theorem generator_cyclic (basis : Γ ⊢[PRAAx] powerBasis E h) :
    Γ ⊢[PRAAx] cyclicColumns (entry E one) h := by
  unfold cyclicColumns
  ipra_enter [hj] with [basis] using [subst_powerBasis,subst_matEq,subst_matMul,subst_power,
    subst_entry,subst_stdCol]
  exact generator_column basis hj

theorem regular_entry (alg : Γ ⊢[PRAAx] isRatAlg E a h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] inRegAlg E a h (entry E j) :=
  inRegAlg_congr_matEq (regRep_stdCol _ _ _ hj) (inRegAlg_regRep _ _ _ _ alg)

#print axioms generator_cyclic
#print axioms regular_entry

end LeanProofs.IPRA.Analysis.RationalMetricGraph
