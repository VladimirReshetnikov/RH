import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerLattice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # Conjugating a finite cyclic action

A change of rational basis preserves the period and the canonical
determinant code of I − U. If only a disjunction of two periods is
known, their product suffices to compute a single local basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans recode_eq_of_rationalEq)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalLattice (conjugate determinant_conjugate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matMul_sub_right matSub_congr_matEq)
open RationalNormalForm (normalize_fixed_point)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B U m N r s : PTm n}

theorem period_multiple (k : PTm n)
    (per : Γ ⊢[PRAAx] matEq (power U m r) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power U m (k*r)) (identityMat m) m m := by
  ipra_binduct k using [subst_matEq,subst_power,subst_identityMat]
  · ipra_rw [zero_mul,power_zero] using [subst_matEq,subst_power]
    exact matEq_refl _ _ _
  · ipra_step [ih] with [per] using [subst_matEq,subst_power,subst_identityMat]
    ipra_rw [succ_mul] using [subst_matEq,subst_power]
    exact matEq_trans (power_add _ _ _ _)
      (matEq_trans (matMul_congr_left _ _ _ _ ih) (matEq_trans (matMul_id_left _ _ _) per))

theorem common_period
    (per : Γ ⊢[PRAAx] matEq (power U m r) (identityMat m) m m ⋎
      matEq (power U m s) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power U m (r*s)) (identityMat m) m m := by
  ipra_cases per as [a,b]
  · ipra_rw [mul_comm r s] using [subst_matEq,subst_power]
    exact period_multiple s a
  · exact period_multiple r b

theorem power_conjugate (U j : PTm n) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] matEq (power (conjugate B U m) m j) (conjugate B (power U m j) m) m m := by
  let V := conjugate B U m
  let Y := power V m j
  let L := leftInverse B m m
  have inv := left_inverse B m m rank
  have rev := right_of_equal_width (.eqRefl m) inv
  have move : Γ ⊢[PRAAx] matEq (matMul V B m m m) (matMul B U m m m) m m :=
    matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ _ _ _ inv) (matMul_id_right _ _ _))
  exact matEq_trans (matEq_symm (matMul_id_right Y m m))
    (matEq_trans (matMul_congr_right Y m m m (matEq_symm rev))
      (matEq_trans (matEq_symm (matMul_assoc Y B L m m m m))
        (matMul_congr_left L m m m (power_intertwine j move))))

theorem period_conjugate (rank : Γ ⊢[PRAAx] fullColumns B m m)
    (per : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power (conjugate B U m) m N) (identityMat m) m m := by
  let L := leftInverse B m m
  have rev := right_of_equal_width (.eqRefl m) (left_inverse B m m rank)
  refine matEq_trans (power_conjugate U N rank) ?_
  exact matEq_trans (matMul_congr_left L m m m
    (matEq_trans (matMul_congr_right B m m m per) (matMul_id_right B m m))) rev

theorem difference_conjugate (U : PTm n) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] matEq (conjugate B (difference U m) m)
      (difference (conjugate B U m) m) m m := by
  let L := leftInverse B m m
  have inv := right_of_equal_width (.eqRefl m) (left_inverse B m m rank)
  refine matEq_trans (matMul_congr_left L m m m (matMul_sub_right B (identityMat m) U m m m)) ?_
  refine matEq_trans (matMul_sub_left _ _ _ _ _ _) (matSub_congr_matEq ?_ (matEq_refl _ _ _))
  exact matEq_trans (matMul_congr_left L m m m (matMul_id_right B m m)) inv

theorem determinant_difference_conjugate (U : PTm n) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] determinant (difference (conjugate B U m) m) m ≐ determinant (difference U m) m := by
  have eq := rationalEq_trans (rationalEq_symm (determinant_congr_matEq _ _ _
    (difference_conjugate U rank))) (determinant_conjugate _ rank)
  exact (normalize_fixed_point _ (determinant_well_formed _ _)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq eq).eqTrans (normalize_fixed_point _ (determinant_well_formed _ _)))

theorem shift_conjugate (U j : PTm n) (rank : Γ ⊢[PRAAx] fullColumns B m m) :
    Γ ⊢[PRAAx] rationalEq (determinant (difference (power (conjugate B U m) m j) m) m)
      (determinant (difference (power U m j) m) m) :=
  rationalEq_trans (determinant_congr_matEq _ _ _
    (matSub_congr_matEq (matEq_refl _ _ _) (power_conjugate U j rank)))
    (rationalEq_of_eq (determinant_difference_conjugate _ rank))

theorem integral_of_two_periods (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le one s)
    (per : Γ ⊢[PRAAx] matEq (power U m r) (identityMat m) m m ⋎
      matEq (power U m s) (identityMat m) m m) :
    let V := periodOperator p U m (r*s)
    Γ ⊢[PRAAx] integralRect p V m m ⋏
      determinant (difference V m) m ≐ determinant (difference U m) m ⋏
      (matEq (power V m r) (identityMat m) m m ⋎ matEq (power V m s) (identityMat m) m m) := by
  have hn := Common.one_le_mul r s hr hs
  have rank := periodBasis_full U m hp hn
  refine .andI (periodOperator_integral hp hn (common_period per))
    (.andI (determinant_difference_conjugate U rank) ?_)
  ipra_cases per as [a,b] with [rank]
  · exact .orI₁ (period_conjugate rank a)
  · exact .orI₂ (period_conjugate rank b)

#print axioms power_conjugate
#print axioms shift_conjugate
#print axioms period_conjugate
#print axioms determinant_difference_conjugate
#print axioms integral_of_two_periods

end LeanProofs.IPRA.Analysis.RationalCyclicAction
