import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInversePowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerPlateau
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Recovering the missing constant trace

Suppose AB = I. Shift both trace tests by Aᵖ, where p ≤ m² is a
stopping index for the powers of B. Testing on Bʲ for j < p now asks
only for positive powers of A. Extending to j = p cancels the shift.
This works for arbitrary test matrices X and Y. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArgmin (rationalEq)
open RationalDivision (recode_eq_of_rationalEq)
open RationalEqualizerTrace (moment sameMoments subst_moment)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_well_formed matTrace_congr_matEq matTrace_mul_cyclic)
open RationalNormalForm (normalize_fixed_point)
open RationalPowerFit (powerPlateau powerPlateau_le plateau_moment)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y m p j N : PTm n}

theorem trace_code_eq {U V d : PTm n} (h : Γ ⊢[PRAAx] rationalEq (matTrace U m) (matTrace V d)) :
    Γ ⊢[PRAAx] matTrace U m ≐ matTrace V d :=
  (normalize_fixed_point _ (matTrace_well_formed U m)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq h).eqTrans (normalize_fixed_point _ (matTrace_well_formed V d)))

theorem reverse_moment (X : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] moment B (matMul X (power A m p) m m m) m j ≐
      projectedTrace A X m (succ (monus p (succ j))) := by
  have e := power_mul_inverse_of_le inv (le_of_lt hj)
  ipra_rw [Common.monus_succ_of_lt hj] at e using [subst_matEq,subst_power]
  have q := matEq_trans (matMul_assoc X _ _ _ _ _ _) (matMul_congr_right X m m m e)
  exact (matTrace_congr_matEq q).eqTrans (matTrace_mul_cyclic _ _ _ _)

theorem reverse_agreement
    (inv : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] sameProjectedTraces A X m A Y m N)
    (b : Γ ⊢[PRAAx] le p N) :
    Γ ⊢[PRAAx] sameMoments B (matMul X (power A m p) m m m) (matMul Y (power A m p) m m m) m p := by
  unfold sameMoments
  ipra_enter [hj] with [inv,h,b] using [subst_moment,subst_matMul,subst_power,subst_matEq,
    subst_identityMat,subst_sameProjectedTraces]
  ipra_scope i sh Δ
  have a := projected_at h (lt_of_lt_of_le (Common.monus_succ_lt _ _ hj) b)
  exact (reverse_moment (sh X) inv hj).eqTrans
    ((trace_code_eq a).eqTrans (reverse_moment (sh Y) inv hj).eqSymm)

theorem trace_eq_of_positive_traces
    (inv : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] sameProjectedTraces A X m A Y m N)
    (b : Γ ⊢[PRAAx] le (powerPlateau B m) N) :
    Γ ⊢[PRAAx] matTrace X m ≐ matTrace Y m := by
  have e := plateau_moment (reverse_agreement inv h b)
  have t (Z : PTm n) := matTrace_congr_matEq (matMul_inverse_pair_right Z m
    (power_mul_inverse (powerPlateau B m) inv))
  exact (t X).eqSymm.eqTrans (e.eqTrans (t Y))

theorem trace_eq_of_square_tests
    (inv : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] sameProjectedTraces A X m A Y m (m*m)) :
    Γ ⊢[PRAAx] matTrace X m ≐ matTrace Y m :=
  trace_eq_of_positive_traces inv h (powerPlateau_le B m)

#print axioms trace_code_eq
#print axioms reverse_moment
#print axioms reverse_agreement
#print axioms trace_eq_of_positive_traces
#print axioms trace_eq_of_square_tests

end LeanProofs.IPRA.Analysis.RationalCyclicAction
