import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerDetection

/-! # Two cut-trace comparisons determine every power trace

Test X and Y against the two right factors X and Y. Subtracting
the comparisons gives zero detector for X − Y, so their traces
against all powers of A agree. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE_congr reflexive)
open RationalCyclicAction (power)
open RationalDivision (subtract subtract_congr subtract_self add_subtract_cancel add_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_sub
  matTrace_well_formed matSub matMul_sub_left)
open RationalMetricTraceInequalities (selfAdjoint)
open RationalNormalForm (normalize_fixed_point)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A X Y m : PTm n}

namespace RationalMatrixTraceAndProjectors

theorem matTrace_sub_mul (X Y Z m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (matSub X Y m m) Z m m m) m ≐
      subtract (matTrace (matMul X Z m m m) m) (matTrace (matMul Y Z m m m) m) :=
  (matTrace_congr_matEq (matMul_sub_left X Y Z m m m)).eqTrans (matTrace_sub _ _ _)

theorem matTrace_eq_of_sub_mul_zero {Z : PTm n}
    (h : Γ ⊢[PRAAx] matTrace (matMul (matSub X Y m m) Z m m m) m ≐ scalarZero) :
    Γ ⊢[PRAAx] matTrace (matMul X Z m m m) m ≐ matTrace (matMul Y Z m m m) m := by
  have z := (matTrace_sub_mul X Y Z m).eqSymm.eqTrans h
  exact ipra_chain [← normalize_fixed_point _ (matTrace_well_formed _ _),
    ← add_subtract_cancel _ _, add_congr z (.eqRefl _), add_zero_left _,
    normalize_fixed_point _ (matTrace_well_formed _ _)]

#print axioms matTrace_sub_mul
#print axioms matTrace_eq_of_sub_mul_zero

end RationalMatrixTraceAndProjectors

namespace RationalEqualizerTrace

open RationalMatrixTraceAndProjectors (matTrace_sub_mul matTrace_eq_of_sub_mul_zero)

theorem cutTrace_sub_left (G A X U Y m : PTm n) :
    Γ ⊢[PRAAx] cutTrace G A (matSub X U m m) Y m ≐
      subtract (cutTrace G A X Y m) (cutTrace G A U Y m) :=
  (matTrace_congr_matEq (matMul_congr_left (equalizer G A m) _ _ _ (pair_sub_left X U Y m))).eqTrans
    (matTrace_sub_mul _ _ _ _)

theorem cutTrace_sub_right (G A X Y V m : PTm n) :
    Γ ⊢[PRAAx] cutTrace G A X (matSub Y V m m) m ≐
      subtract (cutTrace G A X Y m) (cutTrace G A X V m) :=
  (matTrace_congr_matEq (matMul_congr_left (equalizer G A m) _ _ _ (pair_sub_right X Y V m))).eqTrans
    (matTrace_sub_mul _ _ _ _)

theorem detector_sub_zero
    (x : Γ ⊢[PRAAx] cutTrace G A X X m ≐ cutTrace G A Y X m)
    (y : Γ ⊢[PRAAx] cutTrace G A X Y m ≐ cutTrace G A Y Y m) :
    Γ ⊢[PRAAx] detector G A (matSub X Y m m) m ≐ scalarZero := by
  have a := (cutTrace_sub_left G A X Y X m).eqTrans
    ((subtract_congr x (.eqRefl _)).eqTrans (subtract_self _))
  have b := (cutTrace_sub_left G A X Y Y m).eqTrans
    ((subtract_congr y (.eqRefl _)).eqTrans (subtract_self _))
  exact ipra_chain [cutTrace_sub_right G A (matSub X Y m m) X Y m, subtract_congr a b, subtract_self _]

theorem moment_eq_of_cutTrace (i : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (x : Γ ⊢[PRAAx] cutTrace G A X X m ≐ cutTrace G A Y X m)
    (y : Γ ⊢[PRAAx] cutTrace G A X Y m ≐ cutTrace G A Y Y m) :
    Γ ⊢[PRAAx] moment A X m i ≐ moment A Y m i :=
  matTrace_eq_of_sub_mul_zero (Z := power A m i) (moment_zero_of_detector_nonpos i gs gp ha
    (rationalLE_congr (detector_sub_zero x y).eqSymm (.eqRefl _) (reflexive _)))

theorem trace_eq_of_cutTrace
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (x : Γ ⊢[PRAAx] cutTrace G A X X m ≐ cutTrace G A Y X m)
    (y : Γ ⊢[PRAAx] cutTrace G A X Y m ≐ cutTrace G A Y Y m) :
    Γ ⊢[PRAAx] matTrace (matMul X A m m m) m ≐ matTrace (matMul Y A m m m) m :=
  matTrace_eq_of_sub_mul_zero (Z := A) (trace_zero_of_detector_nonpos gs gp ha
    (rationalLE_congr (detector_sub_zero x y).eqSymm (.eqRefl _) (reflexive _)))

#print axioms cutTrace_sub_left
#print axioms cutTrace_sub_right
#print axioms detector_sub_zero
#print axioms moment_eq_of_cutTrace
#print axioms trace_eq_of_cutTrace

end RationalEqualizerTrace

end LeanProofs.IPRA.Analysis
