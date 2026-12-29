import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorPairProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutatorProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Tensor actions commuting with the polynomial equalizer

Left and right multiplication preserve the commutator whenever their
respective factors commute with its generator. The equalizer commutes
with both actions because it is a polynomial in the commutator. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes flip commute_mul commute_congr)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_left matMul_sub_right matSub_congr_matEq)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalPowerFit (residual_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T A X Y M m : PTm n}

theorem left_mul_pair (T X Y m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left T m) (pair X Y m) d d d)
      (pair (matMul T X m m m) Y m) d d :=
  matEq_trans (matMul_matKron T (identityMat m) X (transpose Y m m) m m m m m m)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))

theorem left_commutes_left (h : Γ ⊢[PRAAx] commutes T A m) :
    Γ ⊢[PRAAx] commutes (left T m) (left A m) (m*m) :=
  ipra_chain matEq_trans [left_mul_left T A m, left_congr h, matEq_symm (left_mul_left A T m)]

theorem right_commutes_right (h : Γ ⊢[PRAAx] commutes T A m) :
    Γ ⊢[PRAAx] commutes (right T m) (right A m) (m*m) :=
  ipra_chain matEq_trans [right_mul_right T A m,
    matKron_congr_matEq (matEq_refl (identityMat m) m m) (transpose_congr_matEq (matEq_symm h)),
    matEq_symm (right_mul_right A T m)]

theorem pair_commutes_of_factors (x : Γ ⊢[PRAAx] commutes (left X m) M (m*m))
    (y : Γ ⊢[PRAAx] commutes (right Y m) M (m*m)) :
    Γ ⊢[PRAAx] commutes (pair X Y m) M (m*m) :=
  flip (commute_congr (matEq_symm (left_mul_right X Y m)) (commute_mul (flip x) (flip y)))

theorem pair_commutes_left (Y : PTm n) (h : Γ ⊢[PRAAx] commutes X T m) :
    Γ ⊢[PRAAx] commutes (pair X Y m) (left T m) (m*m) :=
  pair_commutes_of_factors (left_commutes_left h) (flip (left_right_commute T Y m))

theorem pair_commutes_right (X : PTm n) (h : Γ ⊢[PRAAx] commutes Y T m) :
    Γ ⊢[PRAAx] commutes (pair X Y m) (right T m) (m*m) :=
  pair_commutes_of_factors (left_right_commute X T m) (right_commutes_right h)

theorem commutes_equalizer_of_actions (G : PTm n)
    (l : Γ ⊢[PRAAx] commutes M (left A m) (m*m))
    (r : Γ ⊢[PRAAx] commutes M (right A m) (m*m)) :
    Γ ⊢[PRAAx] commutes M (equalizer G A m) (m*m) :=
  residual_commutes (tensorMetric G m) (A := commutator A m)
    (ipra_chain matEq_trans [matMul_sub_right _ _ _ _ _ _, matSub_congr_matEq l r,
      matEq_symm (matMul_sub_left _ _ _ _ _ _)])

theorem left_commutes_equalizer (G : PTm n) (h : Γ ⊢[PRAAx] commutes T A m) :
    Γ ⊢[PRAAx] commutes (left T m) (equalizer G A m) (m*m) :=
  commutes_equalizer_of_actions G (left_commutes_left h) (left_right_commute T A m)

theorem pair_commutes_equalizer (G : PTm n) (x : Γ ⊢[PRAAx] commutes X A m)
    (y : Γ ⊢[PRAAx] commutes Y A m) :
    Γ ⊢[PRAAx] commutes (pair X Y m) (equalizer G A m) (m*m) :=
  commutes_equalizer_of_actions G (pair_commutes_left Y x) (pair_commutes_right X y)

#print axioms left_mul_pair
#print axioms left_commutes_left
#print axioms right_commutes_right
#print axioms pair_commutes_of_factors
#print axioms pair_commutes_left
#print axioms pair_commutes_right
#print axioms commutes_equalizer_of_actions
#print axioms left_commutes_equalizer
#print axioms pair_commutes_equalizer

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
