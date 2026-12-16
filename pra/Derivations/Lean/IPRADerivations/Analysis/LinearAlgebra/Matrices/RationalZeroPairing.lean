import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalPositivePartBound

/-! # Vanishing of a pairing with a zero matrix

A zero argument makes the metric Hilbert–Schmidt pairing vanish.
No positivity assumptions on the two metrics are needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq_trans matMul_congr_left matEq_of_eq matEq_refl)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalMetricTraceInequalities (hsInner hsInner_congr_matEq)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalClearedSums (zero_weight_le)
open private adjoint_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitExpansion

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem hs_zero_left (G H B s : PTm n) :
    Γ ⊢[PRAAx] hsInner G H (zeroMat s s) B s s ≐ natCode zero :=
  (matTrace_congr_matEq (matEq_trans (matMul_congr_left B s s s (adjoint_zero G H s))
    (matMul_zero_left s s s B))).eqTrans (matTrace_zero s)

theorem hs_zero_right (G H A s : PTm n) :
    Γ ⊢[PRAAx] hsInner G H A (zeroMat s s) s s ≐ natCode zero :=
  (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans (matTrace_zero s)

private theorem bound_of_zero (r C : PTm n) {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ natCode zero) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) a) (natCode C) :=
  rationalLE_congr ((multiply_congr (.eqRefl _) h).eqTrans (multiply_commutative _ _)).eqSymm
    (.eqRefl _) (zero_weight_le (natCode r) C)

theorem bound_zero_left (G H B r C : PTm n) {A s : PTm n} (e : Γ ⊢[PRAAx] A ≐ zeroMat s s) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (hsInner G H A B s s)) (natCode C) :=
  bound_of_zero r C ((hsInner_congr_matEq (matEq_of_eq e) (matEq_refl _ _ _)).eqTrans
    (hs_zero_left G H B s))

theorem bound_zero_right (G H A r C : PTm n) {B s : PTm n} (e : Γ ⊢[PRAAx] B ≐ zeroMat s s) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (hsInner G H A B s s)) (natCode C) :=
  bound_of_zero r C ((hsInner_congr_matEq (matEq_refl _ _ _) (matEq_of_eq e)).eqTrans
    (hs_zero_right G H A s))

#print axioms bound_zero_left
#print axioms bound_zero_right

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
