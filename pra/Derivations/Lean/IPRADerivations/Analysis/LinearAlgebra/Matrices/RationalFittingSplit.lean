import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingProjector

/-! # A proper projector from a singular matrix with nonzero stable power

The stable projector factors through A on both sides. It fixes A^m and
kills every matrix of kernel columns. With a nonzero witness on each
side the projector can be neither zero nor the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalStableProjector

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalCyclicAction
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X m k : PTm n}

theorem power_zero_of_fitting_zero
    (h : Γ ⊢[PRAAx] matEq (fitting A m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (power A m m) (zeroMat m m) m m :=
  ipra_chain matEq_trans [matEq_symm (fitting_fixes A m),
    matMul_congr_left _ m m m h,matMul_zero_left _ _ _ _]

private theorem factor_power (A : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (matMul A (power A m (pred m)) m m m) (power A m m) m m := by
  have e : Γ ⊢[PRAAx] power A m m ≐ power A m (succ (pred m)) := by
    ipra_congr_app power [.eqRefl A,.eqRefl m,Common.pos_of_one_le hm] using [subst_power]
  exact matEq_of_eq (e.eqTrans (power_succ A m (pred m))).eqSymm

def fittingSection (A m : PTm n) :=
  let H := power A m m
  matMul (power A m (pred m)) (matMul (inner H m) H m m m) m m m

def fittingRetraction (A m : PTm n) :=
  let H := power A m m
  matMul (matMul H (inner H m) m m m) (power A m (pred m)) m m m

ipra_subst fittingSection [subst_matMul,subst_power,subst_inner,PTm.subst_pred]
ipra_subst fittingRetraction [subst_matMul,subst_power,subst_inner,PTm.subst_pred]

theorem fitting_section (A : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (matMul A (fittingSection A m) m m m) (fitting A m) m m := by
  let H := power A m m
  exact matEq_trans (matMul_replace_left (matMul (inner H m) H m m m) m (factor_power A hm))
    (matEq_symm (matMul_assoc H (inner H m) H m m m m))

theorem fitting_retraction (A : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (matMul (fittingRetraction A m) A m m m) (fitting A m) m m := by
  let H := power A m m
  have turn := commute_power (pred m) (Γ := Γ) (A := A) (T := A) (m := m) (matEq_refl _ _ _)
  exact matMul_replace_right (matMul H (inner H m) m m m) m
    (matEq_trans (flip turn) (factor_power A hm))

theorem right_inverse_of_fitting_id (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] matEq (fitting A m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul A (fittingSection A m) m m m) (identityMat m) m m :=
  matEq_trans (fitting_section A hm) h

theorem fitting_kills (hm : Γ ⊢[PRAAx] le one m)
    (ker : Γ ⊢[PRAAx] matEq (matMul A X m m k) (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (fitting A m) X m m k) (zeroMat m k) m k :=
  ipra_chain matEq_trans [matMul_congr_left X m m k (matEq_symm (fitting_retraction A hm)),
    matMul_replace_right _ m ker,matMul_zero_right _ _ _ _]

theorem fitting_nonzero
    (live : Γ ⊢[PRAAx] neg (matEq (power A m m) (zeroMat m m) m m)) :
    Γ ⊢[PRAAx] neg (matEq (fitting A m) (zeroMat m m) m m) := by
  ipra_enter [z] with [live]
  exact live.impE (power_zero_of_fitting_zero z)

theorem fitting_split (hm : Γ ⊢[PRAAx] le one m)
    (ker : Γ ⊢[PRAAx] matEq (matMul A X m m k) (zeroMat m k) m k)
    (nz : Γ ⊢[PRAAx] neg (matEq X (zeroMat m k) m k))
    (live : Γ ⊢[PRAAx] neg (matEq (power A m m) (zeroMat m m) m m)) :
    Γ ⊢[PRAAx] neg (matEq (fitting A m) (zeroMat m m) m m) ⋏
      neg (matEq (fitting A m) (identityMat m) m m) := by
  refine .andI (fitting_nonzero live) ?_
  have kill := fitting_kills hm ker
  ipra_enter [e] with [nz,kill]
  exact nz.impE (ipra_chain matEq_trans [matEq_symm (matMul_id_left X m k),
    matMul_congr_left X m m k (matEq_symm e),kill])

theorem fitting_split_of_singular (hm : Γ ⊢[PRAAx] le one m)
    (sing : Γ ⊢[PRAAx] neg (nonzero (determinant A m)))
    (live : Γ ⊢[PRAAx] neg (matEq (power A m m) (zeroMat m m) m m)) :
    Γ ⊢[PRAAx] neg (matEq (fitting A m) (zeroMat m m) m m) ⋏
      neg (matEq (fitting A m) (identityMat m) m m) := by
  refine .andI (fitting_nonzero live) ?_
  ipra_enter [e] with [hm,sing]
  exact sing.impE (nonzero_det_of_left_inverse (fittingRetraction A m) A m
    (matEq_trans (fitting_retraction A hm) e))

#print axioms power_zero_of_fitting_zero
#print axioms fitting_section
#print axioms fitting_retraction
#print axioms right_inverse_of_fitting_id
#print axioms fitting_kills
#print axioms fitting_nonzero
#print axioms fitting_split
#print axioms fitting_split_of_singular

end LeanProofs.IPRA.Analysis.RationalStableProjector
