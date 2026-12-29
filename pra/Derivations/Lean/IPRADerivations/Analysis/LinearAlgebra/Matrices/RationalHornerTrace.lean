import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Slices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceTests

/-! # Matrix Horner evaluation and its trace pairing

Use the existing matrix table with scalar coefficients indexed from
the leading end. At each step the argument multiplies the partial
value on the right and the trace test on the left,
with no commutation condition on the test matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra

open RationalAlgebra (add_congr add_commutative multiply_commutative)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd subst_matAdd matMul_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat subst_scalarMat scaleMat_eq_mul_left)
open RationalMatrixTraceAndProjectors

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarBody (F : PTm 2) : PTm 2 :=
  let d := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  scalarMat (inst2 F (monus d (var 0)) y) (fstT (var 1))

def scalarHorner (F : PTm 2) (A m d y k : PTm n) :=
  horner (scalarBody F) (var 1) m (succ d) (pairT m (pairT d y)) A zero k

ipra_subst scalarHorner [subst_horner]

theorem scalarBody_at (F : PTm 2) (m d y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalarBody F) i (pairT m (pairT d y)) ≐
      scalarMat (inst2 F (monus d i) y) m := by
  ipra_eval! [scalarBody,subst_scalarMat,subst_inst2]

theorem scalarHorner_zero (F : PTm 2) (A m d y : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarHorner F A m d y zero) (zeroMat m m) m m :=
  horner_zero _ _ _ _ _ (zero_le _) (Common.one_le_succ d)

theorem scalarHorner_succ (F : PTm 2) (A m y : PTm n) {k d : PTm n} (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] scalarHorner F A m d y (succ k) ≐
      matAdd (scalarMat (inst2 F k y) m) (matMul (scalarHorner F A m d y k) A m m m) m m := by
  unfold scalarHorner
  refine (horner_step _ _ _ _ _ _ (zero_le _) (Common.one_le_succ d)).eqTrans ?_
  ipra_rw [scalarBody_at,← monus_succ (succ d) k,succ_monus_succ,Common.monus_monus_of_le hk]
    using [subst_matAdd,subst_scalarMat,subst_inst2]

theorem trace_zero (B m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (zeroMat m m) B m m m) m ≐ scalarZero :=
  (matTrace_congr_matEq (matMul_zero_left m m m B)).eqTrans (matTrace_zero m)

theorem trace_horner_step (H A B c m : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (matAdd (scalarMat c m) (matMul H A m m m) m m) B m m m) m ≐
      add (matTrace (matMul H (matMul A B m m m) m m m) m) (multiply (matTrace B m) c) :=
  ipra_chain [matTrace_congr_matEq (matMul_add_left _ _ _ _ _ _),matTrace_add _ _ _,add_commutative _ _,
    add_congr (matTrace_congr_matEq (matMul_assoc _ _ _ _ _ _ _))
      (ipra_chain [← matTrace_congr_matEq (scaleMat_eq_mul_left _ _ _ _),
        matTrace_scale _ _ _,multiply_commutative _ _])]

theorem trace_scalarHorner_succ (F : PTm 2) (A B m y : PTm n) {k d : PTm n}
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] matTrace (matMul (scalarHorner F A m d y (succ k)) B m m m) m ≐
      add (matTrace (matMul (scalarHorner F A m d y k) (matMul A B m m m) m m m) m)
        (multiply (matTrace B m) (inst2 F k y)) := by
  ipra_rw [scalarHorner_succ F A m y hk] using [subst_matTrace,subst_matMul]
  exact trace_horner_step _ _ _ _ _

#print axioms scalarBody_at
#print axioms scalarHorner_zero
#print axioms scalarHorner_succ
#print axioms trace_zero
#print axioms trace_horner_step
#print axioms trace_scalarHorner_succ

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
