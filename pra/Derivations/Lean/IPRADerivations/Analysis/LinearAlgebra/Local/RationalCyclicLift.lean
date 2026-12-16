import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicColumns

/-! # Integral coordinates modulo a single congruence

Append zero to the source column and read its coordinates with the
inverse reduction. Projecting the forward expansion removes the added
row and gives one generator modulo the integral kernel basis. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalCyclicLift

open_ipra
open RationalBlockMatrices (subMat subst_subMat vcatMat subst_vcatMat)
open RationalBlockTriangular (matAdd zeroMat subst_zeroMat)
open RationalIntegralBlocks (integerRect integer_vcat integer_zero integer_mul inversePair)
open RationalKernelTail (integer_submatrix)
open RationalMatrixAlgebra
open RationalPivotRow (state forward backward subst_state subst_forward subst_backward reduction)
open RationalSingleRestriction (basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gen (W p M : PTm n) := generator (forward (state W p M p)) p

private def coords (B p X : PTm n) :=
  matMul B (vcatMat X (zeroMat one one) p one one) (p+one) (p+one) one

def coeff (W p M X : PTm n) :=
  subMat (coords (backward (state W p M p)) p X) zero zero one one

def tail (W p M X : PTm n) :=
  subMat (coords (backward (state W p M p)) p X) one zero p one

ipra_subst gen [subst_generator,subst_forward,subst_state]
ipra_subst coords [subst_matMul,subst_vcatMat,subst_zeroMat]
ipra_subst coeff [subst_subMat,subst_coords,subst_backward,subst_state]
ipra_subst tail [subst_subMat,subst_coords,subst_backward,subst_state]

private theorem recover {F B p : PTm n} (X : PTm n)
    (inv : Γ ⊢[PRAAx] inversePair F B (p+one)) :
    Γ ⊢[PRAAx] matEq (matMul F (coords B p X) (p+one) (p+one) one)
      (vcatMat X (zeroMat one one) p one one) (p+one) one := by
  let Y := vcatMat X (zeroMat one one) p one one
  exact matEq_trans (matEq_symm (matMul_assoc F B Y (p+one) (p+one) (p+one) one))
    (matEq_trans (matMul_congr_left Y (p+one) (p+one) one inv.andE₂.andE₂)
      (matMul_id_left Y (p+one) one))

theorem decompose {W p M X : PTm n} (iw : Γ ⊢[PRAAx] integerRect W one p)
    (hm : Γ ⊢[PRAAx] le one M) (ix : Γ ⊢[PRAAx] integerRect X p one) :
    Γ ⊢[PRAAx] integerRect (gen W p M) p one ⋏ integerRect (coeff W p M X) one one ⋏
      integerRect (tail W p M X) p one ⋏ matEq X
        (matAdd (matMul (gen W p M) (coeff W p M X) p one one)
          (matMul (basis W p M) (tail W p M X) p p one) p one) p one := by
  have inv := (reduction iw hm).andE₁
  have int := integer_mul inv.andE₂.andE₁ (integer_vcat ix (integer_zero one one))
  have unit : Γ ⊢[PRAAx] le (zero+one) one :=
    le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
  have first := integer_submatrix (le_trans unit (le_add_left one p)) unit int
  have rest := integer_submatrix (le_congr (add_comm p one) (.eqRefl _) (le_refl _)) unit int
  exact .andI (integer_generator inv.andE₁) (.andI first
    (.andI rest (project_product (recover X inv))))

#print axioms decompose

end LeanProofs.IPRA.Analysis.RationalCyclicLift
