import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNumerator

/-! # Matrix factors for full and final block congruences

For AB = BA = kI use B on every component or just on the
last component. Repeating the two factors preserves the scalar k. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect subst_integerRect integer_kron integer_mul integer_hcat
  integer_identity integer_zero)
open RationalKroneckerProduct (matMul_matKron matKron_congr_matEq matKron_scale_right matKron_id)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMetricGraph (reader subst_reader)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (A B h k : PTm n) :=
  matEq (matMul A B h h h) (scaleMat (natCode k) (identityMat h) h h) h h

def pair (A B h k : PTm n) :=
  integerRect A h h ⋏ integerRect B h h ⋏ factor A B h k ⋏ factor B A h k

def lastBlock (U h : PTm n) := reader (pred U*h) h

def lastRows (B U h : PTm n) := matMul B (lastBlock U h) h h (U*h)

ipra_subst factor [subst_matEq,subst_matMul,subst_scaleMat,subst_natCode,subst_identityMat]
ipra_subst pair [subst_integerRect,subst_factor]
ipra_subst lastBlock [subst_reader]
ipra_subst lastRows [subst_matMul,subst_lastBlock]

variable {A B h k U : PTm n}

theorem repeat_integer (U : PTm n) (b : Γ ⊢[PRAAx] integerRect B h h) :
    Γ ⊢[PRAAx] integerRect (blockMetric B U h) (U*h) (U*h) :=
  integer_kron (integer_identity U) b

theorem repeat_factor (U : PTm n) (ab : Γ ⊢[PRAAx] factor A B h k) :
    Γ ⊢[PRAAx] factor (blockMetric A U h) (blockMetric B U h) (U*h) k := by
  unfold factor
  exact ipra_chain matEq_trans [
    matMul_matKron (identityMat U) A (identityMat U) B U U U h h h,
    matKron_congr_matEq (matMul_id_left (identityMat U) U U) ab,
    matKron_scale_right (natCode k) (identityMat U) (identityMat h) U U h h,
    scaleMat_congr_matEq (rationalEq_refl _) (matKron_id U h)]

theorem repeat_pair (U : PTm n) (f : Γ ⊢[PRAAx] pair A B h k) :
    Γ ⊢[PRAAx] pair (blockMetric A U h) (blockMetric B U h) (U*h) k := by
  unfold pair at f
  ipra_rcases f as ⟨ia,ib,ab,ba⟩
  exact .andI (repeat_integer U ia) (.andI (repeat_integer U ib)
    (.andI (repeat_factor U ab) (repeat_factor U ba)))

theorem last_integer (h : PTm n) (hu : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] integerRect (lastBlock U h) h (U*h) := by
  have d : Γ ⊢[PRAAx] U*h ≐ pred U*h+h :=
    (congrMul (Common.pos_of_one_le hu) (.eqRefl h)).eqTrans (succ_mul (pred U) h)
  ipra_rw [d] using [subst_integerRect,subst_lastBlock]
  exact integer_hcat (integer_zero h (pred U*h)) (integer_identity h)

theorem last_rows_integer (hu : Γ ⊢[PRAAx] le one U) (b : Γ ⊢[PRAAx] integerRect B h h) :
    Γ ⊢[PRAAx] integerRect (lastRows B U h) h (U*h) :=
  integer_mul b (last_integer h hu)

#print axioms repeat_integer
#print axioms repeat_factor
#print axioms repeat_pair
#print axioms last_integer
#print axioms last_rows_integer

end LeanProofs.IPRA.Analysis.RationalNormRows
