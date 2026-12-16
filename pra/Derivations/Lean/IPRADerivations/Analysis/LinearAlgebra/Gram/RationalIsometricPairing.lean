import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Transporting Gram matrices and pairings along rectangular isometries -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matMul_sub_right matSub_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transported_gram (G H U V Y W a b m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V a b) H b b)
    (hw : Γ ⊢[PRAAx] matEq (matMul U W a b m) (matMul V Y a b m) a m) :
    Γ ⊢[PRAAx] matEq (metricGram H Y b m) (metricGram H W b m) m m := by
  have adj := matMul_congr_left G m a a (transpose_congr_matEq hw)
  have move := matEq_trans (matMul_congr_left (matMul U W a b m) m a m adj)
    (matMul_congr_right _ m a m hw)
  exact matEq_trans (pairing_isometry G H V Y Y a b m hv)
    (matEq_symm (matEq_trans (pairing_isometry G H U W W a b m hu) move))

/-- Pulling back the second family through U turns the difference of
two pairings into a single pairing against the difference of families. -/
theorem transported_difference (G H U V X Y W a b m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b)
    (hw : Γ ⊢[PRAAx] matEq (matMul U W a b m) (matMul V Y a b m) a m) :
    Γ ⊢[PRAAx] matEq (pairing H X (matSub Y W b m) b m)
      (matSub (pairing H X Y b m)
        (pairing G (matMul U X a b m) (matMul V Y a b m) a m) m m) m m := by
  have move := matEq_trans (pairing_isometry G H U X W a b m hu)
    (matMul_congr_right _ m a m hw)
  exact matEq_trans (matMul_sub_right _ Y W m b m)
    (matSub_congr_matEq (matEq_refl _ m m) move)

#print axioms transported_gram
#print axioms transported_difference

end LeanProofs.IPRA.Analysis.RationalMetricPairing
