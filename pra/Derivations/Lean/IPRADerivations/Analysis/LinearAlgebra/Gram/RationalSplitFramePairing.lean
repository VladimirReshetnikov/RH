import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameInputs

/-! # An isometry fixing the first isotropic summand preserves the last coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd_congr_matEq matAdd_zero_right
  matMul_zero_left transpose_identityMat transpose_zeroMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H U p b R A J S E F t : PTm n}

theorem mixed_products {X Y L D q s : PTm n}
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U q q) H q q)
    (left : Γ ⊢[PRAAx] matEq (matMul U L q q s) D q s)
    (right : Γ ⊢[PRAAx] matEq (matMul U X q q t) Y q t) :
    Γ ⊢[PRAAx] matEq (matMul (dual G D q s) Y s q t) (matMul (dual H L q s) X s q t) s t := by
  let T := transpose L q s
  have row := matEq_trans (transpose_congr_matEq (matEq_symm left)) (transpose_matMul U L q q s)
  have pair := matEq_trans (matMul_congr_left G s q q row) (matMul_assoc T _ G s q q q)
  have pull := matEq_trans (matMul_congr_left U s q q pair)
    (matEq_trans (matMul_assoc T _ U s q q q) (matMul_congr_right T s q q iso))
  exact matEq_trans (matMul_congr_right _ s q t (matEq_symm right))
    (matEq_trans (matEq_symm (matMul_assoc _ U X s q q t)) (matMul_congr_left X s q t pull))

theorem head_pair (G R A J p b t : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (dual (metric G p b) (headIn p b) q p) (stack R A J p b t) p q t)
      J p t := by
  intro q
  have empty (d Y : PTm n) : Γ ⊢[PRAAx] matEq (matMul (transpose (zeroMat d p) d p) Y p d t)
      (zeroMat p t) p t :=
    matEq_trans (matMul_congr_left Y p d t (transpose_zeroMat d p)) (matMul_zero_left p d t Y)
  refine matEq_trans (matMul_assoc _ _ _ p q q t)
    (matEq_trans (matMul_congr_right _ p q t (metric_mul G R A J p b t)) ?_)
  refine matEq_trans (transpose_product _ _ _ _ p (b+p) p t)
    (matEq_trans (matAdd_congr_matEq ?_ ?_) (matAdd_zero_right J p t))
  · exact matEq_trans (matMul_congr_left J p p t (transpose_identityMat p)) (matMul_id_left J p t)
  exact matEq_trans (transpose_product _ _ _ _ b p p t)
    (matEq_trans (matAdd_congr_matEq (empty b _) (empty p R)) (matAdd_zero_right _ p t))

theorem fixed_foot
    (iso : Γ ⊢[PRAAx] matEq (metricGram (metric G p b) U (p+(b+p)) (p+(b+p)))
      (metric H p b) (p+(b+p)) (p+(b+p)))
    (fix : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p)
    (h : Γ ⊢[PRAAx] matEq (matMul U (stack R A J p b t) (p+(b+p)) (p+(b+p)) t)
      (stack S E F p b t) (p+(b+p)) t) :
    Γ ⊢[PRAAx] matEq F J p t :=
  matEq_trans (matEq_symm (head_pair G S E F p b t))
    (matEq_trans (mixed_products iso fix h) (head_pair H R A J p b t))

#print axioms mixed_products
#print axioms fixed_foot

end LeanProofs.IPRA.Analysis.RationalSplitColumn
