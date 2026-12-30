import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

/-! # Comparing products by a common weighted expansion

If two operators use the same coefficients, it suffices to compare
each corresponding pair against the prescribed tests. Only the
index set of the expansion has to be shared. -/

set_option autoImplicit false
set_option maxHeartbeats 745000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalArgmin (rationalEq rationalEq_congr)
open RationalMatrixAlgebra (matEq matEq_symm matMul matMul_congr_right)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c F G : PTm 2} {K z x y m b P Q X Y : PTm n}

theorem compare_common_weights
    (l : Γ ⊢[PRAAx] matEq X (weighted c F K z x m) m m)
    (r : Γ ⊢[PRAAx] matEq Y (weighted c G K z y b) b b)
    (h : Γ ⊢[PRAAx] characters F G K P Q m b x y) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul P X m m m) m) (matTrace (matMul Q Y b b b) b) :=
  rationalEq_congr
    ((matTrace_mul_cyclic _ P m m).eqTrans
      (matTrace_congr_matEq (matMul_congr_right P m m m (matEq_symm l))))
    ((matTrace_mul_cyclic _ Q b b).eqTrans
      (matTrace_congr_matEq (matMul_congr_right Q b b b (matEq_symm r))))
    (weighted_characters c z h)

#print axioms compare_common_weights

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
