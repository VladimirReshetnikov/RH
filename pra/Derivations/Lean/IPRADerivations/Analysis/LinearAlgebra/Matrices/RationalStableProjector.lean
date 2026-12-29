import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain

/-! # The projector onto a stable image

Suppose H factors through H² on both sides. An inner inverse J of H²
gives a projector HJH onto the image of H along its kernel. Every
intertwiner of the original maps intertwines these projectors, even
when the choices of J on the two spaces are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalStableProjector

open_ipra
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {H J L R m H' J' m' Y : PTm n}

def projector (H J m : PTm n) := matMul (matMul H J m m m) H m m m

def stable (H J m : PTm n) :=
  matEq (matMul (matMul H H m m m) (matMul J H m m m) m m m) H m m ⋏
  matEq (matMul (matMul H J m m m) (matMul H H m m m) m m m) H m m

ipra_subst projector [subst_matMul]
ipra_subst stable [subst_matMul,subst_matEq]

theorem stable_of_factors
    (right : Γ ⊢[PRAAx] matEq H (matMul (matMul H H m m m) R m m m) m m)
    (left : Γ ⊢[PRAAx] matEq H (matMul L (matMul H H m m m) m m m) m m)
    (inv : let Q := matMul H H m m m
      Γ ⊢[PRAAx] matEq (matMul (matMul Q J m m m) Q m m m) Q m m) :
    Γ ⊢[PRAAx] stable H J m := by
  let Q := matMul H H m m m
  refine .andI ?_ ?_
  · exact ipra_chain matEq_trans [matEq_symm (matMul_assoc Q J H m m m m),
      matMul_congr_right _ m m m right,matMul_replace_left R m inv,matEq_symm right]
  · exact ipra_chain matEq_trans [matMul_congr_left Q m m m (matMul_congr_left J m m m left),
      matMul_congr_left Q m m m (matMul_assoc L Q J m m m m),
      matMul_replace_right L m inv,matEq_symm left]

theorem fixes_right (h : Γ ⊢[PRAAx] stable H J m) :
    Γ ⊢[PRAAx] matEq (matMul (projector H J m) H m m m) H m m :=
  matEq_trans (matMul_assoc _ H H m m m m) h.andE₂

theorem fixes_left (h : Γ ⊢[PRAAx] stable H J m) :
    Γ ⊢[PRAAx] matEq (matMul H (projector H J m) m m m) H m m :=
  ipra_chain matEq_trans [matMul_congr_right H m m m (matMul_assoc H J H m m m m),
    matEq_symm (matMul_assoc H H _ m m m m),h.andE₁]

theorem idempotent_of_stable (h : Γ ⊢[PRAAx] stable H J m) :
    Γ ⊢[PRAAx] idempotent (projector H J m) m :=
  ipra_chain matEq_trans [matMul_congr_right (projector H J m) m m m (matMul_assoc H J H m m m m),
    matMul_replace_left _ m (fixes_right h),matEq_symm (matMul_assoc H J H m m m m)]

theorem intertwine (h : Γ ⊢[PRAAx] stable H J m) (h' : Γ ⊢[PRAAx] stable H' J' m')
    (e : Γ ⊢[PRAAx] matEq (matMul Y H m' m m) (matMul H' Y m' m' m) m' m) :
    Γ ⊢[PRAAx] matEq (matMul Y (projector H J m) m' m m)
      (matMul (projector H' J' m') Y m' m' m) m' m := by
  let P := projector H J m
  let P' := projector H' J' m'
  have a := ipra_chain matEq_trans [matMul_replace_right P' m' e,
    matMul_replace_left Y m (fixes_right h'),matEq_symm e]
  have b := ipra_chain matEq_trans [matMul_replace_left P m (matEq_symm e),
    matMul_replace_right Y m' (fixes_left h),e]
  have left : Γ ⊢[PRAAx] matEq (matMul (matMul P' Y m' m' m) P m' m m)
      (matMul Y P m' m m) m' m :=
    ipra_chain matEq_trans [matMul_congr_right _ m' m m (matMul_assoc H J H m m m m),
      matMul_replace_left _ m a,matMul_assoc Y H _ m' m m m,
      matMul_congr_right Y m' m m (matEq_symm (matMul_assoc H J H m m m m))]
  exact ipra_chain matEq_trans [matEq_symm left,matMul_assoc P' Y P m' m' m m,
    matMul_replace_right _ m' b,matEq_symm (matMul_assoc _ H' Y m' m' m' m)]

#print axioms stable_of_factors
#print axioms fixes_right
#print axioms fixes_left
#print axioms idempotent_of_stable
#print axioms intertwine

end LeanProofs.IPRA.Analysis.RationalStableProjector
