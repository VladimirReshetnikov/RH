import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.Polynomials.RootFinding.GaussianRootAlgebra

/-! # Gaussian evaluation and its multiplication error -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open ComplexLogarithmRemainder (code re im scale mul eval_re_code eval_im_code)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale re_mul im_mul)
open RationalStarAlgebraTraceForm (algMul)
open ComplexLogarithmRemainder (subst_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluate two integral rows on the same column. All coordinates
retain the common denominator implicitly. -/
def evaluate (U V d X : PTm n) := code (value U d X) (value V d X)

ipra_subst evaluate

def defect (E d Q U V X Y : PTm n) :=
  sub (scale Q (evaluate U V d (algMul E d X Y))) (mul (evaluate U V d X) (evaluate U V d Y))

local notation "ι" t:max => ZT.toZ Γ t

theorem re_defect (E d Q U V X Y : PTm n) :
    ι (re (defect E d Q U V X Y)) =
      ι (ZT.ofNat Q) * ι (value U d (algMul E d X Y)) -
        (ι (value U d X) * ι (value U d Y) - ι (value V d X) * ι (value V d Y)) := by
  simp only [defect,evaluate,re_sub,re_scale,re_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat]

theorem im_defect (E d Q U V X Y : PTm n) :
    ι (im (defect E d Q U V X Y)) =
      ι (ZT.ofNat Q) * ι (value V d (algMul E d X Y)) -
        (ι (value U d X) * ι (value V d Y) + ι (value V d X) * ι (value U d Y)) := by
  simp only [defect,evaluate,im_sub,im_scale,im_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat]

#print axioms re_defect
#print axioms im_defect

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
