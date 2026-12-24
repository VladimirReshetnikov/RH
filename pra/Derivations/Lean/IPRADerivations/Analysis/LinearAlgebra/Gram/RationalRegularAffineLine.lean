import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAffineMatrix

/-! # Multiplication matrices on a line in the coordinate space

Linearity of the regular representation identifies the varying
matrix with the sum of two fixed matrices after scaling the second.
The coordinate line also preserves integral entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (regRep regRep_add regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q d X : PTm n}

def column (P Q d i : PTm n) := matAdd P (scaleMat (natCode i) Q d one) d one

ipra_subst column [subst_matAdd,subst_scaleMat,subst_natCode,one]

theorem integer_column (i : PTm n) (hp : Γ ⊢[PRAAx] integerRect P d one)
    (hq : Γ ⊢[PRAAx] integerRect Q d one) :
    Γ ⊢[PRAAx] integerRect (column P Q d i) d one :=
  integer_add hp (integer_scale i hq)

theorem regular_line (E i : PTm n) (h : Γ ⊢[PRAAx] matEq X (column P Q d i) d one) :
    Γ ⊢[PRAAx] matEq (regRep E d X) (line (regRep E d P) (regRep E d Q) d i) d d :=
  matEq_trans (regRep_congr_matEq h) (matEq_trans (regRep_add E d P _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (regRep_scale (natCode i) E d Q)))

#print axioms integer_column
#print axioms regular_line

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
