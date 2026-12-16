import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # Integrality of the alternating correction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X A D p r : PTm n}

theorem integral (ip : Γ ⊢[PRAAx] integerRect P p r) (ix : Γ ⊢[PRAAx] integerRect X p r)
    (ia : Γ ⊢[PRAAx] integerRect A r p) (id' : Γ ⊢[PRAAx] integerRect D p p) :
    Γ ⊢[PRAAx] integerRect (solution P X A D p r) p p := by
  have u := integer_mul ix ia
  have b := integer_mul (integer_transpose id') u
  have c := integer_mul (integer_transpose (integer_mul ip ia)) u
  exact integer_add b (integer_neg (integer_add (integer_transpose b) c))

#print axioms integral

end LeanProofs.IPRA.Analysis.RationalSkew
