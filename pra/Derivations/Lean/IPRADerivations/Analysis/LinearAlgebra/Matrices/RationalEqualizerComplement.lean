import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSpanningModulo

/-! # Computing complementary columns for the equalizer

Every independent family of the computed width spans modulo
the equalizer. The rank algorithm itself supplies one such family,
even when the rank is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricPairing
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G U V X L a b m : PTm n}

theorem selected_complement (U V b : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G a) (pg : Γ ⊢[PRAAx] positivePivots G a) :
    let D := matSub U V a b
    let r := selectedRank G D a b
    let S := columnSelector G D a b r
    Γ ⊢[PRAAx] spansModulo U V S (coordinates G D a b r) a b r ⋏
      independentModulo U V S (reader G D a b r) a b r := by
  have fac := selected_factorization G (matSub U V a b) a b sg pg
  exact complement_of_factor fac.andE₁ fac.andE₂.andE₁ fac.andE₂.andE₂

theorem spans_of_independent
    (sg : Γ ⊢[PRAAx] symmetric G a) (pg : Γ ⊢[PRAAx] positivePivots G a)
    (rank : Γ ⊢[PRAAx] selectedRank G (matSub U V a b) a b ≐ m)
    (ind : Γ ⊢[PRAAx] independentModulo U V X L a b m) :
    Γ ⊢[PRAAx] spansModulo U V X (recover (coordinates G (matSub U V a b) a b m) X b m) a b m := by
  have fac := (selected_factorization G (matSub U V a b) a b sg pg).andE₂.andE₁
  ipra_rw [rank] at fac using [subst_matEq,subst_matMul,subst_coordinates]
  exact spans_of_product (full_image fac ind)

#print axioms selected_complement
#print axioms spans_of_independent

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
