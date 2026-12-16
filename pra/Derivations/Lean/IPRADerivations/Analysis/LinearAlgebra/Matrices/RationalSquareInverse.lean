import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # Right inverse for an ordered basis of the rank–nullity width

A left inverse becomes a right inverse when the two blocks have
the nullity and rank of a map out of the ambient space. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalLocalDefect (matMul_left_inv_right)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G A L a b p m W : PTm n}

theorem right_of_equal_width (size : Γ ⊢[PRAAx] b ≐ m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m b m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul W L b m b) (identityMat b) b b := by
  ipra_rw [size] at inv using [subst_matEq,subst_matMul]
  ipra_rw [size] using [subst_matEq,subst_matMul,subst_identityMat]
  exact matMul_left_inv_right two L W m prime_two (nonzero_det_of_left_inverse L W m inv) inv

theorem right_of_rank_nullity
    (sg : Γ ⊢[PRAAx] symmetric G a) (pg : Γ ⊢[PRAAx] positivePivots G a)
    (ker : Γ ⊢[PRAAx] nullity G A a b ≐ p)
    (rank : Γ ⊢[PRAAx] selectedRank G A a b ≐ m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W (p+m) b (p+m)) (identityMat (p+m)) (p+m) (p+m)) :
    Γ ⊢[PRAAx] matEq (matMul W L b (p+m) b) (identityMat b) b b :=
  right_of_equal_width ((rank_nullity A b sg pg).eqTrans
    ((congrAdd rank ker).eqTrans (add_comm m p))) inv

#print axioms right_of_rank_nullity

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
