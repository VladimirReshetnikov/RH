import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # A simultaneous integral pairing for a family of square matrices

Use the computed inverse at each index. The same family works at
every prime, regardless of the denominators of its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry subst_entry)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {X m N p i : PTm n}

namespace RationalFullRankSolver

theorem inverse_full (h : Γ ⊢[PRAAx] fullColumns X m m) :
    Γ ⊢[PRAAx] fullColumns (leftInverse X m m) m m :=
  full_of_left_inverse (RationalIndependentColumns.right_of_equal_width (.eqRefl _) (left_inverse X m m h))

theorem inverse_product_integral (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fullColumns X m m) :
    Γ ⊢[PRAAx] integralRect p (matMul (leftInverse X m m) X m m m) m m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (left_inverse X m m h) (integralRect_identityMat p m hp)

end RationalFullRankSolver

namespace RationalDeterminantFamily

open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse
  inverse_full inverse_product_integral)

private def inverseBody : PTm 2 :=
  leftInverse (entry (fstT (var 1)) (var 0)) (sndT (var 1)) (sndT (var 1))

def inverse (X m N : PTm n) := sequence inverseBody N (pairT X m)

ipra_subst inverse

theorem inverse_at (X m : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (inverse X m N) i ≐ leftInverse (entry X i) m m := by
  refine (sequence_decode inverseBody (x := pairT X m) hi).eqTrans ?_
  ipra_eval [inverseBody,subst_leftInverse,subst_entry]

theorem inverse_regular (h : Γ ⊢[PRAAx] regular X m N) :
    Γ ⊢[PRAAx] regular (inverse X m N) m N := by
  unfold regular
  ipra_enter [hi] with [h] using [subst_regular,subst_inverse,subst_entry,subst_fullColumns]
  ipra_scope i sh Δ shifting [X,m]
  ipra_rw [inverse_at X' m' hi] using [subst_fullColumns]
  exact inverse_full (regular_at h hi)

theorem inverse_paired (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] regular X m N) :
    Γ ⊢[PRAAx] paired p (inverse X m N) X m N := by
  unfold paired
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_regular,subst_integralRect,
    subst_matMul,subst_inverse,subst_entry]
  ipra_scope i sh Δ shifting [X,m]
  ipra_rw [inverse_at X' m' hi] using [subst_integralRect,subst_matMul]
  exact inverse_product_integral hp (regular_at h hi)

#print axioms inverse_regular
#print axioms inverse_paired

end RationalDeterminantFamily
end LeanProofs.IPRA.Analysis
