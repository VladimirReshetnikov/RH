import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumnBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGauge
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedColumns

/-! # Spanning the joint kernel by short integral columns

Apply the cyclic differences to every member of the given basis.
In the original metric each step costs a factor of four on squared
lengths. The local gauge and the metric may use different frames. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width columnCap cap_metric_congr)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalLocalClearing (recover_left)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p G T s d f W F k a X : PTm n}

def differences (T W s f : PTm n) := matMul (product T s f) W s s s

ipra_subst differences [subst_matMul,subst_product]

theorem differences_cap (sym : Γ ⊢[PRAAx] symmetric G s) (piv : Γ ⊢[PRAAx] positivePivots G s)
    (comm : Γ ⊢[PRAAx] commuting T s f)
    (inv : Γ ⊢[PRAAx] invariantFamily G (identityMat s) T s s f)
    (cap : Γ ⊢[PRAAx] columnCap G W s s a) :
    Γ ⊢[PRAAx] columnCap G (differences T W s f) s s (bound a f) := by
  have eq := metricGram_id_basis (Γ := Γ) G s
  exact cap_metric_congr eq (product_gram_bound sym piv comm inv (cap_metric_congr (matEq_symm eq) cap))

theorem differences_integral (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (h : Γ ⊢[PRAAx] integralGauges p F T s f)
    (start : Γ ⊢[PRAAx] integralRect p (matMul F W s s s) s s) :
    Γ ⊢[PRAAx] integralRect p (matMul F (differences T W s f) s s s) s s := by
  let P := product T s f
  have cost := integralRect_matMul _ _ _ _ _ _ hp (gauge_product hp rank h) start
  have e := matEq_trans (matMul_assoc (matMul F P s s s) (leftInverse F s s) (matMul F W s s s) s s s s)
    (matEq_trans (matMul_congr_right _ _ _ _ (recover_left F W s s s rank)) (matMul_assoc F P W s s s s))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) (matEq_symm e) cost

theorem differences_joint (W : PTm n) (comm : Γ ⊢[PRAAx] commuting T s f)
    (per : Γ ⊢[PRAAx] periodic T s d f) :
    Γ ⊢[PRAAx] joint T s d f (differences T W s f) s :=
  joint_image T s d f W _ s comm per (matEq_refl _ _ _)

def coordinates (T W s d f X k : PTm n) :=
  matMul (leftInverse W s s) (matMul (sections T s d f) X s s k) s s k

theorem differences_span (hd : Γ ⊢[PRAAx] le one d) (comm : Γ ⊢[PRAAx] commuting T s f)
    (full : Γ ⊢[PRAAx] fullColumns W s s) (hx : Γ ⊢[PRAAx] joint T s d f X k) :
    Γ ⊢[PRAAx] matEq (matMul (differences T W s f) (coordinates T W s d f X k) s s k) X s k := by
  let P := product T s f
  let Y := matMul (sections T s d f) X s s k
  have right := right_of_equal_width (.eqRefl _) (left_inverse W s s full)
  have e := matEq_trans (matEq_symm (matMul_assoc W (leftInverse W s s) Y s s s k))
    (matEq_trans (matMul_congr_left _ _ _ _ right) (matMul_id_left Y s k))
  exact matEq_trans (matMul_assoc P W _ s s s k)
    (matEq_trans (matMul_congr_right P s s k e) (joint_section T s d f X k hd comm hx))

#print axioms differences_cap
#print axioms differences_integral
#print axioms differences_joint
#print axioms differences_span

end LeanProofs.IPRA.Analysis.RationalCyclicAction
