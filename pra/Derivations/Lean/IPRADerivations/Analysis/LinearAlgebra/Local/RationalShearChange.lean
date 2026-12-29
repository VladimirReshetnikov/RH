import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRadicalConjugacy
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # The effect of a rational shear at finite precision

Write X = p^a M. The linear term of (I+M) K (I−M) costs a digits
and the quadratic term costs twice as many. The two hypotheses
therefore have different precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 22300

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a k m K M X Y : PTm n}

theorem shear_linear (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) M m m) X m m)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) (matAdd (matMul K X m m m)
      (scaleMat (natCode (pw p a)) (matMul K Y m m m) m m) m m) (matMul X K m m m) m m) :
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul K M m m m) (matMul K Y m m m) m m)
      (matMul M K m m m) m m := by
  have h := congrAt hp eq
    (matAdd_congr_matEq (matMul_congr_right K m m m hm) (matEq_refl _ _ _))
    (matMul_congr_left K m m m (matEq_symm hm))
  exact cancelPowerAt (e := a) hp (congrAt hp h (by ipra_mat_expr) (by ipra_mat_expr))

theorem shear_quadratic (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) M m m) X m m)
    (small : Γ ⊢[PRAAx] bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat (a+(a+k)))) :
    Γ ⊢[PRAAx] bound p (matMul (matMul M K m m m) M m m m) m m (ZT.ofNat k) := by
  have z := matEq_trans (matMul_congr_left _ m m m (matMul_congr_left K m m m hm))
    (matMul_congr_right (matMul X K m m m) m m m hm)
  refine cancel_power_bound (e := a) hp (cancel_power_bound (e := a) hp
    (of_equal hp ?_ (of_equal hp z small)))
  ipra_mat_expr

theorem shear_change (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw p a)) M m m) X m m)
    (eq : Γ ⊢[PRAAx] modAt p (a+k) (matAdd (matMul K X m m m)
      (scaleMat (natCode (pw p a)) (matMul K Y m m m) m m) m m) (matMul X K m m m) m m)
    (small : Γ ⊢[PRAAx] bound p (matMul (matMul X K m m m) X m m m) m m (ZT.ofNat (a+(a+k)))) :
    let K' := matMul (matMul (shear M m) K m m m) (complement M m) m m m
    Γ ⊢[PRAAx] modAt p k K' (matMul K (shear Y m) m m m) m m := by
  have l := symmAt hp (shear_linear hp hm eq)
  refine of_equal hp ?_ (difference hp l (shear_quadratic hp hm small))
  unfold shear complement
  ipra_mat_expr

#print axioms shear_linear
#print axioms shear_quadratic
#print axioms shear_change

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
