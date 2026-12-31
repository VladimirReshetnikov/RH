import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticGridInverse
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseRows

/-! # A rational inverse product implies the polynomial column tests

The two regular matrices use the same ascending basis. Their rational
product may be checked before choosing any modulus. Restricting to
constant columns then gives the local polynomial inverse test. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalQuadratic (actionGrid subst_actionGrid inverse_rows_of_square)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R A B D : QBody} {a b : ZT n}
  {T P U V x K p c d X Y Z W : PTm n}

theorem inverse_columns_of_grid (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (left : Γ ⊢[PRAAx] actionGrid (target R) a b X
      (pairT p (frameArgs P U V x)) (U*phi P) (U*phi P))
    (right : Γ ⊢[PRAAx] actionGrid (target A) a b Y
      (pairT p (frameArgs P U V x)) (U*phi P) (U*phi P))
    (mul : Γ ⊢[PRAAx] matEq (matMul X Y (U*(phi P*two)) (U*(phi P*two)) (U*(phi P*two)))
      (scaleMat (natCode (c*c)) (identityMat (U*(phi P*two))) (U*(phi P*two)) (U*(phi P*two)))
      (U*(phi P*two)) (U*(phi P*two))) :
    Γ ⊢[PRAAx] inverseColumns R A a b (ZT.ofNat c * ZT.ofNat c) P U V x K p := by
  ipra_rw [← mul_assoc U (phi P) two] at mul using
    [subst_matEq,subst_matMul,subst_scaleMat,subst_identityMat]
  exact (inverse_columns_iff_inverse_rows R A a b _ P U V x K p hp hk).iffMpr
    (inverse_rows_of_square hk left right mul)

/-- The rational evidence can be assembled before the prime part of the
modulus is known. X and Y use the block dimensions of changedMatrix. -/
def inverseGrid (R A : QBody) (T P U V x p c X Y : PTm n) :=
  let z := pairT p (frameArgs P U V x)
  let m := U*phi P
  let h := U*(phi P*two)
  actionGrid (target R) (-ZT.ofNat T) (ZT.ofNat one) X z m m ⋏
    actionGrid (target A) (-ZT.ofNat T) (ZT.ofNat one) Y z m m ⋏
    matEq (matMul X Y h h h) (scaleMat (natCode (c*c)) (identityMat h) h h) h h

ipra_subst inverseGrid [subst_actionGrid,ZT.subst_neg,ZT.subst_ofNat,frameArgs,subst_pairT,phi,
  subst_matEq,subst_matMul,subst_scaleMat,subst_natCode,subst_identityMat]

theorem frame_tests_of_grids (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (r : Γ ⊢[PRAAx] inverseGrid R A T P U V x p c X Y)
    (s : Γ ⊢[PRAAx] inverseGrid B D T P V U x p d Z W) :
    Γ ⊢[PRAAx] frameTests R A B D (ZT.ofNat c * ZT.ofNat c) (ZT.ofNat d * ZT.ofNat d)
      T P U V x K p :=
  .andI (inverse_columns_of_grid hp hk r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂)
    (inverse_columns_of_grid hp hk s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂)

#print axioms inverse_columns_of_grid
#print axioms subst_inverseGrid
#print axioms frame_tests_of_grids

end LeanProofs.IPRA.Analysis.CyclotomicFrame
