import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeftEigenCongruence

/-! # Left eigenrows of Kronecker products

The two eigenvalues multiply at the same precision. A pair of
normalizing columns also tensors, either exactly or modulo a prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron matKron_congr_matEq matKron_id matKron_scale_left
  matKron_scale_right matMul_matKron)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq integralRect_scaleMat)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k A B L R X Y m r s t a b : PTm n}

theorem nat_scale_kron (a b L R s m t r : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (scaleMat (natCode a) L s m) (scaleMat (natCode b) R t r) s m t r)
      (scaleMat (natCode (a*b)) (matKron L R s m t r) (s*t) (m*r)) (s*t) (m*r) :=
  matEq_trans (matKron_scale_left _ _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) (matKron_scale_right _ _ _ _ _ _ _))
    (nat_scale_mul _ _ _ _ _))

theorem actsLeft_kron (hq : Γ ⊢[PRAAx] prime q)
    (il : Γ ⊢[PRAAx] integralRect q L s m) (ir : Γ ⊢[PRAAx] integralRect q R t r)
    (ib : Γ ⊢[PRAAx] integralRect q B r r)
    (x : Γ ⊢[PRAAx] actsLeft q k A L m s a) (y : Γ ⊢[PRAAx] actsLeft q k B R r t b) :
    Γ ⊢[PRAAx] actsLeft q k (matKron A B m m r r) (matKron L R s m t r) (m*r) (s*t) (a*b) := by
  have left := integralRect_scaleMat q (natCode a) L s m hq (integral_scalarOfNat q a hq) il
  have right := integralRect_matMul q R B t r r hq ir ib
  exact transAt hq (eqAt hq (matMul_matKron L R A B s m m t r r))
    (transAt hq (kronAt hq x y left right) (eqAt hq (nat_scale_kron a b L R s m t r)))

theorem actsLeft_kron_row (hq : Γ ⊢[PRAAx] prime q)
    (il : Γ ⊢[PRAAx] integralRect q L one m) (ir : Γ ⊢[PRAAx] integralRect q R one r)
    (ib : Γ ⊢[PRAAx] integralRect q B r r)
    (x : Γ ⊢[PRAAx] actsLeft q k A L m one a) (y : Γ ⊢[PRAAx] actsLeft q k B R r one b) :
    Γ ⊢[PRAAx] actsLeft q k (matKron A B m m r r) (matKron L R one m one r) (m*r) one (a*b) := by
  have h := actsLeft_kron hq il ir ib x y
  ipra_rw [one_mul one] at h using [subst_actsLeft]
  exact h

theorem kron_normalized (lx : Γ ⊢[PRAAx] matEq (matMul L X one m one) (identityMat one) one one)
    (ry : Γ ⊢[PRAAx] matEq (matMul R Y one r one) (identityMat one) one one) :
    Γ ⊢[PRAAx] matEq (matMul (matKron L R one m one r) (matKron X Y m one r one) one (m*r) one)
      (identityMat one) one one := by
  have h := matEq_trans (matMul_matKron L R X Y one m one one r one)
    (matEq_trans (matKron_congr_matEq lx ry) (matKron_id one one))
  ipra_rw* [one_mul one] at h using [subst_matEq,subst_matMul,subst_identityMat]
  exact h

theorem kron_normalizedAt (hq : Γ ⊢[PRAAx] prime q)
    (ir : Γ ⊢[PRAAx] integralRect q R one r) (iy : Γ ⊢[PRAAx] integralRect q Y r one)
    (lx : Γ ⊢[PRAAx] modAt q k (matMul L X one m one) (identityMat one) one one)
    (ry : Γ ⊢[PRAAx] modAt q k (matMul R Y one r one) (identityMat one) one one) :
    Γ ⊢[PRAAx] modAt q k (matMul (matKron L R one m one r) (matKron X Y m one r one) one (m*r) one)
      (identityMat one) one one := by
  have h := transAt hq (eqAt hq (matMul_matKron L R X Y one m one one r one))
    (transAt hq (kronAt hq lx ry (integralRect_identityMat q one hq)
      (integralRect_matMul q R Y one r one hq ir iy)) (eqAt hq (matKron_id one one)))
  ipra_rw* [one_mul one] at h using [subst_modAt,subst_matMul,subst_identityMat]
  exact h

#print axioms nat_scale_kron
#print axioms actsLeft_kron
#print axioms actsLeft_kron_row
#print axioms kron_normalized
#print axioms kron_normalizedAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
