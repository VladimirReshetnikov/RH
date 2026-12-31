import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicEncoding
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation

/-! # Commutation with scalar actions of a monic quotient

The scalar block commutes separately with the two components of
the quadratic block. This uses the common modulus F and requires
no irreducibility or coprimality of the polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianSignedScalar (signed_balance signed_congr signed_mul)
open RationalMonicAction (action)
open RationalSquareComposition (get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_mul (a b : ZT n) {x y t : PTm n} {u v : QT n}
    (hu : Γ ⊢[PRAAx] scalarCode x u) (hv : Γ ⊢[PRAAx] pairCode y t v) :
    Γ ⊢[PRAAx] pairCode (qmul x y) (qmul x t) (QT.mul a b u v) := by
  have r : Γ ⊢[PRAAx] ZT.eq (u.re*v.re) (QT.mul a b u v).re := by
    ipra_zlc [QT.mul] ZT.toZ Γ (-(a*v.im)) * hu.andE₂
  have s : Γ ⊢[PRAAx] ZT.eq (u.re*v.im) (QT.mul a b u v).im := by
    ipra_zlc [QT.mul] ZT.toZ Γ (-(v.re+b*v.im)) * hu.andE₂
  exact .andI ((qmul_congr hu.andE₁ hv.andE₁).eqTrans
    ((signed_mul _ _ _ _).eqTrans (signed_congr r)))
    ((qmul_congr hu.andE₁ hv.andE₂).eqTrans ((signed_mul _ _ _ _).eqTrans (signed_congr s)))

theorem mul_scalar (a b : ZT n) {x y t : PTm n} {u v : QT n}
    (hv : Γ ⊢[PRAAx] pairCode y t v) (hu : Γ ⊢[PRAAx] scalarCode x u) :
    Γ ⊢[PRAAx] pairCode (qmul y x) (qmul t x) (QT.mul a b v u) := by
  have e : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b u v) (QT.mul a b v u) := by
    apply QT.derive a b
    rw [QT.toQ_mul,QT.toQ_mul,_root_.mul_comm]
  have h := scalar_mul a b hu hv
  exact .andI ((qmul_commutative y x).eqTrans (h.andE₁.eqTrans (signed_congr e.andE₁)))
    ((qmul_commutative t x).eqTrans (h.andE₂.eqTrans (signed_congr e.andE₂)))

theorem commute_at (D B : QBody) (a b : ZT n) (F G H K m h l z w : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hl : Γ ⊢[PRAAx] lt l m)
    (hd : Γ ⊢[PRAAx] representsScalar D m (action F G m) z)
    (hb : Γ ⊢[PRAAx] representsPair B m (action F H m) (action F K m) w) :
    Γ ⊢[PRAAx] QT.eqFm (QBody.product D B a b m h l z w) (QBody.product B D a b m h l w z) := by
  let X := action F G m
  let Y := action F H m
  let T := action F K m
  have d := product_code D B a b X Y X T m h l z w hh hl (by
    ipra_enter [hk] with [hh,hl,hd,hb] using [X,Y,T,subst_representsScalar,subst_representsPair]
    exact scalar_mul (liftZ a) (liftZ b) (scalar_at hd hh hk) (pair_at hb hk hl))
  have e := product_code B D a b Y X T X m h l w z hh hl (by
    ipra_enter [hk] with [hh,hl,hd,hb] using [X,Y,T,subst_representsScalar,subst_representsPair]
    exact mul_scalar (liftZ a) (liftZ b) (pair_at hb hh hk) (scalar_at hd hk hl))
  have c (u : PTm n) := get (RationalMonicCommutation.commute F G u m) hh hl
  exact .andI (signed_balance (d.andE₁.eqSymm.eqTrans ((c H).eqTrans e.andE₁)))
    (signed_balance (d.andE₂.eqSymm.eqTrans ((c K).eqTrans e.andE₂)))

#print axioms scalar_mul
#print axioms mul_scalar
#print axioms commute_at

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
