import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneResponses

/-! # Recovering the unscaled action at finite precision

An evaluated action W can represent p^l K up to the input
precision. Replacing W on either side of the integral response
costs no digits. Cancelling p^l then removes the action denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 19900

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k l H K W A X Y Z m : PTm n}

def responsePrecision (l e k : PTm n) :=
  let N := e+(e+k)
  l+(N+N)

ipra_subst responsePrecision [PTm.subst_add]

theorem precision_square (l e k : PTm n) :
    let N := e+(e+k)
    Γ ⊢[PRAAx] le (N+N) (responsePrecision l e k) :=
  le_add_left _ _

theorem precision_loss (l e k : PTm n) :
    Γ ⊢[PRAAx] le (l+(e+(e+k))) (responsePrecision l e k) :=
  add_le_add_left _ (le_add_right _ _)

theorem precision_radical (l e k : PTm n) :
    Γ ⊢[PRAAx] le (e+k) (responsePrecision l e k) :=
  le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (precision_loss l e k))

theorem twice_at (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] modAt p k X Y m m) :
    Γ ⊢[PRAAx] modAt p k (twice p e X m) (twice p e Y m) m m :=
  scaleAt _ hp (scaleAt _ hp h)

theorem cancel_action (hp : Γ ⊢[PRAAx] prime p) (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (link : Γ ⊢[PRAAx] modAt p (l+k) W (scaleMat (natCode (pw p l)) K m m) m m)
    (eq : Γ ⊢[PRAAx] modAt p (l+k) (matAdd (twice p e (matMul W Z m m m) m)
      (scaleMat (natCode (pw p l*H)) Y m m) m m) (twice p e (matMul Z W m m m) m) m m) :
    Γ ⊢[PRAAx] modAt p k (matAdd (twice p e (matMul K Z m m m) m)
      (scaleMat (natCode H) Y m m) m m) (twice p e (matMul Z K m m m) m) m m := by
  let c := natCode (pw p l)
  have wz := congrAt hp (rightAt hp link iz) (matEq_refl _ _ _)
    (RationalMatrixScaling.scaleMat_mul_right c K Z m m m)
  have zw := congrAt hp (leftAt hp iz link) (matEq_refl _ _ _)
    (RationalMatrixScaling.scaleMat_mul_left c Z K m m m)
  have left := congrAt hp (twice_at e hp wz) (matEq_refl _ _ _) (matEq_symm (commute_twice _ _ _ _ _))
  have right := congrAt hp (twice_at e hp zw) (matEq_refl _ _ _) (matEq_symm (commute_twice _ _ _ _ _))
  have x := addAt hp left (eqAt hp (matEq_symm (nat_scale_mul (pw p l) H Y m m)))
  refine cancelPowerAt (e := l) hp (congrAt hp
    (transAt hp (symmAt hp x) (transAt hp eq right)) ?_ (matEq_refl _ _ _))
  ipra_mat_expr

theorem response_of_cleared (hp : Γ ⊢[PRAAx] prime p) (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (link : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) W (scaleMat (natCode (pw p l)) K m m) m m)
    (za : Γ ⊢[PRAAx] bound p (matMul Z A m m m) m m (ZT.ofNat (responsePrecision l e k)))
    (az : Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (matMul A Z m m m)
      (scaleMat (natCode (pw p e)) Z m m) m m)
    (eq : let Y := sandwich (pw p e) A X m
      Γ ⊢[PRAAx] modAt p (responsePrecision l e k) (matAdd (twice p e (matMul W Z m m m) m)
        (scaleMat (natCode (pw p l*H)) Y m m) m m) (twice p e (matMul Z W m m m) m) m m) :
    Γ ⊢[PRAAx] localResponse p e k H A K m X Z := by
  have lo := precision_radical (Γ := Γ) l e k
  refine .andI iz (.andI (bound_mono ?_ za) (.andI (lowerAt lo az) ?_))
  · exact le_congr (add_zero _).eqSymm (add_zero _).eqSymm lo
  exact cancel_action hp iz (lowerAt (precision_loss l e k) link) (lowerAt (precision_loss l e k) eq)

#print axioms precision_square
#print axioms precision_loss
#print axioms precision_radical
#print axioms twice_at
#print axioms cancel_action
#print axioms response_of_cleared

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
