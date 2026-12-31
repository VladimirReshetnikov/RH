import IPRADerivations.Algebra.QuadraticFractionRows
import IPRADerivations.Foundations.SignedActionCongruence

/-! # Independence of the representatives of a finite linear map

Two rectangular signed matrices encode the real and imaginary outputs
of a linear map on integral coordinates. The principal test at modulus
K only depends on the matrices and the input modulo K. For a fraction
use K = H D, where H clears the denominator and D is the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder same_remainder_difference same_residue)
open LeanProofs.IPRA.ZB (action actionArgs sameMod matrixMod action_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem test_mod (a b : ZT n) (π u v : QT n) (K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] remainder u.re K ≐ remainder v.re K)
    (hi : Γ ⊢[PRAAx] remainder u.im K ≐ remainder v.im K) :
    Γ ⊢[PRAAx] Fm.iff (test a b π u K) (test a b π v K) := by
  let z := QT.mul a b (QT.conj b π) (QT.sub (divide u K) (divide v K))
  have h := same_remainder_difference _ _ _ hk hr
  have e := same_remainder_difference _ _ _ hk hi
  refine .iffAnd (.eqIff (same_residue _ _ _ z.re hk ?_) (.eqRefl _))
    (.eqIff (same_residue _ _ _ z.im hk ?_) (.eqRefl _))
  · ipra_zlc [z,divide,QT.sub,QT.mul] ZT.toZ Γ (QT.conj b π).re * h +
      ZT.toZ Γ (a * (QT.conj b π).im) * e
  · ipra_zlc [z,divide,QT.sub,QT.mul,QT.conj] ZT.toZ Γ π.re * e - ZT.toZ Γ π.im * h

theorem principal_mod (f g r s : ZB) (a b : ZT n) (π : QT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hr : Γ ⊢[PRAAx] sameMod f r N x y K)
    (hi : Γ ⊢[PRAAx] sameMod g s N x y K) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b π K N x))
      (le one (principalBit r s a b π K N y)) := by
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift K) := by
    simpa [Fm.shift,Syn.shift] using hk.shift
  have e := test_mod (liftZ a) (liftZ b) (liftQ π) (entry f g (var 0) (Syn.shift x))
    (entry r s (var 0) (Syn.shift y)) _ pos.wk hr.allImpOpen hi.allImpOpen
  have equiv := Prf.allImpI e
  refine (column_test f g a b π K N x hk).iffTrans
    (Prf.iffTrans ?_ (column_test r s a b π K N y hk).iffSymm)
  exact .iffI (.impI (.allImpI (equiv.wk.allImpOpen.iffMp Prf.hyp0.allImpOpen)))
    (.impI (.allImpI (equiv.wk.allImpOpen.iffMpr Prf.hyp0.allImpOpen)))

theorem principal_action_mod (R S U V f g : ZB) (a b : ZT n) (π : QT n)
    (K N L p q x y : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] matrixMod R U N L p q K)
    (hi : Γ ⊢[PRAAx] matrixMod S V N L p q K) (hv : Γ ⊢[PRAAx] sameMod f g L x y K) :
    Γ ⊢[PRAAx] Fm.iff
      (le one (principalBit (action R f) (action S f) a b π K N (actionArgs L p x)))
      (le one (principalBit (action U g) (action V g) a b π K N (actionArgs L q y))) :=
  principal_mod _ _ _ _ _ _ _ _ _ _ _ hk (action_mod R U f g _ _ _ _ _ _ _ hk hr hv)
    (action_mod S V f g _ _ _ _ _ _ _ hk hi hv)

#print axioms test_mod
#print axioms principal_mod
#print axioms principal_action_mod

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
