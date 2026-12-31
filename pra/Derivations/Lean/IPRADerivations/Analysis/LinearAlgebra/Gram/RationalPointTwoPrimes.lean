import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint

/-! # Rational points supported at two primes

The row argument stores the dimension and the two pairs of places
and matrices. The second place is the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twoPrimeArgs (m p q A B : PTm n) := pairT m (pairT (pairT p A) (pairT q B))

ipra_subst twoPrimeArgs [subst_pairT]

def twoPrimeRows : PTm 2 :=
  let m := fstT (var 1)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  sel (eqb (var 0) (fstT x)) (sndT x)
    (sel (eqb (var 0) (fstT y)) (sndT y) (identityMat m))

theorem two_prime_at (r m p q A B : PTm n) :
    Γ ⊢[PRAAx] inst2 twoPrimeRows r (twoPrimeArgs m p q A B) ≐
      sel (eqb r p) A (sel (eqb r q) B (identityMat m)) := by
  ipra_eval! [twoPrimeRows,twoPrimeArgs,sel,subst_eqb,subst_identityMat]

variable {p q r : PTm n}

theorem two_prime_left (m A B : PTm n) (pq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] point twoPrimeRows p q m (twoPrimeArgs m p q A B) ≐ A :=
  (point_le _ _ _ _ _ (le_of_lt pq)).eqTrans ((two_prime_at p m p q A B).eqTrans
    (sel_one (eqb_of_eq (.eqRefl p))))

theorem two_prime_right (m A B : PTm n) (pq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] point twoPrimeRows q q m (twoPrimeArgs m p q A B) ≐ B :=
  (point_le _ _ _ _ _ (le_refl q)).eqTrans ((two_prime_at q m p q A B).eqTrans
    ((sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt pq)))).eqTrans
      (sel_one (eqb_of_eq (.eqRefl q)))))

theorem two_prime_other (m A B : PTm n)
    (rp : Γ ⊢[PRAAx] neg (r ≐ p)) (rq : Γ ⊢[PRAAx] neg (r ≐ q)) :
    Γ ⊢[PRAAx] point twoPrimeRows r q m (twoPrimeArgs m p q A B) ≐ identityMat m := by
  ipra_rcases lt_or_le q r as high | low with [rp,rq]
  · exact point_gt _ _ _ _ _ high
  exact (point_le _ _ _ _ _ low).eqTrans ((two_prime_at r m p q A B).eqTrans
    ((sel_zero (eqb_of_ne rp)).eqTrans (sel_zero (eqb_of_ne rq))))

variable {E a H U h A B : PTm n}

theorem isometry_select (r p : PTm n) (f : Γ ⊢[PRAAx] isometry E a H U h A)
    (g : Γ ⊢[PRAAx] isometry E a H U h B) :
    Γ ⊢[PRAAx] isometry E a H U h (sel (eqb r p) A B) := by
  ipra_rcases eq_or_ne r p as hit | miss with [f,g]
  · ipra_rw [sel_one (eqb_of_eq hit)] using [subst_isometry]
    exact f
  ipra_rw [sel_zero (eqb_of_ne miss)] using [subst_isometry]
  exact g

theorem two_prime_isometric (p q : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometry E a H U h A) (g : Γ ⊢[PRAAx] isometry E a H U h B) :
    Γ ⊢[PRAAx] isometricPoint twoPrimeRows E a H U h q (twoPrimeArgs (U*h) p q A B) := by
  unfold isometricPoint
  ipra_enter [_low,_prime] with [alg,f,g] using
    [subst_prime,subst_isCommRatAlg,subst_isometry,subst_inst2,subst_twoPrimeArgs]
  ipra_rw [two_prime_at] using [subst_isometry]
  exact isometry_select _ _ f (isometry_select _ _ g (identity_isometry _ _ alg))

#print axioms subst_twoPrimeArgs
#print axioms two_prime_at
#print axioms two_prime_left
#print axioms two_prime_right
#print axioms two_prime_other
#print axioms isometry_select
#print axioms two_prime_isometric

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
