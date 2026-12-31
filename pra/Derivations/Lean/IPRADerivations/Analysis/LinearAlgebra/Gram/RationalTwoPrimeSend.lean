import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTwoPrimes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalThreeMarks

/-! # Identity transport between two points supported at the same two primes

The third mark is automatic outside the support. Neither testing matrix
needs an integrality hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (fixesRows fixesRows_congr fixesRows_id)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q r m A B S T : PTm n}

theorem two_prime_product_at (r m A B S T : PTm n) {p q : PTm n}
    (pq : Γ ⊢[PRAAx] lt p q) :
    let atPoint := fun X Y => point twoPrimeRows r q m (twoPrimeArgs m p q X Y)
    Γ ⊢[PRAAx] matEq (atPoint (matMul A S m m m) (matMul B T m m m))
      (matMul (atPoint A B) (atPoint S T) m m m) m m := by
  dsimp only
  ipra_rcases eq_or_ne r p as ep | np with [pq]
  · ipra_rw [ep] using [subst_matEq,subst_point,subst_matMul]
    exact matEq_of_eq ((two_prime_left m _ _ pq).eqTrans
      (matMul_congr (two_prime_left m A B pq) (two_prime_left m S T pq)
        (.eqRefl _) (.eqRefl _) (.eqRefl _)).eqSymm)
  ipra_rcases eq_or_ne r q as eq | nq with [np,pq]
  · ipra_rw [eq] using [subst_matEq,subst_point,subst_matMul]
    exact matEq_of_eq ((two_prime_right m _ _ pq).eqTrans
      (matMul_congr (two_prime_right m A B pq) (two_prime_right m S T pq)
        (.eqRefl _) (.eqRefl _) (.eqRefl _)).eqSymm)
  ipra_rw [two_prime_other m (matMul A S m m m) (matMul B T m m m) np nq,
    two_prime_other m A B np nq,two_prime_other m S T np nq] using [subst_matEq,subst_matMul]
  exact matEq_symm (matMul_id_left _ _ _)

theorem change_identity_of_points {L : PTm 2} {D t u : PTm n}
    (l : Γ ⊢[PRAAx] point L r D m t ≐ A) (s : Γ ⊢[PRAAx] point L r D m u ≐ S) :
    Γ ⊢[PRAAx] matEq (changeAt L r m D (identityMat m) t u) (frame A S m) m m := by
  unfold changeAt
  ipra_rw [l,s] using [subst_matEq,subst_transport]
  exact matMul_congr_left S m m m (matMul_id_right _ m m)

theorem two_prime_change_other (m A B S T : PTm n)
    (rp : Γ ⊢[PRAAx] neg (r ≐ p)) (rq : Γ ⊢[PRAAx] neg (r ≐ q)) :
    Γ ⊢[PRAAx] matEq (changeAt twoPrimeRows r m q (identityMat m)
      (twoPrimeArgs m p q A B) (twoPrimeArgs m p q S T)) (identityMat m) m m := by
  unfold changeAt
  ipra_rw [two_prime_other m A B rp rq,two_prime_other m S T rp rq] using
    [subst_matEq,subst_transport]
  exact transport_identity _ _

theorem two_prime_integral (K : PTm n)
    (ip : Γ ⊢[PRAAx] integralRect p (changeAt twoPrimeRows p m q (identityMat m)
      (twoPrimeArgs m p q A B) (twoPrimeArgs m p q S T)) m m)
    (iq : Γ ⊢[PRAAx] integralRect q (changeAt twoPrimeRows q m q (identityMat m)
      (twoPrimeArgs m p q A B) (twoPrimeArgs m p q S T)) m m) :
    Γ ⊢[PRAAx] integralThrough twoPrimeRows m q (identityMat m)
      (twoPrimeArgs m p q A B) (twoPrimeArgs m p q S T) K := by
  unfold integralThrough
  ipra_enter [_le,hr] with [ip,iq] using
    [subst_prime,subst_integralRect,subst_changeAt,subst_identityMat,subst_twoPrimeArgs]
  ipra_scope r _ _ shifting [p,q]
  ipra_rcases eq_or_ne r p' as ep | rp with [ip,iq,hr]
  · ipra_rw [ep] using [subst_integralRect,subst_changeAt]
    exact ip
  ipra_rcases eq_or_ne r q' as eq | rq with [iq,hr,rp]
  · ipra_rw [eq] using [subst_integralRect,subst_changeAt]
    exact iq
  exact integralRect_congr_matEq _ _ _ _ _ hr (wellFormedRect_matMul _ _ _ _ _)
    (two_prime_change_other _ _ _ _ _ rp rq) (integralRect_identityMat _ _ hr)

theorem two_prime_send {E a C U h N W J : PTm n}
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (pq : Γ ⊢[PRAAx] lt p q) (np : Γ ⊢[PRAAx] neg (N ≐ p)) (nq : Γ ⊢[PRAAx] neg (N ≐ q))
    (fp : Γ ⊢[PRAAx] integralRect p (frame A S (U*h)) (U*h) (U*h) ⋏
      fixesRows p one W (U*h) (frame A S (U*h)) (U*h))
    (fq : Γ ⊢[PRAAx] integralRect q (frame B T (U*h)) (U*h) (U*h) ⋏
      fixesRows q one W (U*h) (frame B T (U*h)) (U*h)) :
    Γ ⊢[PRAAx] markedSend twoPrimeRows threeMarks E a (basisTraceGram E C h) U h q
      (threeData p q N (U*h) h W J) (identityMat (U*h))
      (twoPrimeArgs (U*h) p q A B) (twoPrimeArgs (U*h) p q S T) := by
  let d := U*h
  let t := twoPrimeArgs d p q A B
  let u := twoPrimeArgs d p q S T
  have lp := change_identity_of_points (two_prime_left d A B pq) (two_prime_left d S T pq)
  have lq := change_identity_of_points (two_prime_right d A B pq) (two_prime_right d S T pq)
  have ln := two_prime_change_other d A B S T np nq
  refine .andI (.andI (identity_isometry _ U b.andE₂.andE₁.andE₁)
    (.andI (two_prime_integral _ ?_ ?_) (principal_none _ _ _ _ _ _))) ?_
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) lp fp.andE₁
  · exact integralRect_congr_matEq _ _ _ _ _ hq (wellFormedRect_matMul _ _ _ _ _) lq fq.andE₁
  exact (three_rows twoPrimeRows d h W J q (identityMat d) t u hp hq hn).iffMpr
    (.andI (fixesRows_congr hp (matEq_symm lp) fp.andE₂)
      (.andI (fixesRows_congr hq (matEq_symm lq) fq.andE₂)
        (fixesRows_congr hn (matEq_symm ln) (fixesRows_id one J h d hn))))

#print axioms two_prime_product_at
#print axioms change_identity_of_points
#print axioms two_prime_change_other
#print axioms two_prime_integral
#print axioms two_prime_send

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
