import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCancelCommonFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoPrimeSend

/-! # Changes of frame for products at two primes

Multiplying the source by the identity and evaluating the target
product at its two places gives the same local transition as the
product decoder with twice the support bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transport_congr_points {A A' B B' m : PTm n} (γ : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m))
    (l : Γ ⊢[PRAAx] matEq A' A m m) (s : Γ ⊢[PRAAx] matEq B' B m m) :
    Γ ⊢[PRAAx] matEq (transport A' B' γ m) (transport A B γ m) m m :=
  matEq_matMul (matMul_congr_left γ m m m
    (matEq_symm (ratInv_congr_matEq (matEq_symm l) nz))) s

variable {p q r m A B : PTm n}

theorem two_prime_identity_at (r m : PTm n) (pq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] point twoPrimeRows r q m
      (twoPrimeArgs m p q (identityMat m) (identityMat m)) ≐ identityMat m := by
  ipra_rcases eq_or_ne r p as ep | np with [pq]
  · ipra_rw [ep] using [subst_point]
    exact two_prime_left m _ _ pq
  ipra_rcases eq_or_ne r q as eq | nq with [np,pq]
  · ipra_rw [eq] using [subst_point]
    exact two_prime_right m _ _ pq
  exact two_prime_other m _ _ np nq

theorem two_prime_change_product (F G S T : PTm n)
    (pq : Γ ⊢[PRAAx] lt p q) (hr : Γ ⊢[PRAAx] prime r)
    (valid : Γ ⊢[PRAAx] validPoint twoPrimeRows m q (twoPrimeArgs m p q A B)) :
    let id := twoPrimeArgs m p q (identityMat m) (identityMat m)
    let V := twoPrimeArgs m p q A B
    let X := twoPrimeArgs m p q F G
    let Y := twoPrimeArgs m p q S T
    let Z := twoPrimeArgs m p q (matMul F S m m m) (matMul G T m m m)
    Γ ⊢[PRAAx] matEq (changeAt (productRows twoPrimeRows twoPrimeRows) r m (q+q)
      (identityMat m) (productArgs m q q V id) (productArgs m q q X Y))
      (changeAt twoPrimeRows r m q (identityMat m) V Z) m m := by
  intro id V X Y Z
  have l := point_product_at (point_product_rows twoPrimeRows twoPrimeRows m q q V id) hr
  have s := point_product_at (point_product_rows twoPrimeRows twoPrimeRows m q q X Y) hr
  have unit := matEq_of_eq (M := m) (N := m) (two_prime_identity_at r m pq)
  exact transport_congr_points (identityMat m) (valid_at hr valid)
    (matEq_trans l (matEq_trans (matMul_congr_right _ m m m unit) (matMul_id_right _ m m)))
    (matEq_trans s (matEq_symm (two_prime_product_at r m F G S T pq)))

theorem two_prime_product_change (F G S T : PTm n)
    (pq : Γ ⊢[PRAAx] lt p q)
    (valid : Γ ⊢[PRAAx] validPoint twoPrimeRows m q (twoPrimeArgs m p q A B)) :
    let id := twoPrimeArgs m p q (identityMat m) (identityMat m)
    let V := twoPrimeArgs m p q A B
    let X := twoPrimeArgs m p q F G
    let Y := twoPrimeArgs m p q S T
    let Z := twoPrimeArgs m p q (matMul F S m m m) (matMul G T m m m)
    Γ ⊢[PRAAx] sameChange twoPrimeRows (productRows twoPrimeRows twoPrimeRows) m q (q+q)
      (identityMat m) V Z (productArgs m q q V id) (productArgs m q q X Y) := by
  dsimp only [sameChange]
  ipra_enter [hr] with [pq,valid] using [subst_prime,subst_matEq,subst_changeAt,subst_validPoint,
    subst_twoPrimeArgs,subst_productArgs,subst_identityMat,subst_matMul]
  exact two_prime_change_product (Syn.shift F) (Syn.shift G) (Syn.shift S) (Syn.shift T) pq hr valid

#print axioms transport_congr_points
#print axioms two_prime_identity_at
#print axioms two_prime_change_product
#print axioms two_prime_product_change

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
