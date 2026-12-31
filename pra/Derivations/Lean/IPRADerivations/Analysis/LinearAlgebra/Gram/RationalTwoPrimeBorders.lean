import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoBorders
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoPrimeProducts

/-! # Extending products at two primes through a common point

The two product inputs have the same shape. The representative is
paired with an identity so that the support bounds agree even when
the product program uses a larger cutoff than the original points. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 63000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm 2}
  {B x p q N E a H U V h Q J A C t u : PTm n}

def twoPrimeUnit (m p q : PTm n) :=
  twoPrimeArgs m p q (identityMat m) (identityMat m)

def twoPrimeExtension (U V h B q x t u : PTm n) :=
  twoBorderArgs (productRows twoPrimeRows twoPrimeRows) U V h B (q+q) x
    (productArgs (U*h) q q t u)

ipra_subst twoPrimeUnit [subst_twoPrimeArgs,subst_identityMat]
ipra_subst twoPrimeExtension [subst_twoBorderArgs,subst_productArgs]

theorem two_prime_unit (H U p q : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) :
    Γ ⊢[PRAAx] isometricPoint twoPrimeRows E a H U h q (twoPrimeUnit (U*h) p q) :=
  two_prime_isometric p q alg (identity_isometry H U alg) (identity_isometry H U alg)

theorem two_prime_extension_code (R : PTm 2) (U V h B q x t u : PTm n) :
    let i := borderProduct twoPrimeRows twoPrimeRows (U*h) (V*h) q q t u
    Γ ⊢[PRAAx] borderProduct R codeRows ((U+V)*h) h B (fstT i) x (sndT i) ≐
      pointCode (borderRows (productRows R codeRows)) (B+(q+q)) (twoPrimeExtension U V h B q x t u) :=
  two_border_code R (productRows twoPrimeRows twoPrimeRows) U V h B (q+q) x (productArgs (U*h) q q t u)

theorem two_prime_extension_isometric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometricPoint R E a H (U+V) h B x)
    (g : Γ ⊢[PRAAx] isometricPoint twoPrimeRows E a H U h q t)
    (k : Γ ⊢[PRAAx] isometricPoint twoPrimeRows E a H U h q u) :
    Γ ⊢[PRAAx] isometricPoint (borderRows (productRows R codeRows)) E a H (U+V+one) h
      (B+(q+q)) (twoPrimeExtension U V h B q x t u) :=
  two_border_isometric alg l (product_isometric alg g k)

theorem two_prime_extension_send (F G S T J' : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (pq : Γ ⊢[PRAAx] lt p q) (np : Γ ⊢[PRAAx] neg (N ≐ p)) (nq : Γ ⊢[PRAAx] neg (N ≐ q))
    (l : Γ ⊢[PRAAx] isometricPoint R E a H (U+V) h B x)
    (g : Γ ⊢[PRAAx] isometricPoint twoPrimeRows E a H U h q (twoPrimeArgs (U*h) p q A C))
    (f : let d := U*h
         Γ ⊢[PRAAx] markedSend twoPrimeRows threeMarks E a H U h q
           (threeData p q N d h (blockMetric Q U h) J) (identityMat d)
           (twoPrimeArgs d p q A C) (twoPrimeArgs d p q (matMul F S d d d) (matMul G T d d d))) :
    let d := U*h
    let m := (U+V+one)*h
    let ext := twoPrimeExtension U V h B q x
    Γ ⊢[PRAAx] markedSend (borderRows (productRows R codeRows)) threeMarks E a H (U+V+one) h
      (B+(q+q)) (threeData p q N m h (blockMetric Q (U+V+one) h) J') (identityMat m)
      (ext (twoPrimeArgs d p q A C) (twoPrimeUnit d p q))
      (ext (twoPrimeArgs d p q F G) (twoPrimeArgs d p q S T)) := by
  have e := two_prime_product_change F G S T pq (valid_point g)
  exact marked_two_borders J' alg hp hq hn l (product_isometric alg g (two_prime_unit H U p q alg))
    (marked_same_change e f)
    (matEq_trans (same_change_at e hn) (two_prime_change_other _ _ _ _ _ np nq))

#print axioms subst_twoPrimeUnit
#print axioms subst_twoPrimeExtension
#print axioms two_prime_unit
#print axioms two_prime_extension_code
#print axioms two_prime_extension_isometric
#print axioms two_prime_extension_send

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
