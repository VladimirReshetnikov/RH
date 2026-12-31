import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointProductBorder

/-! # A common two-prime translation for points from different rows

Each point is tabulated at its own cutoff. The multiplier acts on
the same block in both points, independently of their support bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 63000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm 2}
  {B A x y p q N E a C U V h Q J z t u k K c : PTm n}

def extensionCode (R : PTm 2) (U V h B q x t k : PTm n) :=
  pointCode (borderRows (productRows R codeRows)) (B+(q+q)) (twoPrimeExtension U V h B q x t k)

theorem extension_code_product (R : PTm 2) (U V h B x t k : PTm n) (pq : Γ ⊢[PRAAx] lt p q) :
    let ext := extensionCode R U V h B q x t
    let i := ext (twoPrimeUnit (U*h) p q)
    let v := ext k
    Γ ⊢[PRAAx] pointProduct codeRows (borderRows (borderRows twoPrimeRows)) codeRows
      ((U+V+one)*h) (fstT i) q (fstT v) (sndT i) (extendTwice U V h k) (sndT v) :=
  point_product_same (same_point_symm (pointCode_same _ _ _ _))
    (same_point_symm (pointCode_same _ _ _ _)) (two_prime_extension_product R U V h B x t k pq)

theorem two_prime_pair_right
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (pq : Γ ⊢[PRAAx] lt p q) (qn : Γ ⊢[PRAAx] lt q N)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (mk : let m := (U+V+one)*h
          Γ ⊢[PRAAx] c ≐ threeData p q N m h (blockMetric Q (U+V+one) h) J)
    (ix : Γ ⊢[PRAAx] integralPoint twoPrimeRows E a C U h q k)
    (fi : Γ ⊢[PRAAx] isometricPoint (borderRows (productRows R codeRows)) E a
      (basisTraceGram E C h) (U+V+one) h (B+(q+q))
      (twoPrimeExtension U V h B q x t (twoPrimeUnit (U*h) p q)))
    (f : let i := twoPrimeUnit (U*h) p q
         Γ ⊢[PRAAx] pairEquivalent (.rows threeMarks) codeRows codeIndex E a (basisTraceGram E C h)
           C (U+V+one) h K c (extensionCode R U V h B q x t i) (extensionCode R U V h A q y u i) z) :
    Γ ⊢[PRAAx] pairEquivalent (.rows threeMarks) codeRows codeIndex E a (basisTraceGram E C h)
      C (U+V+one) h K c (extensionCode R U V h B q x t k) (extensionCode R U V h A q y u k) z := by
  dsimp only at f mk
  ipra_rw [mk] at f using [subst_pairEquivalent]
  ipra_rw [mk] using [subst_pairEquivalent]
  have full := integral_point_border one b (integral_point_border V b ix)
  have unit := matEq_of_eq (M := U*h) (N := U*h) (point_gt twoPrimeRows N q (U*h) k qn)
  exact pair_right_equivalent hp hq hn b iq ((pointCode_isometric_iff _ _ _ _ _ _ _ _).iffMp fi)
    full (extend_twice_identity V unit) (extension_code_product R U V h B x t k pq)
    (extension_code_product R U V h A y u k pq) f

#print axioms extension_code_product
#print axioms two_prime_pair_right

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
