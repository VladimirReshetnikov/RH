import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointProductBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRightTransport

/-! # Right translation of the two-prime labels

Use the same isometry between the two outputs after replacing the
common identity input by an integral point. Its cutoff is below the
third mark, where the expanded multiplier remains the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm 2}
  {B x p q N E a C U V h Q J z t u k : PTm n}

theorem two_prime_right_equivalent
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (pq : Γ ⊢[PRAAx] lt p q) (qn : Γ ⊢[PRAAx] lt q N)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (mk : let m := (U+V+one)*h
          Γ ⊢[PRAAx] z ≐ threeData p q N m h (blockMetric Q (U+V+one) h) J)
    (ix : Γ ⊢[PRAAx] integralPoint twoPrimeRows E a C U h q k)
    (nt : Γ ⊢[PRAAx] validPoint (borderRows (productRows R codeRows)) ((U+V+one)*h) (B+(q+q))
      (twoPrimeExtension U V h B q x t (twoPrimeUnit (U*h) p q)))
    (f : let i := twoPrimeUnit (U*h) p q
         let ext := twoPrimeExtension U V h B q x
         Γ ⊢[PRAAx] equivalentAt (.rows threeMarks) (borderRows (productRows R codeRows))
           E a (basisTraceGram E C h) (U+V+one) h (B+(q+q)) z (ext t i) (ext u i)) :
    let ext := twoPrimeExtension U V h B q x
    Γ ⊢[PRAAx] equivalentAt (.rows threeMarks) (borderRows (productRows R codeRows))
      E a (basisTraceGram E C h) (U+V+one) h (B+(q+q)) z (ext t k) (ext u k) := by
  dsimp only at f mk ⊢
  ipra_rw [mk] at f using [subst_equivalentAt]
  ipra_rw [mk] using [subst_equivalentAt]
  have full := integral_point_border one b (integral_point_border V b ix)
  have unit := matEq_of_eq (M := U*h) (N := U*h) (point_gt twoPrimeRows N q (U*h) k qn)
  exact equivalent_common_right hp hq hn b iq nt full (extend_twice_identity V unit)
    (two_prime_extension_product R U V h B x t k pq)
    (two_prime_extension_product R U V h B x u k pq) f

#print axioms two_prime_right_equivalent

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
