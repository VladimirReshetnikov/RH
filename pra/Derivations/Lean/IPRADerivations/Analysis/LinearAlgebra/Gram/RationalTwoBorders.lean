import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderProductTransport

/-! # Two successive extensions of an isometric point

Adjoin V coordinates, multiply on the left by an arbitrary isometric
point of the new rank, then adjoin a single coordinate. The point code
uses the original cutoff of the first point in the product program. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R : PTm 2}
  {D B t u x p q N E a H U V h Q J : PTm n}

def twoBorderArgs (L : PTm 2) (U V h B D x t : PTm n) :=
  borderProductArgs ((U+V)*h) h B D x (sndT (borderCode L (U*h) (V*h) D t))

ipra_subst twoBorderArgs [subst_borderProductArgs,subst_sndT,subst_borderCode]

theorem two_border_code (R L : PTm 2) (U V h B D x t : PTm n) :
    let i := borderCode L (U*h) (V*h) D t
    Γ ⊢[PRAAx] borderProduct R codeRows ((U+V)*h) h B (fstT i) x (sndT i) ≐
      pointCode (borderRows (productRows R codeRows)) (B+D) (twoBorderArgs L U V h B D x t) := by
  dsimp only
  ipra_rw [borderCode_fst] using [subst_borderProduct]

theorem border_isometric_at_cutoff (V : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (g : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint codeRows E a H (U+V) h D (sndT (borderCode L (U*h) (V*h) D t)) :=
  same_point_isometric alg (pointCode_at_cutoff _ _ _ _) (border_isometric V alg g)

theorem two_border_isometric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometricPoint R E a H (U+V) h B x)
    (g : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint (borderRows (productRows R codeRows)) E a H (U+V+one) h
      (B+D) (twoBorderArgs L U V h B D x t) :=
  border_product_args_isometric alg l (border_isometric_at_cutoff V alg g)

theorem marked_two_borders (J' : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (l : Γ ⊢[PRAAx] isometricPoint R E a H (U+V) h B x)
    (g : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a H U h D
      (threeData p q N (U*h) h (blockMetric Q U h) J) (identityMat (U*h)) t u)
    (fn : Γ ⊢[PRAAx] matEq (changeAt L N (U*h) D (identityMat (U*h)) t u)
      (identityMat (U*h)) (U*h) (U*h)) :
    let m := (U+V+one)*h
    Γ ⊢[PRAAx] markedSend (borderRows (productRows R codeRows)) threeMarks E a H (U+V+one) h
      (B+D) (threeData p q N m h (blockMetric Q (U+V+one) h) J') (identityMat m)
      (twoBorderArgs L U V h B D x t) (twoBorderArgs L U V h B D x u) :=
  marked_border_product J' alg hp hq hn l (border_isometric_at_cutoff V alg g)
    (marked_border_at_cutoff V zero alg hp hq hn (valid_point g) f fn)
    (change_border_identity V hn (valid_point g) fn)

#print axioms subst_twoBorderArgs
#print axioms two_border_code
#print axioms border_isometric_at_cutoff
#print axioms two_border_isometric
#print axioms marked_two_borders

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
