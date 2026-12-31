import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCodes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRightTransport

/-! # Translating pairs with independent support bounds

Pad each pair at the sum of its two bounds. The equations for right
multiplication hold at all primes, so the initial and translated
pairs can use different padding bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm 2}

theorem point_product_same {L L' T T' : PTm 2} {m B B' D A A' t t' x u u' : PTm n}
    (l : Γ ⊢[PRAAx] samePoint L' L m B' B t' t)
    (r : Γ ⊢[PRAAx] samePoint T' T m A' A u' u)
    (prod : Γ ⊢[PRAAx] pointProduct L R T m B D A t x u) :
    Γ ⊢[PRAAx] pointProduct L' R T' m B' D A' t' x u' := by
  unfold pointProduct
  ipra_enter [hp] with [l,r,prod] using [subst_prime,subst_samePoint,subst_pointProduct,
    subst_point,subst_matEq,subst_matMul]
  ipra_rw [same_point_at l hp,same_point_at r hp] using [subst_matEq,subst_matMul]
  exact point_product_at prod hp

variable {p q N E a C U h Q J i j v w D x K z : PTm n}

theorem pair_right_equivalent
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (fi : Γ ⊢[PRAAx] isometricPoint codeRows E a (basisTraceGram E C h) U h (fstT i) (sndT i))
    (ix : Γ ⊢[PRAAx] integralPoint R E a C U h D x)
    (unit : Γ ⊢[PRAAx] matEq (point R N D (U*h) x) (identityMat (U*h)) (U*h) (U*h))
    (l : Γ ⊢[PRAAx] pointProduct codeRows R codeRows (U*h) (fstT i) D (fstT v) (sndT i) x (sndT v))
    (r : Γ ⊢[PRAAx] pointProduct codeRows R codeRows (U*h) (fstT j) D (fstT w) (sndT j) x (sndT w))
    (f : Γ ⊢[PRAAx] pairEquivalent (.rows threeMarks) codeRows codeIndex E a (basisTraceGram E C h)
      C U h K (threeData p q N (U*h) h (blockMetric Q U h) J) i j z) :
    Γ ⊢[PRAAx] pairEquivalent (.rows threeMarks) codeRows codeIndex E a (basisTraceGram E C h)
      C U h K (threeData p q N (U*h) h (blockMetric Q U h) J) v w z := by
  have src := pair_same (Γ := Γ) codeRows codeIndex E C U h K i j z
  have dst := pair_same (Γ := Γ) codeRows codeIndex E C U h K v w z
  rw [codeIndex_at,codeIndex_at] at src dst
  have nt := same_point_isometric b.andE₂.andE₁.andE₁ (same_point_symm src.andE₁) fi
  exact equivalent_common_right hp hq hn b iq (valid_point nt) ix unit
    (point_product_same src.andE₁ dst.andE₁ l) (point_product_same src.andE₂ dst.andE₂ r) f

#print axioms point_product_same
#print axioms pair_right_equivalent

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
