import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalThreeMarks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderStabilizer

/-! # Transporting three row marks after adjoining identity blocks

The two repeated row arrays extend with the rank. If the change at
the third prime is the identity, it remains the identity after the
extension, so the third array can be chosen anew. The point codes use
the original support cutoff throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat integralRect_blockDiagMat)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixValuation (fixesRows_border fixesRows_congr fixesRows_id)
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
  {m D t u p q N E a H U h Q J : PTm n}

theorem integral_border_at_cutoff (r B : PTm n)
    (vt : Γ ⊢[PRAAx] validPoint L m D t)
    (f : Γ ⊢[PRAAx] integralThrough L m D (identityMat m) t u (D+succ (identityMat m))) :
    Γ ⊢[PRAAx] integralThrough codeRows (m+r) D (identityMat (m+r))
      (sndT (borderCode L m r D t)) (sndT (borderCode L m r D u)) B := by
  unfold integralThrough
  ipra_enter [_le,hp] with [vt,f] using [subst_prime,subst_integralRect,subst_changeAt,
    subst_identityMat,subst_validPoint,subst_integralThrough,subst_sndT,subst_borderCode]
  ipra_scope _ _ _ shifting [r,u]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (change_border_at_cutoff r' u' hp vt)
    (integralRect_blockDiagMat _ _ _ _ _ hp (change_integral f hp) (integralRect_identityMat _ _ hp))

theorem change_border_rank (V u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t) :
    Γ ⊢[PRAAx] matEq (changeAt codeRows p ((U+V)*h) D (identityMat ((U+V)*h))
      (sndT (borderCode L (U*h) (V*h) D t)) (sndT (borderCode L (U*h) (V*h) D u)))
      (blockDiagMat (changeAt L p (U*h) D (identityMat (U*h)) t u) (identityMat (V*h))
        (U*h) (V*h)) ((U+V)*h) ((U+V)*h) := by
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_changeAt,subst_identityMat]
  exact change_border_at_cutoff (V*h) u hp vt

theorem change_border_identity (V : PTm n)
    (hn : Γ ⊢[PRAAx] prime N) (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (fn : Γ ⊢[PRAAx] matEq (changeAt L N (U*h) D (identityMat (U*h)) t u)
      (identityMat (U*h)) (U*h) (U*h)) :
    Γ ⊢[PRAAx] matEq (changeAt codeRows N ((U+V)*h) D (identityMat ((U+V)*h))
      (sndT (borderCode L (U*h) (V*h) D t)) (sndT (borderCode L (U*h) (V*h) D u)))
      (identityMat ((U+V)*h)) ((U+V)*h) ((U+V)*h) := by
  refine matEq_trans (change_border_rank V u hn vt) ?_
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_identityMat]
  exact matEq_trans (matEq_blockDiagMat fn (matEq_refl _ _ _))
    (matEq_symm (matEq_identityMat_blockDiag (U*h) (V*h)))

theorem marked_border_at_cutoff (V J' : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a H U h D
      (threeData p q N (U*h) h (blockMetric Q U h) J) (identityMat (U*h)) t u)
    (fn : Γ ⊢[PRAAx] matEq (changeAt L N (U*h) D (identityMat (U*h)) t u)
      (identityMat (U*h)) (U*h) (U*h)) :
    Γ ⊢[PRAAx] markedSend codeRows threeMarks E a H (U+V) h D
      (threeData p q N ((U+V)*h) h (blockMetric Q (U+V) h) J') (identityMat ((U+V)*h))
      (sndT (borderCode L (U*h) (V*h) D t)) (sndT (borderCode L (U*h) (V*h) D u)) := by
  refine .andI (.andI (identity_isometry H (U+V) alg) (.andI ?_ (principal_none _ _ _ _ _ _))) ?_
  · have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
    ipra_rw [dim] using [subst_integralThrough,subst_identityMat]
    exact integral_border_at_cutoff (V*h) _ vt f.andE₁.andE₂.andE₁
  have rows := (three_rows L (U*h) h (blockMetric Q U h) J D (identityMat (U*h)) t u
    hp hq hn).iffMp f.andE₂
  refine (three_rows codeRows _ h (blockMetric Q (U+V) h) J' D _ _ _ hp hq hn).iffMpr ?_
  exact .andI (fixesRows_congr hp (matEq_symm (change_border_rank V u hp vt))
    (fixesRows_border V hp rows.andE₁)) (.andI
    (fixesRows_congr hq (matEq_symm (change_border_rank V u hq vt))
      (fixesRows_border V hq rows.andE₂.andE₁))
    (fixesRows_congr hn (matEq_symm (change_border_identity V hn vt fn))
      (fixesRows_id one J' h _ hn)))

#print axioms integral_border_at_cutoff
#print axioms change_border_rank
#print axioms change_border_identity
#print axioms marked_border_at_cutoff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
