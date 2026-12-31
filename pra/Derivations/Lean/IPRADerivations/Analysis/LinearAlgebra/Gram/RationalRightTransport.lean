import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonRightFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalThreeMarks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowConjugation

/-! # Common right multiplication at a marked level

A regular scalar repeated along the diagonal commutes with the
integral right factor. Its rows therefore remain fixed under the
conjugated change. At the last prime we ask that the right factor
be the identity, so the final array is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 61000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (reg_commute)
open RationalMatrixAlgebra
open RationalMatrixValuation (fixesRows fixesRows_congr fixesRows_conjugate)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric inRegAlg subst_basisTraceGram
  subst_blockMetric subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R T : PTm 2}
  {D K B t u x v w p q N E a C U h Q J γ : PTm n}

theorem integral_common_right
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (nt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (ix : Γ ⊢[PRAAx] integralPoint R E a C U h K x)
    (l : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B u x w)
    (f : Γ ⊢[PRAAx] integralThrough L (U*h) D γ t u (D+succ γ)) :
    Γ ⊢[PRAAx] integralThrough T (U*h) B γ v w (B+succ γ) := by
  unfold integralThrough
  ipra_enter [_low,hp] with [b,nt,ix,l,r,f] using [subst_prime,subst_traceBasis,subst_validPoint,
    subst_integralPoint,subst_pointProduct,subst_integralThrough,subst_integralRect,subst_changeAt]
  have a := integral_point_at hp b ix
  exact change_common_right_integral hp nt (valid_point (integral_point_isometric ix)) l r
    a.andE₂ (local_isometry_inv hp b a).andE₂ (change_integral f hp)

theorem fixes_common_right (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (nt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (ix : Γ ⊢[PRAAx] integralPoint R E a C U h K x)
    (l : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B u x w)
    (f : Γ ⊢[PRAAx] fixesRows p one (blockMetric Q U h) (U*h) (changeAt L p (U*h) D γ t u) (U*h)) :
    Γ ⊢[PRAAx] fixesRows p one (blockMetric Q U h) (U*h) (changeAt T p (U*h) B γ v w) (U*h) := by
  have a := integral_point_at hp b ix
  have nx := valid_point (integral_point_isometric ix)
  refine fixesRows_congr hp (matEq_symm (change_common_right γ hp nt nx l r)) ?_
  exact fixesRows_conjugate hp (valid_at hp nx) a.andE₂ (local_isometry_inv hp b a).andE₂
    (reg_commute b.andE₂.andE₁.andE₁ iq a.andE₁.andE₁.andE₁) f

theorem marked_common_right
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (nt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (ix : Γ ⊢[PRAAx] integralPoint R E a C U h K x)
    (unit : Γ ⊢[PRAAx] matEq (point R N K (U*h) x) (identityMat (U*h)) (U*h) (U*h))
    (l : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B u x w)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h D
      (threeData p q N (U*h) h (blockMetric Q U h) J) γ t u) :
    Γ ⊢[PRAAx] markedSend T threeMarks E a (basisTraceGram E C h) U h B
      (threeData p q N (U*h) h (blockMetric Q U h) J) γ v w := by
  have rows := (three_rows L (U*h) h (blockMetric Q U h) J D γ t u hp hq hn).iffMp f.andE₂
  refine .andI (.andI f.andE₁.andE₁ (.andI
    (integral_common_right b nt ix l r f.andE₁.andE₂.andE₁) (principal_none _ _ _ _ _ _))) ?_
  refine (three_rows T (U*h) h (blockMetric Q U h) J B γ v w hp hq hn).iffMpr ?_
  exact .andI (fixes_common_right hp b iq nt ix l r rows.andE₁) (.andI
    (fixes_common_right hq b iq nt ix l r rows.andE₂.andE₁)
    (fixesRows_congr hn (matEq_symm (change_common_right_id γ hn nt l r unit)) rows.andE₂.andE₂))

theorem equivalent_common_right
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (nt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (ix : Γ ⊢[PRAAx] integralPoint R E a C U h K x)
    (unit : Γ ⊢[PRAAx] matEq (point R N K (U*h) x) (identityMat (U*h)) (U*h) (U*h))
    (l : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B t x v)
    (r : Γ ⊢[PRAAx] pointProduct L R T (U*h) D K B u x w)
    (f : Γ ⊢[PRAAx] equivalentAt (.rows threeMarks) L E a (basisTraceGram E C h) U h D
      (threeData p q N (U*h) h (blockMetric Q U h) J) t u) :
    Γ ⊢[PRAAx] equivalentAt (.rows threeMarks) T E a (basisTraceGram E C h) U h B
      (threeData p q N (U*h) h (blockMetric Q U h) J) v w := by
  unfold equivalentAt at f
  ipra_obtain δ := f with [hp,hq,hn,b,iq,nt,ix,unit,l,r] using [subst_prime,subst_traceBasis,
    subst_inRegAlg,subst_validPoint,subst_integralPoint,subst_pointProduct,subst_matEq,
    subst_point,subst_identityMat,subst_equivalentAt,subst_accepts,subst_basisTraceGram,
    subst_threeData,subst_blockMetric]
  exact equivalent_of_accepts (marked_common_right hp hq hn b iq nt ix unit l r δ)

#print axioms integral_common_right
#print axioms fixes_common_right
#print axioms marked_common_right
#print axioms equivalent_common_right

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
