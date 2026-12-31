import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularChange

/-! # The regular quotient at every prime of a marked transport

The two full marks at p and q suffice to divide the difference from the
identity by the first norm factor in every local frame. A third mark
can be dropped, even if it lies over one of these primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_id isBlockAlgMat_matKron
  isBlockAlgMat_matMul isBlockAlgMat_scale isBlockAlgMat_sub)
open RationalDoubleCoset (changeAt subst_changeAt isometricPoint sends change_regular change_integral
  markedSend threeMarks)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub integralRect_matSub)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {E a H U h l p q N A B C D d γ t u : PTm n}

theorem two_full_factor_at_divisor (hl : Γ ⊢[PRAAx] prime l)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (rp : Γ ⊢[PRAAx] fullFactor p A U h (changeAt L p (U*h) d γ t u))
    (rq : Γ ⊢[PRAAx] fullFactor q A U h (changeAt L q (U*h) d γ t u)) :
    Γ ⊢[PRAAx] dvd l (p*q) ⟶ fullFactor l A U h (changeAt L l (U*h) d γ t u) := by
  ipra_enter [dv] with [hl,hp,hq,rp,rq]
  ipra_cases euclid_lemma_at hl dv as [dp,dq] with [hl,hp,hq,rp,rq]
  · ipra_rw [prime_eq_of_dvd hp hl.andE₁ dp] using [subst_fullFactor,subst_changeAt]
    exact rp
  ipra_rw [prime_eq_of_dvd hq hl.andE₁ dq] using [subst_fullFactor,subst_changeAt]
  exact rq

theorem full_factor_at_divisor (hl : Γ ⊢[PRAAx] prime l)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (rows : Γ ⊢[PRAAx] factorRows L p q N U h A C d γ t u) :
    Γ ⊢[PRAAx] dvd l (p*q) ⟶ fullFactor l A U h (changeAt L l (U*h) d γ t u) :=
  two_full_factor_at_divisor hl hp hq rows.andE₁ rows.andE₂.andE₁

def fullQuotient (B U h k Z : PTm n) :=
  let m := U*h
  factorSolution k (blockMetric B U h) (matSub Z (identityMat m) m m) m m

theorem two_full_quotient_at {K : PTm n} (hl : Γ ⊢[PRAAx] prime l)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q))
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (left : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (right : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (f : Γ ⊢[PRAAx] sends L E a H U h d K γ t u)
    (rp : Γ ⊢[PRAAx] fullFactor p A U h (changeAt L p (U*h) d γ t u))
    (rq : Γ ⊢[PRAAx] fullFactor q A U h (changeAt L q (U*h) d γ t u)) :
    let m := U*h
    let Z := changeAt L l m d γ t u
    let W := fullQuotient B U h (p*q) Z
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h W ⋏ integralRect l W m m ⋏
      matEq (matSub Z (identityMat m) m m) (matMul (blockMetric A U h) W m m m) m m := by
  intro m Z W
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two hq.andE₁)
  have rep := repeat_pair U ab
  have reg := isBlockAlgMat_sub (change_regular hl alg left right f)
    (isBlockAlgMat_id E a U h alg.andE₁)
  have iy := integralRect_matSub hl (change_integral f.andE₂.andE₁ hl) (integralRect_identityMat _ _ hl)
  have inc := two_full_factor_at_divisor hl hp hq rp rq
  refine .andI ?_ (.andI (factor_solution_integral hl pos rep iy inc)
    (factor_solution _ _ pos rep.andE₂.andE₂.andE₁))
  exact isBlockAlgMat_matMul alg.andE₁ (isBlockAlgMat_scale _
    (isBlockAlgMat_matKron (identityMat U) B E a U U h rb)) reg

theorem full_quotient_at (hl : Γ ⊢[PRAAx] prime l)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q))
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (left : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (right : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (f : Γ ⊢[PRAAx] sends L E a H U h d zero γ t u)
    (rows : Γ ⊢[PRAAx] factorRows L p q N U h A C d γ t u) :
    let m := U*h
    let Z := changeAt L l m d γ t u
    let W := fullQuotient B U h (p*q) Z
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h W ⋏ integralRect l W m m ⋏
      matEq (matSub Z (identityMat m) m m) (matMul (blockMetric A U h) W m m m) m m :=
  two_full_quotient_at hl hp hq ab alg rb left right f rows.andE₁ rows.andE₂.andE₁

theorem marked_quotient_at (hl : Γ ⊢[PRAAx] prime l)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (left : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (right : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a H U h d (levelData p q N U h B D) γ t u) :
    let m := U*h
    let Z := changeAt L l m d γ t u
    let W := fullQuotient B U h (p*q) Z
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h W ⋏ integralRect l W m m ⋏
      matEq (matSub Z (identityMat m) m m) (matMul (blockMetric A U h) W m m m) m m :=
  full_quotient_at hl hp hq ab alg rb left right f.andE₁
    ((factor_rows L U d γ t u hp hq ltpq hn ab cd).iffMp f.andE₂)

#print axioms two_full_factor_at_divisor
#print axioms full_factor_at_divisor
#print axioms two_full_quotient_at
#print axioms full_quotient_at
#print axioms marked_quotient_at

end LeanProofs.IPRA.Analysis.RationalNormRows
