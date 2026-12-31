import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizerNorm

/-! # Trivial stabilizers at a marked level

Apply the norm test to the actual matrix fixing the point. The pair of
full row tests forces divisibility at both primes of the norm. There is
no coprimality condition on the prime for the last block of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra (matEq identityMat)
open RationalNormRows (pair subst_pair conjugatePair subst_conjugatePair levelData subst_levelData
  marked_quotient_at)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {E a C U h p q N A B F D d γ t : PTm n}

theorem marked_stabilizer (basis : Γ ⊢[PRAAx] traceBasis E a C h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (fd : Γ ⊢[PRAAx] pair F D h N)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (gap : Γ ⊢[PRAAx] lt (num 4*(U*h)) (p*q))
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (fixes : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (levelData p q N U h B D) γ t t) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  refine fixed_of_displacement basis fixes.andE₁.andE₁ gap ?_
  have hk := le_trans (Common.one_le_succ _) gap
  ipra_enter [hl] with [basis,hp,hq,ltpq,hn,ab,fd,cg,hk,row,fixes] using
    [subst_prime,subst_traceBasis,subst_pair,subst_conjugatePair,subst_isometricPoint,
      subst_markedSend,subst_levelData,subst_basisTraceGram,subst_integral,subst_displacementRatio]
  have alg := basis.andE₂.andE₁.andE₁
  have loc := marked_quotient_at hl hp hq ltpq hn ab fd alg cg.andE₂.andE₁ row row fixes
  exact integral_displacement hl hk basis ab cg (isometric_at hl alg row) loc.andE₁
    loc.andE₂.andE₁ loc.andE₂.andE₂

/-- Data at one level, before choosing the rank or the point. -/
def freeData (E a C h p q N A B F D R : PTm n) :=
  traceBasis E a C h ⋏ prime p ⋏ prime q ⋏ lt p q ⋏ prime N ⋏
    pair A B h (p*q) ⋏ pair F D h N ⋏ conjugatePair E a C h A B ⋏
    lt (num 4*(R*h)) (p*q)

ipra_subst freeData [subst_traceBasis,subst_prime,subst_pair,subst_conjugatePair]

theorem stabilizer_at {R : PTm n}
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D R) (cap : Γ ⊢[PRAAx] le U R)
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (fixes : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (levelData p q N U h B D) γ t t) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  unfold freeData at s
  ipra_rcases s as ⟨basis,hp,hq,ltpq,hn,ab,fd,cg,gap⟩
  exact marked_stabilizer basis hp hq ltpq hn ab fd cg
    (lt_of_le_of_lt (mul_le_mul_left _ (mul_le_mul_right h cap)) gap) row fixes

#print axioms marked_stabilizer
#print axioms subst_freeData
#print axioms stabilizer_at

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
