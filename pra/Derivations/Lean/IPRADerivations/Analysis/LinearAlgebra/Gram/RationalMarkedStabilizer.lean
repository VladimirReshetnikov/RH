import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStabilizerNorm

/-! # Trivial stabilizers at a marked level

Apply the norm test to the actual matrix fixing the point. The pair of
full row tests forces divisibility at both primes of the norm. Extra
row or parabolic conditions at the target do not enter the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixValuation (fixesRows)
open RationalNormRows (pair subst_pair conjugatePair subst_conjugatePair levelData lastRows
  pair_primes full_factor subst_fullFactor two_full_quotient_at)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {E a C U h p q N A B F D d γ t : PTm n}

/-- Two full marks suffice, independently of any other level conditions. -/
theorem two_mark_stabilizer {K : PTm n} (basis : Γ ⊢[PRAAx] traceBasis E a C h)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (ab : Γ ⊢[PRAAx] pair A B h (p*q))
    (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (gap : Γ ⊢[PRAAx] lt (num 4*(U*h)) (p*q))
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (fixes : Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h d K γ t t)
    (mp : Γ ⊢[PRAAx] fixesRows p one (blockMetric B U h) (U*h) (changeAt L p (U*h) d γ t t) (U*h))
    (mq : Γ ⊢[PRAAx] fixesRows q one (blockMetric B U h) (U*h) (changeAt L q (U*h) d γ t t) (U*h)) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  refine fixed_of_displacement basis fixes.andE₁ gap ?_
  ipra_rcases pair_primes hp hq ltpq ab as ⟨pq,qp,rev⟩
  have rp := (full_factor U _ hp pq ab).iffMp mp
  have rq := (full_factor U _ hq qp rev).iffMp mq
  have hk := le_trans (Common.one_le_succ _) gap
  ipra_enter [hl] with [basis,hp,hq,ab,cg,hk,row,fixes,rp,rq] using
    [subst_prime,subst_traceBasis,subst_pair,subst_conjugatePair,subst_isometricPoint,
      subst_sends,subst_fullFactor,subst_changeAt,subst_basisTraceGram,subst_integral,
      subst_displacementRatio]
  have alg := basis.andE₂.andE₁.andE₁
  have loc := two_full_quotient_at hl hp hq ab alg cg.andE₂.andE₁ row row fixes rp rq
  exact integral_displacement hl hk basis ab cg (isometric_at hl alg row) loc.andE₁
    loc.andE₂.andE₁ loc.andE₂.andE₂

/-- Data at one level, before choosing the rank or the point. -/
def freeData (E a C h p q N A B F D R : PTm n) :=
  traceBasis E a C h ⋏ prime p ⋏ prime q ⋏ lt p q ⋏ prime N ⋏
    pair A B h (p*q) ⋏ pair F D h N ⋏ conjugatePair E a C h A B ⋏
    lt (num 4*(R*h)) (p*q)

ipra_subst freeData [subst_traceBasis,subst_prime,subst_pair,subst_conjugatePair]

/-- The same certified rank bound works at a level retaining just the full marks. -/
theorem two_mark_stabilizer_at {K R : PTm n}
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D R) (cap : Γ ⊢[PRAAx] le U R)
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (fixes : Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h d K γ t t)
    (mp : Γ ⊢[PRAAx] fixesRows p one (blockMetric B U h) (U*h) (changeAt L p (U*h) d γ t t) (U*h))
    (mq : Γ ⊢[PRAAx] fixesRows q one (blockMetric B U h) (U*h) (changeAt L q (U*h) d γ t t) (U*h)) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  unfold freeData at s
  ipra_rcases s as ⟨basis,hp,hq,ltpq,_,ab,_,cg,gap⟩
  exact two_mark_stabilizer basis hp hq ltpq ab cg
    (lt_of_le_of_lt (mul_le_mul_left _ (mul_le_mul_right h cap)) gap) row fixes mp mq

theorem stabilizer_at {R : PTm n}
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D R) (cap : Γ ⊢[PRAAx] le U R)
    (row : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (fixes : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (levelData p q N U h B D) γ t t) :
    Γ ⊢[PRAAx] matEq γ (identityMat (U*h)) (U*h) (U*h) := by
  have data := s
  unfold freeData at data
  ipra_rcases data as ⟨_,hp,hq,_,hn,_,_,_,_⟩
  have marks := (three_rows L (U*h) h (blockMetric B U h) (lastRows D U h) d γ t t hp hq hn).iffMp
    fixes.andE₂
  exact two_mark_stabilizer_at s cap row fixes.andE₁ marks.andE₁ marks.andE₂.andE₁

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
  have s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D U :=
    ipra_and [basis,hp,hq,ltpq,hn,ab,fd,cg,gap]
  exact stabilizer_at s (le_refl _) row fixes

#print axioms two_mark_stabilizer
#print axioms subst_freeData
#print axioms two_mark_stabilizer_at
#print axioms stabilizer_at
#print axioms marked_stabilizer

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
