import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeSupport

/-! # Testing a level at all primes

The two generators alone specify the ideal conditions. The norm
identities reduce these tests to the three designated rational
primes, even when the second generator lies over one of the first
two primes. -/

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (changeAt subst_changeAt)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (idealEntries subst_idealEntries)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localRows (L : PTm 2) (E a U h A C d γ t u l : PTm n) :=
  let m := U*h
  let z := changeAt L l m d γ t u
  let R := lastBlock U h
  idealEntries l E a h A (matSub z (identityMat m) m m) U U ⋏
    idealEntries l E a h C (matSub (matMul R z h m m) R h m) one U

def globalRows (L : PTm 2) (E a U h A C d γ t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.all (prime (var 0) ⟶
    localRows L (s E) (s a) (s U) (s h) (s A) (s C) (s d) (s γ) (s t) (s u) (var 0))

ipra_subst localRows [subst_idealEntries,subst_changeAt,subst_identityMat,subst_matSub,
  subst_matMul,subst_lastBlock]
ipra_subst globalRows [subst_prime,subst_localRows]

variable {L : PTm 2} {E a U h A C d γ t u l : PTm n}

theorem globalRows_at (r : Γ ⊢[PRAAx] globalRows L E a U h A C d γ t u)
    (hl : Γ ⊢[PRAAx] prime l) :
    Γ ⊢[PRAAx] localRows L E a U h A C d γ t u l := by
  ipra_elim r at l with [hl] using [globalRows,subst_prime,subst_localRows]

theorem global_rows {p q N b B D : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a h b)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rc : Γ ⊢[PRAAx] inRegAlg E a h C) :
    Γ ⊢[PRAAx] Fm.iff (primeRows L E a p q N U h A C d γ t u)
      (globalRows L E a U h A C d γ t u) := by
  refine .iffI ?_ ?_
  · ipra_enter [r] with [ord,hp,hq,hn,ab,cd,ra,rc]
    unfold globalRows
    ipra_enter [hl] with [ord,hp,hq,hn,ab,cd,ra,rc,r] using [subst_orderData,subst_prime,
      subst_pair,subst_inRegAlg,subst_primeRows,subst_localRows]
    unfold primeRows at r
    dsimp only at r
    ipra_rcases r as ⟨rp,rq,rn⟩
    unfold localRows
    dsimp only
    refine .andI (idealEntries_of_support hl ord ab ra ?_) (idealEntries_of_support hl ord cd rc ?_)
    · ipra_enter [dv] with [hl,hp,hq,rp,rq]
      ipra_cases euclid_lemma_at hl dv as [dp,dq] with [hl,hp,hq,rp,rq]
      · ipra_rw [prime_eq_of_dvd hp hl.andE₁ dp] using [subst_idealEntries,subst_matSub,subst_changeAt]
        exact rp
      · ipra_rw [prime_eq_of_dvd hq hl.andE₁ dq] using [subst_idealEntries,subst_matSub,subst_changeAt]
        exact rq
    · ipra_enter [dv] with [hl,hn,rn]
      ipra_rw [prime_eq_of_dvd hn hl.andE₁ dv] using
        [subst_idealEntries,subst_matSub,subst_matMul,subst_changeAt]
      exact rn
  · ipra_enter [r] with [hp,hq,hn]
    exact .andI (globalRows_at r hp).andE₁
      (.andI (globalRows_at r hq).andE₁ (globalRows_at r hn).andE₂)

#print axioms subst_localRows
#print axioms subst_globalRows
#print axioms globalRows_at
#print axioms global_rows

end LeanProofs.IPRA.Analysis.RationalNormRows
