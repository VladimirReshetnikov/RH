import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeRows

/-! # Transport classes defined by reductions at prime ideals -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (sends subst_sends equivalentAt threeMarks isometricPoint subst_isometricPoint)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalMatrixValuation (reducedAt subst_reducedAt)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeClass (L : PTm 2) (E a H U h d p q N A C t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (sends L (s E) (s a) (s H) (s U) (s h) (s d) zero (var 0) (s t) (s u) ⋏
    primeRows L (s E) (s a) (s p) (s q) (s N) (s U) (s h) (s A) (s C) (s d) (var 0) (s t) (s u))

ipra_subst primeClass [subst_sends,subst_primeRows]

theorem prime_class {L : PTm 2} {E a b H U h p q N A B C D d t u : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a h b) (hu : Γ ⊢[PRAAx] le one U)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ltpq : Γ ⊢[PRAAx] lt p q)
    (rp : Γ ⊢[PRAAx] reducedAt p E h) (rq : Γ ⊢[PRAAx] reducedAt q E h)
    (rn : Γ ⊢[PRAAx] reducedAt N E h)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (rc : Γ ⊢[PRAAx] inRegAlg E a h C) (rd : Γ ⊢[PRAAx] inRegAlg E a h D)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h d u) :
    Γ ⊢[PRAAx] Fm.iff (equivalentAt (.rows threeMarks) L E a H U h d (levelData p q N U h B D) t u)
      (primeClass L E a H U h d p q N A C t u) := by
  refine (factor_class L E a H U d t u hp hq ltpq hn ab cd).iffTrans ?_
  unfold factorClass primeClass
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [ord,hu,hp,hq,hn,ltpq,rp,rq,rn,ab,cd,ra,rb,rc,rd,l,r] using
    [subst_orderData,subst_prime,subst_reducedAt,subst_pair,subst_inRegAlg,subst_isometricPoint]
  exact .iffAndUnder (prime_rows ord.wk hu.wk hp.wk hq.wk hn.wk ltpq.wk rp.wk rq.wk rn.wk
    ab.wk cd.wk ra.wk rb.wk rc.wk rd.wk l.wk r.wk .hyp0)

#print axioms subst_primeClass
#print axioms prime_class

end LeanProofs.IPRA.Analysis.RationalNormRows
