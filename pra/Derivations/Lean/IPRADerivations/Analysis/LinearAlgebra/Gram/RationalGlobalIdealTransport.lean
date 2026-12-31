import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGlobalIdealRows

/-! # The transport relation specified just by the level generators

The prime divisors of the two scalar norms are needed to compute
the quotient. They can be omitted from the relation it computes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (sends subst_sends)
open RationalIntegralRepresentation (orderData subst_orderData)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def globalClass (L : PTm 2) (E a H U h d A C t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (sends L (s E) (s a) (s H) (s U) (s h) (s d) zero (var 0) (s t) (s u) ⋏
    globalRows L (s E) (s a) (s U) (s h) (s A) (s C) (s d) (var 0) (s t) (s u))

ipra_subst globalClass [subst_sends,subst_globalRows]

theorem global_class {L : PTm 2} {E a b H U h p q N A B C D d t u : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E a h b)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rc : Γ ⊢[PRAAx] inRegAlg E a h C) :
    Γ ⊢[PRAAx] Fm.iff (primeClass L E a H U h d p q N A C t u)
      (globalClass L E a H U h d A C t u) := by
  unfold primeClass globalClass
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [ord,hp,hq,hn,ab,cd,ra,rc] using
    [subst_orderData,subst_prime,subst_pair,subst_inRegAlg]
  exact .iffAnd (.iffRefl _) (global_rows ord hp hq hn ab cd ra rc)

#print axioms subst_globalClass
#print axioms global_class

end LeanProofs.IPRA.Analysis.RationalNormRows
