import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderRows

/-! # Transport classes with quotients in the represented algebra -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (sends subst_sends equivalentAt threeMarks isometricPoint subst_isometricPoint)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderClass (L : PTm 2) (E a H U h d p q N A C t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (sends L (s E) (s a) (s H) (s U) (s h) (s d) zero (var 0) (s t) (s u) ⋏
    orderRows L (s E) (s a) (s p) (s q) (s N) (s U) (s h) (s A) (s C) (s d) (var 0) (s t) (s u))

ipra_subst orderClass [subst_sends,subst_orderRows]

theorem order_class {L : PTm 2} {E a H U h p q N A B C D d t u : PTm n}
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (hu : Γ ⊢[PRAAx] le one U)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N)
    (rb : Γ ⊢[PRAAx] inRegAlg E a h B) (rd : Γ ⊢[PRAAx] inRegAlg E a h D)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h d t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h d u)
    (ltpq : Γ ⊢[PRAAx] lt p q) :
    Γ ⊢[PRAAx] Fm.iff (equivalentAt (.rows threeMarks) L E a H U h d (levelData p q N U h B D) t u)
      (orderClass L E a H U h d p q N A C t u) := by
  refine (factor_class L E a H U d t u hp hq ltpq hn ab cd).iffTrans ?_
  unfold factorClass orderClass
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [alg,hu,hp,hq,hn,ab,cd,rb,rd,l,r] using [subst_isCommRatAlg,subst_prime,
    subst_pair,subst_inRegAlg,subst_isometricPoint]
  apply Prf.iffI
  · ipra_enter [f] with [alg,hu,hp,hq,hn,ab,cd,rb,rd,l,r]
    exact .andI f.andE₁ ((order_rows alg hu hp hq hn ab cd rb rd l r f.andE₁).iffMp f.andE₂)
  · ipra_enter [f] with [alg,hu,hp,hq,hn,ab,cd,rb,rd,l,r]
    exact .andI f.andE₁ ((order_rows alg hu hp hq hn ab cd rb rd l r f.andE₁).iffMpr f.andE₂)

#print axioms subst_orderClass
#print axioms order_class

end LeanProofs.IPRA.Analysis.RationalNormRows
