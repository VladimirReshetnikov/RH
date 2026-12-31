import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportEquivalence

/-! # Transport classes defined by divisibility

The relation refers only to the chosen generators A and C. The
complementary factors B and D are used to compute its row tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDoubleCoset (sends subst_sends equivalentAt threeMarks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorClass (L : PTm 2) (E a H U h d p q N A C t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (sends L (s E) (s a) (s H) (s U) (s h) (s d) zero (var 0) (s t) (s u) ⋏
    factorRows L (s p) (s q) (s N) (s U) (s h) (s A) (s C) (s d) (var 0) (s t) (s u))

ipra_subst factorClass [subst_sends,subst_factorRows]

theorem factor_class {p q N A B C D h : PTm n} (L : PTm 2) (E a H U d t u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N) :
    Γ ⊢[PRAAx] Fm.iff (equivalentAt (.rows threeMarks) L E a H U h d (levelData p q N U h B D) t u)
      (factorClass L E a H U h d p q N A C t u) := by
  unfold equivalentAt factorClass
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [hp,hq,ltpq,hn,ab,cd] using [subst_levelData,subst_prime,subst_pair]
  exact .iffAnd (.iffRefl _) (factor_rows L _ _ _ _ _ hp hq ltpq hn ab cd)

#print axioms subst_factorClass
#print axioms factor_class

end LeanProofs.IPRA.Analysis.RationalNormRows
