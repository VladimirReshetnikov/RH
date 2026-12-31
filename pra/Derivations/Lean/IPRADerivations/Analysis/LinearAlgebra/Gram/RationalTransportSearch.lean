import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportBox
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelTests
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Deciding level equivalence by a finite search

The search stops at the least successful matrix word and returns
the word count on failure. A hit supplies an explicit rational
isometry. Completeness uses the trace bound and the denominators
of the two points. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def test (F : TransportLevel) (L : PTm 2) : BFm 11 :=
  let g := proposed L (var 4) (var 5) (var 6) (var 8) (var 9) (var 10) (var 0)
  acceptsB F L (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) g (var 9) (var 10)

def findWord (F : TransportLevel) (L : PTm 2) (E a H U h D K w t u : PTm n) :=
  leastAt (test F L) (trials L U h D w t u) ![E,a,H,U,h,D,K,w,t,u]

theorem subst_findWord {m : ℕ} (σ : Fin n → PTm m) (F : TransportLevel) (L : PTm 2) (E a H U h D K w t u : PTm n) :
    Syn.subst σ (findWord F L E a H U h D K w t u) =
      findWord F L (Syn.subst σ E) (Syn.subst σ a) (Syn.subst σ H) (Syn.subst σ U)
        (Syn.subst σ h) (Syn.subst σ D) (Syn.subst σ K) (Syn.subst σ w) (Syn.subst σ t) (Syn.subst σ u) := by
  simp only [findWord,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_trials]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem test_at (F : TransportLevel) (L : PTm 2) (E a H U h D K w t u j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff ((formula (test F L)).subst (Fin.cons j ![E,a,H,U,h,D,K,w,t,u]))
      (accepts F L E a H U h D K (proposed L U h D w t u j) t u) := by
  let g : PTm 11 := proposed L (var 4) (var 5) (var 6) (var 8) (var 9) (var 10) (var 0)
  have e := inst (Γ := Γ) (formula_acceptsB F L (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) g (var 9) (var 10)) (Fin.cons j ![E,a,H,U,h,D,K,w,t,u])
  simp only [Fm.iff,Fm.subst_and,Fm.subst_imp,subst_accepts,g,subst_proposed] at e
  exact e

def witness (F : TransportLevel) (L : PTm 2) (E a H U h D K w t u : PTm n) :=
  proposed L U h D w t u (findWord F L E a H U h D K w t u)

def miss (F : TransportLevel) (L : PTm 2) (E a H U h D K w t u : PTm n) :=
  monus (succ (findWord F L E a H U h D K w t u)) (trials L U h D w t u)

ipra_subst witness [subst_proposed,subst_findWord]
ipra_subst miss [subst_findWord,subst_trials]

variable {F : TransportLevel} {L : PTm 2} {E a H U h D K w t u γ : PTm n}

theorem witness_spec (hit : Γ ⊢[PRAAx] miss F L E a H U h D K w t u ≐ zero) :
    Γ ⊢[PRAAx] accepts F L E a H U h D K (witness F L E a H U h D K w t u) t u :=
  (test_at F L E a H U h D K w t u _).iffMp
    (leastAt_hit (test F L) (trials L U h D w t u) ![E,a,H,U,h,D,K,w,t,u] hit)

theorem hit_of_accepts
    (metric : Γ ⊢[PRAAx] unitDual H h) (tr : Γ ⊢[PRAAx] matTrace H h ≐ natCode w)
    (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t) (vu : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (f : Γ ⊢[PRAAx] accepts F L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] miss F L E a H U h D K w t u ≐ zero := by
  have atWord := trial_of_accepts metric tr vt vu f
  have ok := (test_at F L E a H U h D K w t u _).iffMpr atWord.andE₂
  exact lt_of_le_of_lt (leastAt_le (test F L) (trials L U h D w t u) ![E,a,H,U,h,D,K,w,t,u] ok)
    atWord.andE₁

theorem test_iff (F : TransportLevel) (E a K : PTm n)
    (metric : Γ ⊢[PRAAx] unitDual H h) (tr : Γ ⊢[PRAAx] matTrace H h ≐ natCode w)
    (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t) (vu : Γ ⊢[PRAAx] validPoint L (U*h) D u) :
    Γ ⊢[PRAAx] Fm.iff (miss F L E a H U h D K w t u ≐ zero)
      (equivalentAt F L E a H U h D K t u) := by
  refine .iffI (.impI (equivalent_of_accepts (witness_spec .hyp0))) ?_
  ipra_enter [p] with [metric,tr,vt,vu]
  unfold equivalentAt at p
  ipra_obtain f := p with [metric,tr,vt,vu] using [subst_accepts,subst_unitDual,subst_matTrace,
    subst_natCode,subst_validPoint,subst_miss]
  exact hit_of_accepts metric tr vt vu f

#print axioms subst_findWord
#print axioms witness_spec
#print axioms hit_of_accepts
#print axioms test_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
