import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedTransport

/-! # Transport with the same change of frame at every prime

Different pairs of points can have the same local changes even when
none of the points agree. The integral and row tests depend only on
those changes. The two pairs may use different support cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (fixesRows_congr subst_fixesRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameChange (L R : PTm 2) (m D B γ t u v w : PTm n) :=
  let s := fun a : PTm n => Syn.shift a
  let change := fun T F x y => changeAt T (var 0) (s m) (s F) (s γ) (s x) (s y)
  Fm.all (prime (var 0) ⟶ matEq (change R B v w) (change L D t u) (s m) (s m))

ipra_subst sameChange [subst_prime,subst_matEq,subst_changeAt]

variable {L R V : PTm 2} {m D B γ t u v w E a H U h z p : PTm n}

theorem same_change_at (e : Γ ⊢[PRAAx] sameChange L R m D B γ t u v w)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (changeAt R p m B γ v w) (changeAt L p m D γ t u) m m := by
  ipra_elim e at p with [hp] using [sameChange,subst_prime,subst_matEq,subst_changeAt]

theorem marked_change_data {w : PTm n} (e : Γ ⊢[PRAAx] z ≐ w)
    (f : Γ ⊢[PRAAx] markedSend L V E a H U h D w γ t u) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u := by
  ipra_rw [e] using [subst_markedSend]
  exact f

theorem marked_same_change (e : Γ ⊢[PRAAx] sameChange L R (U*h) D B γ t u v w)
    (f : Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u) :
    Γ ⊢[PRAAx] markedSend R V E a H U h B z γ v w := by
  refine .andI (.andI f.andE₁.andE₁ (.andI ?_ (principal_none _ _ _ _ _ _))) ?_
  · unfold integralThrough
    ipra_enter [_le,hp] with [e,f] using [subst_prime,subst_integralRect,subst_changeAt,
      subst_sameChange,subst_markedSend]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (same_change_at e hp) (change_integral f.andE₁.andE₂.andE₁ hp)
  unfold rowMarks
  ipra_enter [hi,hp] with [e,f] using [subst_prime,subst_inst2,subst_fixesRows,
    subst_changeAt,subst_sameChange,subst_markedSend]
  exact fixesRows_congr hp (matEq_symm (same_change_at e hp))
    (row_mark_at f.andE₂ hi hp)

#print axioms same_change_at
#print axioms marked_change_data
#print axioms marked_same_change

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
