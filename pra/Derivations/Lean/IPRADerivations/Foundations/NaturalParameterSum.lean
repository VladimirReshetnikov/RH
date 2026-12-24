import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.Header
import IPRADerivations.Core.SubstCommand

/-! # Natural finite sums with five parameters

The first variable is the running index. The remaining five form a
right-nested tuple. The step law reads each summand by substitution
in the original six-variable term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalParameterSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (a b c d e : PTm n) := pairT a (pairT b (pairT c (pairT d e)))

ipra_subst data [subst_pairT]

def pack (f : PTm 6) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) f

theorem read (f : PTm 6) (a b c d e j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack f) j (data a b c d e) ≐ Syn.subst ![j,a,b,c,d,e] f :=
  subst_pairVector_eq (k := 4) f j ![a,b,c,d,e]

def sum (f : PTm 6) (a b c d e j : PTm n) :=
  ap2 (sumF (pack f)) j (data a b c d e)

ipra_subst sum [subst_ap2, subst_data]

theorem initial (f : PTm 6) (a b c d e : PTm n) :
    Γ ⊢[PRAAx] sum f a b c d e zero ≐ zero :=
  sum_zero (pack f) (data a b c d e)

theorem step (f : PTm 6) (a b c d e j : PTm n) :
    Γ ⊢[PRAAx] sum f a b c d e (succ j) ≐ sum f a b c d e j + Syn.subst ![j,a,b,c,d,e] f :=
  (sum_succ' (pack f) j (data a b c d e)).eqTrans
    (congrAdd (.eqRefl _) (read f a b c d e j))

#print axioms subst_data
#print axioms read
#print axioms subst_sum
#print axioms initial
#print axioms step

end LeanProofs.IPRA.Foundations.NaturalParameterSum
