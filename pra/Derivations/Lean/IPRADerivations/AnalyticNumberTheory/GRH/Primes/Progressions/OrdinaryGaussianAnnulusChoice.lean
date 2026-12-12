import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianAnnulusCount

/-! The bounded search for the first free annulus depends on the
gap numerators, common denominator and the inverse radius sequence.
There is no dependence on a lower bound for the separation of gaps. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteAvoidance
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A j N p i : PTm n}

variable (d R : PTm 2)

def choose (N A x y : PTm n) := good (bad d R) (succ N) N (data A x y)

def outside (u A v w : PTm n) := le A (u*v*v) ⋎ lt (u*w*w) A

def clear (N j A x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ outside (inst2 d (var 0) (Syn.shift x)) (Syn.shift A)
    (inst2 R (Syn.shift j) (Syn.shift y)) (inst2 R (succ (Syn.shift j)) (Syn.shift y)))

ipra_subst choose [good,LeanProofs.IPRA.Foundations.BoundedReflection.wit,subst_data]
ipra_subst outside
ipra_subst clear [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_up_shift',Syn.up,subst_outside]

theorem detect (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.BoundedReflection.exB (gB (bad d R))
      (succ N) (pairT N (data A x y)) ≐ one := by
  refine exists_good (bad d R) (L := one) ?_ (lt_congr (Common.mul_one_right _).eqSymm
    (.eqRefl _) (le_refl _))
  ipra_enter [hi] with [h] using [subst_increasing,subst_data]
  exact once d R _ _ _ _ _ h

theorem choice (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y) :
    let j := choose d R N A x y
    Γ ⊢[PRAAx] lt j (succ N) ⋏ clear d R N j A x y := by
  intro j
  have e := detect d R N A x y h
  refine .andI (good_lt _ e) ?_
  unfold j
  ipra_enter [hi] with [h] using [subst_increasing,subst_outside,subst_choose]
  have u := detect d R _ (Syn.shift A) (Syn.shift x) _ h
  exact split ((bad_at d R _ _ _ _ _).eqSymm.eqTrans (good_at _ u hi))

#print axioms choice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus
