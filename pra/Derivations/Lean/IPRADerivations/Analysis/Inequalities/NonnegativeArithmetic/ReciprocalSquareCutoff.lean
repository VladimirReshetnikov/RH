import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalSquareProduct

/-! # A cutoff for the factors (p+1)/p

Before the cutoff the full product telescopes. From the cutoff on,
the numerator and denominator grow by the same factor. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.ReciprocalSquareProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeBase : PTm 2 := succ (succ (var 0))
def extra : PTm 2 := primeBase + eqb (monus (succ (var 0)) (var 1)) zero

theorem primeBase_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 primeBase i x ≐ succ (succ i) := by
  simp only [inst2,primeBase,PTm.subst_succ,Syn.subst_var]
  exact .eqRefl _

private theorem extra_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 extra i x ≐ succ (succ i) + eqb (monus (succ i) x) zero := by
  simp only [inst2,extra,primeBase,PTm.subst_add,subst_eqb,PTm.subst_monus,PTm.subst_succ,
    PTm.subst_zero,Syn.subst_var]
  exact .eqRefl _

theorem extra_ge (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 primeBase i x) (inst2 extra i x) :=
  le_congr (primeBase_at i x).eqSymm (extra_at i x).eqSymm (le_add_right _ _)

theorem extra_small {i x : PTm n} (hi : Γ ⊢[PRAAx] lt i x) :
    Γ ⊢[PRAAx] inst2 extra i x ≐ succ (succ (succ i)) :=
  (extra_at i x).eqTrans ((congrAdd (.eqRefl _) (eqb_of_eq hi)).eqTrans (succ_eq_add_one _).eqSymm)

theorem extra_large {i x : PTm n} (hi : Γ ⊢[PRAAx] le x i) :
    Γ ⊢[PRAAx] inst2 extra i x ≐ succ (succ i) := by
  have ne : Γ ⊢[PRAAx] neg (monus (succ i) x ≐ zero) := .impI (le_lt_absurd _ hi.wk Prf.hyp0)
  exact (extra_at i x).eqTrans ((congrAdd (.eqRefl _) (eqb_of_ne ne)).eqTrans (add_zero _))

private theorem full (N x : PTm n) :
    Γ ⊢[PRAAx] le (two * ap2 (prodF extra) N x)
      (succ (succ N) * ap2 (prodF primeBase) N x) := by
  ipra_induct N
  · ipra_rw* [prod_zero]
    ipra_le!
  · ipra_step [ih]
    ipra_rw* [prod_succ']
    ipra_rw [extra_at,primeBase_at (var 0) (Syn.shift x)]
    refine le_congr (mul_assoc _ _ _) ?_ (Common.mul_le_mul ih
      (add_le_add_left _ (Common.eqb_le_one _ _)))
    ipra_lc

theorem extra_bound (N x : PTm n) :
    Γ ⊢[PRAAx] le (two * ap2 (prodF extra) N x)
      (succ (succ x) * ap2 (prodF primeBase) N x) := by
  ipra_induct N
  · ipra_rw* [prod_zero]
    ipra_le!
  · ipra_step [ih]
    ipra_cases (lt_or_le (var 0) (Syn.shift x)) as [early,late] with [ih]
    · refine le_trans (full _ _) (mul_le_mul_right _ ?_)
      exact Order.succ_le_succ (Order.succ_le_succ early)
    · ipra_rw* [prod_succ']
      ipra_rw [extra_large late,primeBase_at (var 0) (Syn.shift x)]
      exact le_congr (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_le_mul_right _ ih)

#print axioms primeBase_at
#print axioms extra_ge
#print axioms extra_small
#print axioms extra_large
#print axioms extra_bound

end LeanProofs.IPRA.Analysis.ReciprocalSquareProduct
