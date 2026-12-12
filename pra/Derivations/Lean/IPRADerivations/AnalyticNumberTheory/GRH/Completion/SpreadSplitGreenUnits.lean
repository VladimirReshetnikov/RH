import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenLevel

/-! Count units of a monic polynomial quotient by searching
for multiplicative inverses. The modulus need not be irreducible.
The identity gives a positive count for every positive degree. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit ex_intro ex_elim ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel sel_spec)
open SpreadSingular (size subst_size partition)
open WordField.Annihilator (unit_lt act_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseTest : PTm 2 :=
  let z := fstT (var 1)
  eqb (WordField.mul (fstT z) (fstT (sndT z)) (sndT (sndT z))
    (sndT (var 1)) (var 0)) one

def hasInverse : PTm 2 :=
  exB inverseTest (pw (fstT (var 1)) (fstT (sndT (var 1)))) (pairT (var 1) (var 0))

def parameters (p N H : PTm n) := pairT p (pairT N H)

def units (p N H : PTm n) := size hasInverse (pw p N) (parameters p N H)
ipra_subst parameters
ipra_subst units

theorem test_at (p N H a b : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseTest b (pairT (parameters p N H) a) ≐
      eqb (WordField.mul p N H a b) one := by
  ipra_eval [inverseTest,parameters,WordField.subst_mul]

theorem inverse_at (p N H a : PTm n) :
    Γ ⊢[PRAAx] inst2 hasInverse a (parameters p N H) ≐
      exB inverseTest (pw p N) (pairT (parameters p N H) a) := by
  ipra_eval [hasInverse,parameters,exB,allB]

theorem unit_bounds (p N H : PTm n) (h : Γ ⊢[PRAAx] WordField.Annihilator.ring p N H) :
    Γ ⊢[PRAAx] le one (units p N H) ⋏ le (units p N H) (pw p N) := by
  have a := unit_lt h
  have b := (test_at p N H one one).eqTrans (eqb_of_eq (act_one h a))
  have c := (inverse_at p N H one).eqTrans
    (ex_intro inverseTest (.impI (one_ne_zero _ (b.wk.eqSymm.eqTrans .hyp0))) a)
  have d := rank_lt_size hasInverse a (.impI (one_ne_zero _ (c.wk.eqSymm.eqTrans .hyp0)))
  have e := partition (Γ := Γ) hasInverse (pw p N) (parameters p N H)
  unfold units size
  unfold size at e
  exact .andI (le_trans (Common.one_le_succ _) d) (le_congr (.eqRefl _) e (le_add_left _ _))

#print axioms test_at
#print axioms inverse_at
#print axioms unit_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
