import IPRADerivations.Combinatorics.WeightedTests.SpreadSupportSize
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentAction

/-! # Reading a full assignment

A vacancy would allow one extra unit at its position without taking the
support count above the word length. Thus a full assignment has positive
digits everywhere, and fixing it fixes the actual table values. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel (spike spike_at spike_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V : PTm 2} {q f x s j z : PTm n}

private theorem vacancy_bound (i : PTm n) (vac : Γ ⊢[PRAAx] digit q x j ≐ zero) :
    Γ ⊢[PRAAx] le (sg (digit q x i) + eqb j i) one := by
  ipra_rcases eq_or_ne j i as e | e with [vac]
  · ipra_rw [eqb_of_eq e,e.eqSymm,vac,sg_zero,zero_add] using [sg,subst_digit]
    exact le_refl _
  exact le_congr ((congrAdd (.eqRefl _) (eqb_of_ne e)).eqTrans (add_zero _)).eqSymm
    (.eqRefl _) (Common.sg_le_one _)

private theorem vacancy_sum (f : PTm n) (vac : Γ ⊢[PRAAx] digit q x j ≐ zero) :
    Γ ⊢[PRAAx] le (size q f x + ap2 (sumF spike) f j) f := by
  unfold size
  ipra_sum_lin on f [_hi] with [vac] using
    [Foundations.RuntimePermutationWords.subst_data,subst_digit]
  rw [spike_at]
  exact le_congr (congrAdd (occupied_at _ _ _).eqSymm (.eqRefl _)) (.eqRefl _) (vacancy_bound _ vac)

theorem occupied_of_full (hsize : Γ ⊢[PRAAx] size q f x ≐ f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] le one (digit q x j) := by
  apply OrderTactics.one_le_of_ne_zero
  unfold neg
  ipra_enter [vac] with [hsize,hj]
  have h := vacancy_sum f vac
  have e := (congrAdd hsize (spike_sum j f hj)).eqTrans (succ_eq_add_one f).eqSymm
  exact lt_irrefl _ _ (le_congr e (.eqRefl _) h)

theorem fixer_read_of_full (hsize : Γ ⊢[PRAAx] size q f x ≐ f)
    (hfix : Γ ⊢[PRAAx] inst2 (fixer V) s (pairT x (params q f z)) ≐ one)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] inst2 V s (pairT j (pairT (digit q x j) z)) ≐
      inst2 V zero (pairT j (pairT (digit q x j) z)) := by
  have pos := occupied_of_full hsize hj
  exact (action_live V s j z pos).eqSymm.eqTrans
    ((fixed_at hfix hj).eqTrans (action_live V zero j z pos))

theorem fixed_read_of_full (hsize : Γ ⊢[PRAAx] size q f x ≐ f)
    (hfixed : Γ ⊢[PRAAx] fixed V q f x s z) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] inst2 V s (pairT j (pairT (digit q x j) z)) ≐
      inst2 V zero (pairT j (pairT (digit q x j) z)) :=
  fixer_read_of_full hsize (fixer_one hfixed) hj

#print axioms occupied_of_full
#print axioms fixer_read_of_full
#print axioms fixed_read_of_full

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
