import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSelectorSum
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedSupport

/-! # Equality at the minimum of the selected row sum

A retained filling minimizes the sum exactly when it selects the
initial rows in every column. Thus two minimizing ordinals agree,
without a prior search for the ordinal of the initial filling. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianInitialMinor (initialColumns)
open TerminalFillingDiagramRows (increasingFilling subst_increasingFilling
  decodedFilling decoded_increasing_filling)
open TerminalFillingProductAction (height subst_height retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D P d i j k l : PTm n}

theorem selector_eq (a : Γ ⊢[PRAAx] initialSelectors D P d) :
    Γ ⊢[PRAAx] selectorSum D P d ≐ selectorSum D (initialFilling D d) d := by
  unfold selectorSum
  ipra_sum_congr [hk] with [a] using [subst_initialSelectors,subst_initialFilling]
  ipra_rw [selectorBody_at,selectorBody_at]
  unfold selectionSum
  ipra_sum_congr [hl] with [a,hk] using [subst_initialSelectors,subst_initialFilling,subst_entry,subst_height]
  ipra_rw [selectionBody_at,selectionBody_at]
  exact (initialSelectors_at a hk hl).eqTrans
    (initialSelectors_at (initialFilling_selectors _ _) hk hl).eqSymm

theorem selector_lt_of_ne (hp : Γ ⊢[PRAAx] increasingFilling D P d)
    (hk : Γ ⊢[PRAAx] lt k d) (hl : Γ ⊢[PRAAx] lt l (height (entry D k)))
    (ne : Γ ⊢[PRAAx] neg (entry (entry P k) l ≐ l)) :
    Γ ⊢[PRAAx] lt (selectorSum D (initialFilling D d) d) (selectorSum D P d) := by
  have e := initialSelectors_at (initialFilling_selectors D d) hk hl
  exact selector_lt hp (k := k) (l := l)
    (.andI hk (.andI hl (.impI (ne.wk.impE (Prf.hyp0.eqTrans e.wk)))))

private theorem initial_of_selector_eq (hp : Γ ⊢[PRAAx] increasingFilling D P d)
    (eq : Γ ⊢[PRAAx] selectorSum D P d ≐ selectorSum D (initialFilling D d) d) :
    Γ ⊢[PRAAx] initialSelectors D P d := by
  unfold initialSelectors initialColumns
  ipra_enter [hk,hl] with [hp,eq] using
    [subst_increasingFilling,subst_selectorSum,subst_initialFilling,subst_entry,subst_height]
  ipra_scope [k,l] sh Δ shifting [P]
  refine .orE (eq_or_ne (entry (entry P' k) l) l) Prf.hyp0 ?_
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) eq.wk
    (selector_lt_of_ne hp.wk hk.wk hl.wk Prf.hyp0))

theorem selector_eq_iff (hp : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] Fm.iff (selectorSum D P d ≐ selectorSum D (initialFilling D d) d)
      (initialSelectors D P d) :=
  .andI (.impI (initial_of_selector_eq hp.wk Prf.hyp0)) (.impI (selector_eq Prf.hyp0))

theorem decoded_selector_eq (a : Γ ⊢[PRAAx] initialAt D d i) :
    Γ ⊢[PRAAx] selectorSum D (decodedFilling D d i) d ≐ selectorSum D (initialFilling D d) d :=
  selector_eq a

theorem decoded_selector_eq_iff (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] Fm.iff
      (selectorSum D (decodedFilling D d i) d ≐ selectorSum D (initialFilling D d) d)
      (initialAt D d i) :=
  selector_eq_iff (decoded_increasing_filling hi)

theorem decoded_selector_strict (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (off : Γ ⊢[PRAAx] neg (initialAt D d i)) :
    Γ ⊢[PRAAx] lt (selectorSum D (initialFilling D d) d) (selectorSum D (decodedFilling D d i) d) :=
  Order.lt_of_le_of_ne (decoded_selector_min hi) (.impI
    (off.wk.impE ((decoded_selector_eq_iff hi.wk).iffMp Prf.hyp0.eqSymm)))

theorem decoded_selector_unique (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d))
    (ei : Γ ⊢[PRAAx] selectorSum D (decodedFilling D d i) d ≐ selectorSum D (initialFilling D d) d)
    (ej : Γ ⊢[PRAAx] selectorSum D (decodedFilling D d j) d ≐ selectorSum D (initialFilling D d) d) :
    Γ ⊢[PRAAx] i ≐ j :=
  initialAt_unique hi hj ((decoded_selector_eq_iff hi).iffMp ei) ((decoded_selector_eq_iff hj).iffMp ej)

#print axioms selector_eq
#print axioms selector_lt_of_ne
#print axioms selector_eq_iff
#print axioms decoded_selector_eq
#print axioms decoded_selector_eq_iff
#print axioms decoded_selector_strict
#print axioms decoded_selector_unique

end LeanProofs.IPRA.Analysis.GaussianFillingAction
