import IPRADerivations.Core.BoundedSums
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorUnion
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerAbsorption

/-! # Compute the closed mask at one tested place

An element is excluded exactly when some leading block fails.
The resulting mask always satisfies the cover used by the union bound. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion

open_ipra
open SpreadResidueCount (count subst_count)
open SpreadResidueSingular (kernel kernel_at)
open SpreadFixerAbsorption (remainder)
open private passed from IPRADerivations.Combinatorics.WeightedTests.SpreadMinorUnion

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (bad length : PTm 2) : PTm 2 :=
  monus one (eqb (count (kernel bad) (inst2 length zero (var 1)) (var 0) (var 1)) zero)

theorem mask_at (bad length : PTm 2) (s z : PTm n) :
    inst2 (mask bad length) s z =
      monus one (eqb (count (kernel bad) (inst2 length zero z) s z) zero) := by
  change Syn.subst ![s,z] (mask bad length) = _
  simp [mask,subst_inst2,subst_count]

theorem no_failures {bad : PTm 2} {m s z : PTm n}
    (h : Γ ⊢[PRAAx] passes bad m s z) :
    Γ ⊢[PRAAx] count (kernel bad) m s z ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  rw [inst2_colB,kernel_at]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem mask_covers (bad : PTm 2) (G : PTm n) {length : PTm 2} {m z : PTm n}
    (size : Γ ⊢[PRAAx] inst2 length zero z ≐ m) :
    Γ ⊢[PRAAx] covers bad (mask bad length) G m z := by
  unfold covers
  ipra_enter [_hs] with [size] using [subst_inst2,subst_passes]
  rw [mask_at]
  refine .andI (Common.monus_le_self _ _) (.impI ?_)
  ipra_rw [size.wk,eqb_of_eq (no_failures .hyp0),monus_self] using [subst_count]

theorem open_of_passes {bad length : PTm 2} {m s z : PTm n}
    (size : Γ ⊢[PRAAx] inst2 length zero z ≐ m) (h : Γ ⊢[PRAAx] passes bad m s z) :
    Γ ⊢[PRAAx] inst2 (remainder (mask bad length)) s z ≐ one := by
  rw [show inst2 (remainder (mask bad length)) s z = monus one (inst2 (mask bad length) s z) by
    simp [remainder,inst2],mask_at]
  ipra_rw [size,eqb_of_eq (no_failures h),monus_self,monus_zero] using [subst_count]

theorem passes_of_open {bad length : PTm 2} {m s z : PTm n}
    (size : Γ ⊢[PRAAx] inst2 length zero z ≐ m)
    (h : Γ ⊢[PRAAx] neg (inst2 (remainder (mask bad length)) s z ≐ zero)) :
    Γ ⊢[PRAAx] passes bad m s z := by
  apply passed
  refine .orE (eq_or_ne (count (kernel bad) m s z) zero)
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _)) ?_
  refine .botE _ (h.wk.impE ?_)
  rw [show inst2 (remainder (mask bad length)) s z = monus one (inst2 (mask bad length) s z) by
    simp [remainder,inst2],mask_at]
  ipra_rw [size.wk,eqb_of_ne .hyp0,monus_zero,monus_self] using [subst_count]

#print axioms open_of_passes
#print axioms passes_of_open
#print axioms mask_covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion
