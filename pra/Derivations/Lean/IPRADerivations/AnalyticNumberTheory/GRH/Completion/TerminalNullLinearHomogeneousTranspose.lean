import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousEvaluation

/-! The two generating series have equal coefficients after interchanging
the axes. On degree-d words this is exact equality of the divided kernels. -/

set_option autoImplicit false
set_option maxHeartbeats 1760000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (row_entry column_entry)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open GaussianRationalMonicReconstruction (spike_hit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transposeData (M m N U d : PTm n) :=
  kernelData (sparseTranspose M m N U) N U N d
ipra_subst transposeData [subst_kernelData,subst_sparseTranspose]

theorem kernel_interchange (M m N U d y z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] kernelValue M m N U d y z ≐
      iterated (GaussianRationalFubini.columnBody kernelBody) (pw (succ d) N) (pw (succ d) U)
        (transposeData M m N U d) y z :=
  (kernel_value_transpose _ _ _ _ _ _ _ h).eqTrans (iterated_interchange _ _ _ _ _ _)

theorem retained_entry_transpose (M m N U d i j : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) N)) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) U)) :
    Γ ⊢[PRAAx] recode (retainedEntry M m N U d i j) ≐
      recode (retainedEntry (sparseTranspose M m N U) N U N d j i) := by
  refine (recode_congr ((row_entry kernelBody _ _ _).eqTrans
    (kernel_body_at _ _ _ _ _ _ _)).eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ (recode_congr ((column_entry kernelBody _ _ _).eqTrans
    (kernel_body_at _ _ _ _ _ _ _)))
  refine iterated_unique _ _ _ _ _ _ _ _ hi hj ?_
  ipra_enter [] with [h] using [subst_linearInRange,subst_kernelData,subst_sparseTranspose,
    pw,subst_ap2]
  exact kernel_interchange _ _ _ _ _ _ _ h

theorem divided_entry_transpose (M m N U d i j : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) N)) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) U))
    (di : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) (dj : Γ ⊢[PRAAx] digitTotal (succ d) U j ≐ d) :
    Γ ⊢[PRAAx] dividedEntry M m N U d i j ≐
      dividedEntry (sparseTranspose M m N U) N U N d j i := by
  refine (recode_eq _ (divided_entry_canonical _ _ _ _ _ _ _ di)).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (recode_eq _ (divided_entry_canonical _ _ _ _ _ _ _ dj))
  exact (recode_congr (spike_hit _ _ _ di).eqSymm).eqTrans
    ((retained_entry_transpose _ _ _ _ _ _ _ h hi hj).eqTrans (recode_congr (spike_hit _ _ _ dj)))

#print axioms kernel_interchange
#print axioms retained_entry_transpose
#print axioms divided_entry_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
