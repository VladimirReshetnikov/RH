import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Expansion
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerTables
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Equality of the full power sum and the selected expansion -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_term_at (p W D V T i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] inst2 powerBody i (powerData p W D V) ≐
      inst2 expansionBody i (expansionData p W D (gradeTable p V T) (selectedTable p W D V T)) := by
  refine (power_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (expansion_body_at _ _ _ _ _ _).eqSymm)
  ipra_rw [grade_table_at p V T i hi,selected_table_at p W D V T i hi] using [subst_expansionTerm]
  exact power_term_eq _ _ _ _ hp hW hD

theorem power_sum_eq (p W D V T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] powerSum p W D V T ≐
      expansionSum p W D (gradeTable p V T) (selectedTable p W D V T) T := by
  apply RationalKernel.sum_eq powerBody expansionBody
  ipra_enter [hi] with [hp,hW,hD] using [Fermat.subst_prime,subst_powerData,subst_expansionData,
    subst_gradeTable,subst_selectedTable]
  exact power_term_at _ _ _ _ _ _ hp hW hD hi

#print axioms power_term_at
#print axioms power_sum_eq

end LeanProofs.IPRA.Analysis.GradedExponential
