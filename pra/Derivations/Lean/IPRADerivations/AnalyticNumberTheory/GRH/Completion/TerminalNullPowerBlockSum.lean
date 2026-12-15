import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCovariance

/-! The full expansion with an arbitrary list of power indices in each
term equals the single-occurrence expansion on the computed tables.
This is literal equality of the rational output codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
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
  apply TerminalJetChain.sum_eq powerBody expansionBody
  ipra_enter [hi] with [hp,hW,hD] using [Fermat.subst_prime,subst_powerData,subst_expansionData,
    subst_gradeTable,subst_selectedTable]
  exact power_term_at _ _ _ _ _ _ hp hW hD hi

#print axioms power_term_at
#print axioms power_sum_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
