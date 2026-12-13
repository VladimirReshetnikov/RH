import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSurvival
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedSearch

/-! Use the same first rejected digit as the lifted retained scalar. The
mask now belongs to the coefficients, independently of the sample point. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open MinorSite (wordValue subst_wordValue wordWeight subst_wordWeight)
open GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (D Z Q w : PTm n) :=
  let B := retainedBase D Q
  sel (eqb (firstRejected Q B D w) Q) (wordValue D Z Q B w) qzero
ipra_subst scalar [sel]

theorem scalar_good (D Z Q w : PTm n) (fit : Γ ⊢[PRAAx] retainedFits Q (retainedBase D Q) D w) :
    Γ ⊢[PRAAx] scalar D Z Q w ≐ wordValue D Z Q (retainedBase D Q) w :=
  sel_one (eqb_of_eq (first_rejected_end _ _ _ _ fit))

theorem scalar_bad (D Z Q w : PTm n) (bad : Γ ⊢[PRAAx] neg (retainedFits Q (retainedBase D Q) D w)) :
    Γ ⊢[PRAAx] scalar D Z Q w ≐ qzero :=
  sel_zero (eqb_of_ne (first_rejected_ne _ _ _ _ bad))

theorem weight_bad (X D Q B w : PTm n) (bad : Γ ⊢[PRAAx] neg (retainedFits Q B D w)) :
    Γ ⊢[PRAAx] MinorSite.wordWeight X D Q B w ≐ qzero := by
  ipra_cases (eq_or_ne (MinorSite.wordWeight X D Q B w) qzero) as [off,live] with [bad]
  · exact off
  · exact .botE _ (.impE bad (MinorSite.weight_fits _ _ _ _ _ live))

#print axioms scalar_good
#print axioms scalar_bad
#print axioms weight_bad

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
