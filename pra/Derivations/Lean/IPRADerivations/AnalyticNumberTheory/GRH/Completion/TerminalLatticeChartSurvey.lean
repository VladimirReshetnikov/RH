import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDepth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverRows

/-! The fine generator survey supplies the Hankel rank as well as
integrality of every unscaled row returned by the solver. Both its
accuracy and horizon are unchanged when the signed table is extended. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalTraceRecovery (hankel nonsingular modulus)
open TerminalGeneratorRank (certified)
open TerminalTraceGenerator (regular)
open private funded from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLong

def accuracy (T m H Q : PTm n) := tracePrecision (modulus T m) m H Q (horizon T m)
def checkedSurvey (A T m H Q D : PTm n) := survey A T m (horizon T m) H Q D
ipra_subst accuracy
ipra_subst checkedSurvey

theorem prefix_accuracy (T U m H Q : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] accuracy T m H Q ≐ accuracy U m H Q := by
  unfold accuracy
  ipra_rw [same_modulus _ _ _ h,prefix_horizon _ _ _ h]

theorem survey_rank (A T m H Q D : PTm n) (h : Γ ⊢[PRAAx] checkedSurvey A T m H Q D) :
    Γ ⊢[PRAAx] nonsingular T m := by
  unfold checkedSurvey survey at h
  ipra_rcases h as ⟨ha,hH,hQ,b,sep,pay,e⟩
  have c := funded _ _ _ _ _ _ pay
  have hN : Γ ⊢[PRAAx] le (m+m) (horizon T m) := by
    unfold horizon spanLength
    ipra_le sl (zero_le (succ m * depth T m + m))
  have ext := tracking_prefix _ _ _ _ _ c.andE₁ hN e
  have u := certified _ _ _ _ _ ha hH hQ b sep c.andE₂.andE₁ (tracking_close _ _ _ _ _ hN e ext)
  unfold regular nonsingular at u
  ipra_rw [same_hankel _ _ _ ext] at u using [TerminalInverseColumn.subst_regular]
  exact u

theorem survey_rows (p A T m H Q D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] checkedSurvey A T m H Q D) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p (TerminalCrossScalar.rows (modulus T m) m) m := by
  have hn := survey_rank _ _ _ _ _ _ h
  exact TerminalLatticeSolver.trace_rows _ _ _ hp hm hn (surveyed p A T m H Q D hp hn h)

#print axioms prefix_accuracy
#print axioms survey_rank
#print axioms survey_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
