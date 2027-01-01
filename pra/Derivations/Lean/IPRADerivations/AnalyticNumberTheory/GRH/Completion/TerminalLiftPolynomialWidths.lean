import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchOperator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSourceTransform

/-! # A single list of dimensions for the polynomial recurrence

Use an observation with fixed auxiliary arguments to tabulate the
diagram widths. Only the initial width comes from the source choice.
Here it is one, as in the single-column lift. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 67000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Signum (sg sg_zero)
open GaussianMatrixEnergy (initialDim initial_dim_at)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArithmetic (select select_one select_zero subst_select)
open TerminalLiftCredit (adjusted levelWidth queryReader query_read widthProgram width_read)
open TerminalLiftPayload.Family (info observationInput)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def pathWidths :=
  let y := (adjusted s x t one one one one).y
  let o := observationInput zero zero x zero zero y zero zero zero zero zero
  sequence (initialDim widthProgram one) (succ (nearRank x)) o

variable (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)

include src six large

theorem path_width (j : PTm 1) (hj : Γ ⊢[PRAAx] le j (nearRank x)) :
    Γ ⊢[PRAAx] entry (pathWidths s x t) j ≐ select (sg j) one (levelWidth s x t j) := by
  unfold pathWidths
  refine (sequence_decode _ (Order.lt_succ_of_le hj)).eqTrans ?_
  rw [initial_dim_at]
  ipra_rw [width_read s x t one one one one j zero zero zero zero zero zero zero zero zero src six large]
    using [subst_select]
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  exact .eqRefl _

theorem path_width_start : Γ ⊢[PRAAx] entry (pathWidths s x t) zero ≐ one :=
  (path_width s x t src six large zero (zero_le _)).eqTrans (select_zero _ _ _ sg_zero)

theorem path_width_end :
    Γ ⊢[PRAAx] entry (pathWidths s x t) (nearRank x) ≐ sourceRows s x t := by
  have pos : Γ ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  exact (path_width s x t src six large _ (le_refl _)).eqTrans
    ((select_one _ _ _ (Common.sg_of_one_le pos)).eqTrans (paired_source_count s x t).eqSymm)

theorem path_width_read (B I K L W τ a J R i l h U : PTm 1) (d : Data 1) (A T j : PTm 1)
    (hw : Γ ⊢[PRAAx] W ≐ one) (hj : Γ ⊢[PRAAx] le j (nearRank x)) :
    let y := (adjusted s x t B I K L).y
    let o := observationInput τ a x J R y i l h U (info d A T (var 0))
    Γ ⊢[PRAAx] entry (pathWidths s x t) j ≐ inst2 (initialDim widthProgram (queryReader W)) j o := by
  intro y o
  refine (path_width s x t src six large j hj).eqTrans ?_
  rw [initial_dim_at]
  unfold o
  ipra_rw [(query_read d A T τ a x J R y i l h U j W).eqTrans hw,
    width_read s x t B I K L j τ a J R i l h U (info d A T (var 0)) src six large] using [subst_select]

#print axioms path_width
#print axioms path_width_start
#print axioms path_width_end
#print axioms path_width_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
