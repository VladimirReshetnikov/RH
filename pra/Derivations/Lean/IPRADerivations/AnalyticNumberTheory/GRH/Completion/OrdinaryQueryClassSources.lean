import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMarkedSource

/-! # Check raw observations before assembling the class packets

The support list is common to the selected columns. Each column has
one list on the final lift classes, independent of the outer row
and the group element. The coefficient column is computed internally. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 87000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table table_lookup)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (groupSize)
open TerminalCoefficientColumn (columnSources subst_columnSources packet_sources)
open TerminalGeneratorHankel (close)
open TerminalGeneratorProjection (source subst_source)
open TerminalGeneratorReference (sources)

variable {M : PRAModel} {z : M.V} {b x A m D E H d k r X : PTm 1}

def responseSources (M : PRAModel) (z : M.V) (A V m D H u d k r X : PTm 1) :=
  ∀ j, lt j k ∈ theory M z → ∀ v, lt v u ∈ theory M z → ∀ l, lt l d ∈ theory M z →
    let R := entry (entry V j) v
    (lt j r ∈ theory M z → ∀ a, lt a X ∈ theory M z → source A m D H (cell R a l) ∈ theory M z) ∧
    (le r j ∈ theory M z → source A m D H (entry R l) ∈ theory M z)

def commonClassPackets (b x L V S m k r : PTm 1) :=
  sharedPackets x (responseLists b x b L V k) S m (rowCount b x) k r

theorem dominatesAt.class_sources (hx : dominatesAt M z x) (gen : Generated M z)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (L V S : PTm 1) (hr : le r k ∈ theory M z)
    (shifts : ∀ j, lt j k ∈ theory M z → lt (entry L j) (groupSize x) ∈ theory M z)
    (hd : lt two D ∈ theory M z) (cost : le (groupSize x*D) E ∈ theory M z)
    (cap : le (groupSize x) H ∈ theory M z) (g : close A m E ∈ theory M z)
    (weights : columnSources A m D H S X ∈ theory M z)
    (inputs : responseSources M z A V m D H (liftCount b x) d k r X) :
    sources A (commonClassPackets b x L V S m k r) m D H
      (rowCount b x) d k (groupSize x) X r ∈ theory M z := by
  let R := responseLists b x b L V k
  refine packet_sources gen (R := R) (S := table (var 2) (rowCount b x) k S)
    (hx.marked_sources hd cost cap g) ?_ ?_ hr
  · intro h hh j sel hj
    constructor
    · have e : (cell (table (var 2) (rowCount b x) k S) h j ≐ S) ∈ theory M z := by
        ipra_derive [hh,hj]
        exact table_lookup (var 2) _ _ S h j hh hj
      ipra_derive [weights,e]
      ipra_rw [e] using [subst_columnSources]
      exact weights
    · intro l hl t ht a ha
      obtain ⟨v,hv,e⟩ := hx.response_origin complete L V hh hj (shifts j hj) ht
      ipra_derive [e,s := (inputs j hj v hv l hl).1 sel a ha]
      dsimp only [R]
      ipra_rw [e] using [subst_source,subst_cell]
      exact s
  · intro h hh j hj aux l hl t ht
    obtain ⟨v,hv,e⟩ := hx.response_origin complete L V hh hj (shifts j hj) ht
    change source A m D H (entry (entry (cell R h j) t) l) ∈ theory M z
    ipra_derive [e,s := (inputs j hj v hv l hl).2 aux]
    dsimp only [R]
    ipra_rw [e] using [subst_source,subst_entry]
    exact s

#print axioms dominatesAt.class_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
