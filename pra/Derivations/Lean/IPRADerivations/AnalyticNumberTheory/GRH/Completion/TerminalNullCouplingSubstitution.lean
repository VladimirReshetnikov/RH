import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkTable

/-! Substitute a family of terms through the network once, so sums can bind a new index without unfolding the replay matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open ReplayLinear (needed transposeInput tariffsAt)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mapNetwork {m : ℕ} (σ : Fin n → PTm m) (a : FamilyNetwork n) : FamilyNetwork m :=
  ⟨Syn.subst σ a.records, Syn.subst σ a.p, Syn.subst σ a.J, Syn.subst σ a.S,
    Syn.subst σ a.m, Syn.subst σ a.N, Syn.subst σ a.r, Syn.subst σ a.Q,
    Syn.subst σ a.marks, Syn.subst σ a.counts, Syn.subst σ a.forward,
    Syn.subst σ a.inverse, Syn.subst σ a.edges⟩

variable {m : ℕ} (σ : Fin n → PTm m) (a : FamilyNetwork n)

theorem subst_network_degree :
    Syn.subst σ a.degree = (mapNetwork σ a).degree := by
  simp [FamilyNetwork.degree,FamilyNetwork.spacing,mapNetwork,pw]

theorem subst_needed (b D I d j : PTm n) :
    Syn.subst σ (needed a b D I d j) = needed (mapNetwork σ a)
      (Syn.subst σ b) (Syn.subst σ D) (Syn.subst σ I) (Syn.subst σ d) (Syn.subst σ j) := by
  simp [needed,ReplayLinear.due,ReplayLinear.gradesAt,ReplayLinear.residual,
    GradeBudget.labels,MinorBudget.rows,MinorBudget.net,tariffsAt,GradeBudget.tariffs,
    GradeBudget.opposite,FamilyNetwork.directions,FamilyNetwork.degree,FamilyNetwork.spacing,
    mapNetwork,pw,quo]

theorem subst_transpose (H b : PTm n) :
    Syn.subst σ (transposeInput a H (tariffsAt a b) b) =
      transposeInput (mapNetwork σ a) (Syn.subst σ H)
        (tariffsAt (mapNetwork σ a) (Syn.subst σ b)) (Syn.subst σ b) := by
  simp [transposeInput,ReplayLinear.network,unitInput,ReplaySource.replayTables,FamilyNetwork.directions,
    FamilyNetwork.degree,FamilyNetwork.spacing,
    tariffsAt,GradeBudget.tariffs,GradeBudget.opposite,mapNetwork,pw]

theorem subst_networkBlocks (H b d A J L : PTm n) :
    Syn.subst σ (networkBlocks a H b d A J L) =
      networkBlocks (mapNetwork σ a) (Syn.subst σ H) (Syn.subst σ b) (Syn.subst σ d)
        (Syn.subst σ A) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [networkBlocks,networkSeries,subst_blocks,subst_selectedSeries,subst_network_degree,
    subst_transpose,subst_slotCount]
  rfl

#print axioms subst_network_degree
#print axioms subst_needed
#print axioms subst_transpose
#print axioms subst_networkBlocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
