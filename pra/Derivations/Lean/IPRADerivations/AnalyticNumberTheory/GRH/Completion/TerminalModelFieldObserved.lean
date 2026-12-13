import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDefect

/-! Read the observed labels as bounded Cauchy root families in the generated model. The Euler rank is used only to produce these particular coherent observations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open GaussianRationalMetric (distanceBounded)
open TerminalLatticeSource (radius observed_labels)
open TerminalLatticeSample.Pairing (root root_bounds)

variable {M : PRAModel} {x : M.V}

def branch (P m i : PTm 1) := fun u : PTm 1 => root P m u i

theorem branch_root {P m i : PTm 1} (hi : lt i m ∈ theory M x)
    (rank : TerminalEulerRank.test P m ∈ theory M x) :
    Root (theory M x) P m (radius P m) (branch P m i) := by
  intro D hd
  refine ⟨D,?_⟩
  intro u hu
  let Δ := [lt i m, TerminalEulerRank.test P m, le one D, le D u]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hi,rank,hd,hu]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  have h := root_bounds P m u i D (get 0) (get 1) (get 2) (get 3)
  exact ⟨close (maximal M x) use h.andE₁,close (maximal M x) use h.andE₂⟩

theorem branch_cauchy {P m i : PTm 1} (hi : lt i m ∈ theory M x)
    (rank : TerminalEulerRank.test P m ∈ theory M x) :
    Cauchy (theory M x) (branch P m i) := by
  intro D hd
  refine ⟨D,?_⟩
  intro u v hu hv
  let Δ := [lt i m, TerminalEulerRank.test P m, le one D, le D u, le D v]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hi,rank,hd,hu,hv]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  have j : Δ ⊢[PRAAx] lt i m := get 0
  have a := observed_labels P m D u v (le_trans (Common.one_le_succ _) j)
    (get 1) (get 2) (get 3) (get 4)
  ipra_specialize a at i as z with [j] using [TerminalLatticeChart.labels]
  exact close (maximal M x) use z

#print axioms branch_root
#print axioms branch_cauchy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
