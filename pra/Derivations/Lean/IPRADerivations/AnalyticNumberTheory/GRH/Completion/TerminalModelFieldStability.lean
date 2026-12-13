import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldLimit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEvaluation

/-! A single reading larger than 1/D yields a persistent floor of 1/(2D) on the root disk. The polynomial variation gives the required accuracy for the two root samples. -/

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
open GaussianRationalMetric (distanceBounded qnormSq squaredTolerance)
open GaussianRationalLowerOrder (lower_mono)
open RationalPolynomialGaussianEmbedding (coefficients)
open TerminalLatticeSource (accuracy accuracy_positive evaluation)
open TerminalCrossLower (persist)

variable {M : PRAModel} {x : M.V}

theorem not_small {q D : PTm 1} (h : bounded q one D ∉ theory M x) :
    lower q one D ∈ theory M x := by
  have a : (bounded q one D ⋎ lower q one D) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (RationalArgmin.total (qnormSq q) (squaredTolerance one D))
  exact Or.resolve_left a h

def precision (A m R D : PTm 1) := accuracy (coefficients A m) R (two*D)

theorem positive (A m R D : PTm 1) (hd : le one D ∈ theory M x) :
    le one (precision A m R D) ∈ theory M x :=
  close (maximal M x) (Γ := [le one D]) (by simp [Uses,hd])
    (accuracy_positive _ _ _ (Common.one_le_mul _ _ Common.one_le_two Prf.hyp0))

theorem stable (A m R D v w : PTm 1) (hd : le one D ∈ theory M x)
    (hv : bounded v R one ∈ theory M x) (hw : bounded w R one ∈ theory M x)
    (h : distanceBounded v w one (precision A m R D) ∈ theory M x)
    (a : bounded (atPoint A m w) one D ∉ theory M x) :
    lower (atPoint A m v) one (two*D) ∈ theory M x := by
  have b := not_small a
  let Δ := [le one D, bounded v R one, bounded w R one,
    distanceBounded v w one (precision A m R D), lower (atPoint A m w) one D]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hd,hv,hw,h,b]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  have d := Common.one_le_mul two D Common.one_le_two (get 0)
  have e := evaluation (coefficients A m) R (two*D) v w d (get 1) (get 2) (get 3)
  exact close (maximal M x) use (persist _ _ _ _ d (le_refl _) e
    (lower_mono _ one D (one+one) _ (get 0) d (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) (get 4)))

#print axioms not_small
#print axioms positive
#print axioms stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
