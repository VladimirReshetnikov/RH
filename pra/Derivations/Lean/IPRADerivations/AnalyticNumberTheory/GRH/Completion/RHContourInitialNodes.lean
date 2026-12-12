import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealBound

/-! Exact rows of the first Laplace disk. Only the numerator and
denominator of the kernel and the shift are read from the path.
The signed weight can be indexed by a separate prime grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialNodes

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (stageGrid kernel_numerator_at kernel_denominator_at)
open FinitePolePilotTail (nodeBody nodeData node_at buffer_as_nodes)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open KernelNodesStage (stage_argument)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen argument argumentBody argument_body_at)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RHContourInitialSplit (table)
open RHContourMellinWindow (logNode)
open RHContourRealBound (path)
open RHContourRealGrid (sample_equal)
open RHContourRealPath (start scale scale_positive)
open RHContourRealWeights (body read)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (μ : PTm 2)

def row := nodeBody (body g μ) (argumentBody (stageGrid g))
def atNode (d x v : PTm n) := nodeData (succ d) v (pairT zero x)
def perturbation (W E D v : PTm n) := qmul v (radiusPoint one (scale W E D))

ipra_subst perturbation
ipra_subst atNode

theorem evaluation (d N x v : PTm n) :
    Γ ⊢[PRAAx] evaluate (table g μ d N x) v ≐
      GaussianRationalFiniteSum.sum (row g μ) N (atNode d x v) :=
  buffer_as_nodes _ _ _ _ _ _

private theorem associate (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul (qmul a b) c := by ipra_gauss_eq

private theorem exchange (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) c ≐ qmul b (qmul a c) := by ipra_gauss_eq

theorem row_at (i d x v W C E D : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D) :
    Γ ⊢[PRAAx] inst2 (row g μ) i (atNode d x v) ≐
      qmul (inst2 μ i x) (qmul (sample (scalarAt g.kernelClock x)
        (nodeNum g i x) (nodeDen g x) (start W) W)
        (scalarSum (qmul (perturbation W E D v) (logNode g i x)) d)) := by
  unfold path at route
  ipra_rcases route as ⟨hW,hE,hD,_,hj,hw,hu,hv⟩
  let Z := scale W E D
  let H := stageGrid g
  let y := pairT zero x
  have den : Γ ⊢[PRAAx] scalarAt H.kernelDenominator y ≐ W*(two*Z) :=
    (kernel_denominator_at g zero x).eqTrans (congrMul hw (congrMul (.eqRefl _) hv))
  have numeral : Γ ⊢[PRAAx] scalarAt H.kernelNumerator y ≐ start W*(two*Z) :=
    (kernel_numerator_at g zero x).eqTrans
      ((congrMonus (congrMul hj (congrMul (.eqRefl _) hv)) (zero_mul _)).eqTrans (monus_zero _))
  have hden := le_congr (.eqRefl one) den.eqSymm (Common.one_le_mul _ _ hW
    (Common.one_le_mul _ _ Common.one_le_two (scale_positive W E D hW hE hD)))
  have ker := sample_equal (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x)
    (scalarAt H.kernelNumerator y) _ (start W) W hden hW (by
      exact (congrMul numeral (.eqRefl _)).eqTrans
        (.eqTrans (by ipra_ring) (congrMul (.eqRefl _) den.eqSymm)))
  have arg : Γ ⊢[PRAAx] inst2 (argumentBody H) i y ≐ argument g i x := by
    dsimp only [H,y]
    simpa only [argument_body_at,stage_argument] using
      congrInst2 (Γ := Γ) (argumentBody g) (.eqRefl i) (snd_pair zero x)
  have moved : Γ ⊢[PRAAx] qmul v (inst2 (argumentBody H) i y) ≐
      qmul (perturbation W E D v) (logNode g i x) := by
    refine (qmul_congr (.eqRefl _) (arg.eqTrans
      (qmul_congr (radius_congr hu hv) (.eqRefl _)))).eqTrans ?_
    exact associate _ _ (logNode g i x)
  refine (node_at (body g μ) (argumentBody H) i (succ d) v y).eqTrans
    ((qmul_congr ((read g μ i zero x).eqTrans (qmul_congr ker (.eqRefl _)))
      (sum_index_congr scalarBody (.eqRefl _) moved)).eqTrans ?_)
  exact exchange _ _ _

#print axioms row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialNodes
