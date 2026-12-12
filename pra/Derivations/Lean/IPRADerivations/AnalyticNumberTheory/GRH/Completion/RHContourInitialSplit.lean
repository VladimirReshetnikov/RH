import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! Split the first Laplace disk into its signed sum and a finite
correction. The correction is a literal moment buffer on the short
prefix, so it does not contribute an approximation error. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialSplit

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (stageGrid)
open FinitePolePilotDisk (innerAgreement inner_at)
open FinitePolePilotTail (nodeBody nodeData node_at buffer_as_nodes)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open RetainedGaussianZeroTail (sum_without_zero_tail zeroTail)
open RHContourRealWeights (body read)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (μ τ : PTm 2)

def correction : PTm 2 := qsub μ τ

def agree (M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
    inst2 μ (var 0) (Syn.shift x) ≐ inst2 τ (var 0) (Syn.shift x))

ipra_subst agree [Syn.shift_subst,Syn.subst_shift]

def table (d N x : PTm n) :=
  buffer (body g μ) (argumentBody (stageGrid g)) d N (pairT zero x)

ipra_subst table

private def row := nodeBody (body g μ) (argumentBody (stageGrid g))

private theorem contribution (i d x z : PTm n) :
    let y := nodeData (succ d) z (pairT zero x)
    Γ ⊢[PRAAx] inst2 (row g μ) i y ≐
      qadd (inst2 (row g τ) i y) (inst2 (row g (correction μ τ)) i y) := by
  intro y
  have c : inst2 (correction μ τ) i x = qsub (inst2 μ i x) (inst2 τ i x) := by
    simp only [correction,inst2,GaussianRationalMetric.subst_qsub]
  have e (f : PTm 2) := (node_at (Γ := Γ) (body g f) (argumentBody (stageGrid g)) i
    (succ d) z (pairT zero x)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (read g f i zero x) (.eqRefl _))
  refine (e μ).eqTrans (.eqTrans ?_ (qadd_congr (e τ) (e (correction μ τ))).eqSymm)
  rw [c]
  ipra_gauss_eq

private theorem vanishes (i d x z : PTm n) (h : Γ ⊢[PRAAx] inst2 μ i x ≐ inst2 τ i x) :
    Γ ⊢[PRAAx] inst2 (row g (correction μ τ)) i (nodeData (succ d) z (pairT zero x)) ≐ qzero := by
  have c : inst2 (correction μ τ) i x = qsub (inst2 μ i x) (inst2 τ i x) := by
    simp only [correction,inst2,GaussianRationalMetric.subst_qsub]
  refine (node_at (body g (correction μ τ)) _ i (succ d) z (pairT zero x)).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (read g (correction μ τ) i zero x)
      (.eqRefl _)).eqTrans ?_)
  rw [c]
  ipra_rw [h]
  ipra_gauss_eq

theorem initial_split (M N d x z : PTm n) (hM : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] agree μ τ M N x) :
    Γ ⊢[PRAAx] evaluate (table g μ d N x) z ≐
      qadd (evaluate (table g τ d N x) z) (evaluate (table g (correction μ τ) d M x) z) := by
  let y := nodeData (succ d) z (pairT zero x)
  let c := correction μ τ
  have rows : Γ ⊢[PRAAx] termsEqual (row g μ) (GaussianRationalFiniteSum.addBody (row g τ) (row g c)) N y y := by
    unfold termsEqual
    ipra_enter [_hi] using [y]
    exact contribution g μ τ _ _ _ _
  have tail : Γ ⊢[PRAAx] zeroTail (row g c) M N y := by
    unfold zeroTail
    ipra_enter [hi,hm] using [y]
    exact vanishes g μ τ _ _ _ _ ((h.allOpen.wk.wk.impE hi).impE hm)
  have read (f : PTm 2) (k : PTm n) := buffer_as_nodes (Γ := Γ) (body g f)
    (argumentBody (stageGrid g)) d k (pairT zero x) z
  exact (read μ N).eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    ((GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans (qadd_congr (read τ N).eqSymm
      ((sum_without_zero_tail _ _ _ _ hM tail).eqTrans (read c M).eqSymm))))

def corrected (M d x Q P : PTm n) : Fm PTm n :=
  .all (evaluate (Syn.shift Q) (var 0) ≐ qadd (evaluate (Syn.shift P) (var 0))
    (evaluate (table g (correction μ τ) (Syn.shift d) (Syn.shift M) (Syn.shift x)) (var 0)))

ipra_subst corrected [Syn.shift_subst,Syn.subst_shift]

theorem initial (M N d x Q P p : PTm n) (hM : Γ ⊢[PRAAx] le M N)
    (h : Γ ⊢[PRAAx] agree μ τ M N x) (added : Γ ⊢[PRAAx] corrected g μ τ M d x Q P)
    (near : Γ ⊢[PRAAx] innerAgreement (table g τ d N x) P p) :
    Γ ⊢[PRAAx] innerAgreement (table g μ d N x) Q p := by
  unfold innerAgreement
  ipra_enter [hu] with [hM,h,added,near]
  ipra_scope u sh Δ shifting [M,N,d,x,p]
  let z := qmul (radiusPoint one (num 8)) u
  ipra_specialize added at z as readQ using [corrected]
  have hU := unit_positive (Γ := Δ) p'
  exact distance_congr (initial_split g μ τ M' N' d' x' z hM h).eqSymm readQ.eqSymm
    (add_zero _) (.eqRefl _) (sum_distance _ _ _ _ _ _ _ hU (inner_at _ _ _ u near hu)
      (distance_refl_zero _ _ hU))

#print axioms initial_split
#print axioms initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialSplit
