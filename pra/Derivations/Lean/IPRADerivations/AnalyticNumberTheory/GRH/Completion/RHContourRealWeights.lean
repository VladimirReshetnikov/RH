import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPath

/-! Carry a fixed positive share per node along the real axis.
This also permits a correction for the initial segment, where an
eventual bound on the prime remainder need not apply. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeights

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleFamily (stageGrid scalar_congr kernel_step kernel_numerator_at kernel_denominator_at)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_term positive_congr positive_multiply)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open KernelExpWeights (sample_congr shiftComparison stepNumerator stepShift stepDenominator
  windowShift stage_kernel node_num_congr node_den_congr)
open KernelNodesIdentity (truncatedExp)
open KernelNodesStage (stage_argument)
open KernelNodesTerm (halfPoint)
open KernelNodesWeighted (relative relative_congr relative_scale)
open NodeArgumentsReduction (nodeKernelExp)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen argument argumentBody argument_body_at kernel)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample sample_positive)
open RHContourMellinWindow (scaled scaled_at scaleData)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SlackScheduleStage (kernelUnsaturated subst_kernelRoom)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (μ : PTm 2)

def body : PTm 2 :=
  qmul (kernel (stageGrid g) (var 0) (var 1)) (inst2 μ (var 0) (sndT (var 1)))

theorem read (i t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body g μ) i (pairT t x) ≐
      qmul (sample (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x)
        (scalarAt (stageGrid g).kernelNumerator (pairT t x))
        (scalarAt (stageGrid g).kernelDenominator (pairT t x))) (inst2 μ i x) := by
  have r : inst2 (body g μ) i (pairT t x) =
      qmul (kernel (stageGrid g) i (pairT t x)) (inst2 μ i (sndT (pairT t x))) := by
    change Syn.subst ![i,pairT t x] (body g μ) = _
    simp only [body,kernel,subst_qmul,KernelExpWeights.subst_sample,subst_scalarAt,
      RHContourMellinWindow.subst_nodeNum,RHContourMellinWindow.subst_nodeDen,subst_sndT,
      subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [r,stage_kernel]
  have s := snd_pair (Γ := Γ) t x
  exact qmul_congr (sample_congr (scalar_congr _ s) (node_num_congr _ _ s)
    (node_den_congr _ s) (.eqRefl _) (.eqRefl _)) (congrInst2 μ (.eqRefl i) s)

theorem positive_rows (N t x : PTm n) (h : Γ ⊢[PRAAx] positiveTerms μ N x) :
    Γ ⊢[PRAAx] positiveTerms (body g μ) N (pairT t x) := by
  unfold positiveTerms
  ipra_enter [hi] with [h]
  exact positive_congr (read g μ (var 0) _ _).eqSymm
    (positive_multiply _ _ (sample_positive _ _ _ _ _) (positive_term _ _ _ _ h hi))

private theorem at_exponent (i t x a b : PTm n)
    (ha : Γ ⊢[PRAAx] scalarAt (stageGrid g).kernelNumerator (pairT t x) ≐ a)
    (hb : Γ ⊢[PRAAx] scalarAt (stageGrid g).kernelDenominator (pairT t x) ≐ b) :
    Γ ⊢[PRAAx] inst2 (body g μ) i (pairT t x) ≐
      qmul (sample (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x) a b) (inst2 μ i x) :=
  (read g μ i t x).eqTrans (qmul_congr
    (sample_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) ha hb) (.eqRefl _))

private theorem exchange (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) c ≐ qmul (qmul a c) b := by ipra_gauss_eq

theorem step (i t K s x : PTm n)
    (pos : Γ ⊢[PRAAx] positive (inst2 μ i x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated g t x)
    (shift : Γ ⊢[PRAAx] shiftComparison (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x)
      (stepNumerator g t x) (stepShift g x) (stepDenominator g x) (halfPoint (argument g i x)) K s) :
    Γ ⊢[PRAAx] relative (inst2 (body g μ) i (pairT (succ t) x))
      (qmul (inst2 (body g μ) i (pairT t x))
        (truncatedExp (halfPoint (inst2 (argumentBody (stageGrid g)) i (pairT t x))) K))
      (inst2 (body g μ) i (pairT t x)) (radiusPoint one (unit s)) := by
  have arg : Γ ⊢[PRAAx] inst2 (argumentBody (stageGrid g)) i (pairT t x) ≐ argument g i x := by
    simpa only [argument_body_at,stage_argument] using
      congrInst2 (Γ := Γ) (argumentBody g) (.eqRefl i) (snd_pair t x)
  have after := at_exponent (Γ := Γ) g μ i (succ t) x _ _ (kernel_numerator_at g _ x) (kernel_denominator_at g _ x)
  have before := at_exponent g μ i t x _ _ ((kernel_step g t x room).eqTrans
    (congrAdd (kernel_numerator_at g _ x) (.eqRefl _))) (kernel_denominator_at g _ x)
  have e : Γ ⊢[PRAAx] truncatedExp (halfPoint (inst2 (argumentBody (stageGrid g)) i (pairT t x))) K ≐
      truncatedExp (halfPoint (argument g i x)) K := by
    ipra_rw [arg]
  exact relative_congr after.eqSymm ((exchange _ _ _).eqTrans (qmul_congr before.eqSymm e.eqSymm))
    before.eqSymm (.eqRefl _) (relative_scale _ _ _ _ _ shift pos)

theorem all_steps (M t K s x : PTm n)
    (pos : Γ ⊢[PRAAx] positiveTerms μ M x) (room : Γ ⊢[PRAAx] kernelUnsaturated g t x)
    (shift : Γ ⊢[PRAAx] windowShift g M t K s x) :
    Γ ⊢[PRAAx] nodeKernelExp (body g μ) (argumentBody (stageGrid g)) M K
      (pairT t x) (pairT (succ t) x) s := by
  unfold nodeKernelExp
  ipra_enter [hi] with [pos,room] using [kernelUnsaturated,subst_kernelRoom]
  exact step g μ (var 0) _ _ _ _ (positive_term _ _ _ _ pos hi) room (shift.allOpen.wk.impE hi)

/-- At the last stage, normalization of the rational exponent
makes the finite samples literally equal to the majorant kernel. -/
theorem terminal (M t x C E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] le one (scalarAt (stageGrid g).kernelDenominator (pairT t x)))
    (he : Γ ⊢[PRAAx] (two*C+one)*scalarAt (stageGrid g).kernelDenominator (pairT t x) ≐
      scalarAt (stageGrid g).kernelNumerator (pairT t x)*(two*E)) :
    Γ ⊢[PRAAx] termsEqual (scaled g μ) (body g μ) M
      (scaleData x (scalarAt g.kernelClock x) C E x) (pairT t x) := by
  unfold termsEqual
  ipra_enter [_hi] with [hE,hw,he] using [subst_scalarAt]
  ipra_scope i sh Δ shifting [x,t,C,E]
  refine (scaled_at g μ i x' (scalarAt g.kernelClock x') C' E' x').eqTrans ?_
  refine (qmul_commutative _ _).eqTrans (Prf.eqTrans ?_ (read g μ i t' x').eqSymm)
  exact qmul_congr (RHContourRealGrid.sample_equal _ _ _ _ _ _ _
    (Common.one_le_mul _ _ Common.one_le_two hE) hw he) (.eqRefl _)

#print axioms terminal
#print axioms positive_rows
#print axioms all_steps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeights
