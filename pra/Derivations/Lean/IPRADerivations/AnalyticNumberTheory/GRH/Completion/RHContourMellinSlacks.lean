import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.KernelNodesWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow

/-! A positive majorant for signed window coefficients can be
specified by two ordinary inequalities on the real axis. This allows
a separate correction on an initial interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSlacks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open RHContourMellinWindow (weight weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export KernelNodesWeighted (from_slacks)

variable (g : Grid) (μ : PTm 2)

def slacks (N x p C E K κ f W y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    let w := weight g (var 0) (Syn.shift x) (Syn.shift p) (Syn.shift C) (Syn.shift E)
      (Syn.shift K) (Syn.shift κ) (Syn.shift f)
    let r := inst2 μ (var 0) (Syn.shift y)
    positive r ⋏ canonical r ⋏ bounded r (Syn.shift W) (nodeDen g (Syn.shift x)) ⋏
      positive (qsub r w) ⋏ positive (qadd r w))

ipra_subst slacks [Syn.shift_subst,Syn.subst_shift]

theorem weights_of_slacks (N x p C E K κ f W y : PTm n)
    (h : Γ ⊢[PRAAx] slacks g μ N x p C E K κ f W y) :
    Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y := by
  unfold weights
  ipra_enter [hi] with [h]
  ipra_specialize h at (var 0) as row with [hi] using [slacks]
  ipra_rcases row as ⟨pr,cr,hr,upper,lower⟩
  exact from_slacks _ _ _ _ (unit_positive _) (qsub_canonical _ _) pr cr hr upper lower

#print axioms from_slacks
#print axioms weights_of_slacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSlacks
