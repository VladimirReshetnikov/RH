import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinDomination

/-! A positive majorant for signed window coefficients can be
specified by two ordinary inequalities on the real axis. This allows
a separate correction on an initial interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSlacks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalHorner (canonical qadd qzero)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open KernelNodesWeighted (relative_distance)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RHContourMellinDomination (weights)
open RHContourMellinWindow (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem from_slacks (w r W b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (cw : Γ ⊢[PRAAx] canonical w)
    (pr : Γ ⊢[PRAAx] positive r) (cr : Γ ⊢[PRAAx] canonical r)
    (hr : Γ ⊢[PRAAx] bounded r W b)
    (upper : Γ ⊢[PRAAx] positive (qsub r w)) (lower : Γ ⊢[PRAAx] positive (qadd r w)) :
    Γ ⊢[PRAAx] boundBy w r ⋏ bounded w W b := by
  have hp : Γ ⊢[PRAAx] positive (qsub (qadd qzero r) w) :=
    positive_congr (by ipra_gauss_eq) upper
  have hq : Γ ⊢[PRAAx] positive (qsub (qadd w r) qzero) :=
    positive_congr (by ipra_gauss_eq) lower
  have e : Γ ⊢[PRAAx] qsub w qzero ≐ w := by ipra_gauss_eq with [cw]
  have guard := relative_distance w qzero r _ _ (RationalArgmin.denominator_positive (fstT r))
    pr cr (positive_self_radius r pr cr).andE₂ hp hq
  exact .andI (.andI pr (bound_congr e (.eqRefl _) (.eqRefl _) guard))
    (bound_congr e (.eqRefl _) (.eqRefl _) (relative_distance w qzero r W b hb pr cr hr hp hq))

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
