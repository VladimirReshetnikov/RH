import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow

/-! A single fixed dyadic grid suffices for the shifted seed and the
contour length equation. Its source, clocks and cutoff are all fixed
before entering the disk binder. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSeed

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal qone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourChartPoles (pole)
open RHContourLaplaceSeed (denominator)
open RHContourMellinWindow (value polynomial weightBody data)
open RHContourSeed (seed)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open WeightedContourNode (windowTable chartModel)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

def samples (J H S N d x p C E K κ f Ru Rt t : PTm n) : Fm PTm n :=
  .all (bounded (var 0) one (num 16*Syn.shift S) ⟶
    let z := qadd (rightCentre (Syn.shift J) (Syn.shift S)) (var 0)
    distanceBounded (chartModel (Syn.shift K) (pole (Syn.shift J) (Syn.shift C) (Syn.shift E))
      (Syn.shift κ) (Syn.shift f) (chartOrigin (Syn.shift J)) (Syn.shift Ru) (Syn.shift Rt) z)
      (value g (Syn.shift N) (Syn.shift d) (Syn.shift x) (Syn.shift p) (Syn.shift C) (Syn.shift E)
        (Syn.shift K) (Syn.shift κ) (Syn.shift f) (chartOrigin (Syn.shift J)) z)
      one (denominator (Syn.shift J) (Syn.shift H) (Syn.shift f) (Syn.shift t)))

ipra_subst samples [Syn.shift_subst,Syn.subst_shift,rightCentre,base,pole]

theorem seed_of_samples (J H S N d x p C E K κ f Ru Rt t : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (h : Γ ⊢[PRAAx] samples g J H S N d x p C E K κ f Ru Rt t) :
    let Pw := polynomial g d N x p C E K κ f (chartOrigin J)
    Γ ⊢[PRAAx] seed (windowTable Pw d f (chartOrigin J)) K (pole J C E) κ f
      (chartOrigin J) Ru Rt (rightCentre J S) S t := by
  apply RHContourLaplaceSeed.seed_of_samples (weightBody g) (RHContourMellinWindow.logBody g) J H S N d
    (data x p C E K κ f) (qsub (chartOrigin J) qone) K C E κ f Ru Rt t hS hE hC hf
  simpa only [RHContourLaplaceSeed.samples,samples,RHContourLaplaceWindow.value,value,RHContourMellinWindow.body,
    RHContourMellinWindow.rowData,Syn.shift,RHContourMellinWindow.subst_data,
    GaussianRationalMetric.subst_qsub,WeightedContourRH.subst_chartOrigin,
    GaussianRationalReciprocal.subst_qone] using h

#print axioms seed_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinSeed
