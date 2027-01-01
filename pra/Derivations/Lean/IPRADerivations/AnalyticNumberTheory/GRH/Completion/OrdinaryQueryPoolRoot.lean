import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePick

/-! # Reading a generator label on the fixed field's solver grid

The observed trace relation recovers the normalized polynomial defining
the fixed field. Thus the root selected for a generator label belongs to
the same sample list used to evaluate the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorProduct (pick)
open TerminalGeneratorSchedule (charge resolution)
open TerminalLatticeSample (choose_root generator)
open TerminalLatticeSource (gap integers observed observed_agreement radius traceCost)
open TerminalTraceGram renaming Data → TraceData

theorem pool_root {Γ : List (Fm PTm 1)} (y y' : PoolSide) (d : TraceData 1) (F r T μ p S i : PTm 1)
    (hm : Γ ⊢[PRAAx] le one d.degree) (int : Γ ⊢[PRAAx] integers F d.degree)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F d.degree) (ht : Γ ⊢[PRAAx] lt two T)
    (fine : Γ ⊢[PRAAx] le (traceCost F d.degree T) μ)
    (hd : Γ ⊢[PRAAx] le (charge d.degree (radius F d.degree) (divisor (gap F d.degree)) p) T)
    (hs : Γ ⊢[PRAAx] le (TerminalGeneratorProduct.demand d.degree (radius F d.degree)
      (divisor (gap F d.degree)) (resolution (divisor (gap F d.degree)) p)) S)
    (hi : Γ ⊢[PRAAx] lt i d.degree) :
    let H := radius F d.degree
    let Q := divisor (gap F d.degree)
    let Z := (fixedField y y' d F r).sampleList S
    let A := observed F d.degree μ
    let j := pick A Z d.degree (resolution Q p) i
    Γ ⊢[PRAAx] lt j d.degree ⋏
      TerminalGeneratorProjection.query A d.degree H Q T i (entry Z j) (resolution Q p) := by
  have h := generator F d.degree T μ hm int rank (le_trans (Common.one_le_succ _) ht) fine
  have eq := (observed_agreement F d.degree μ hm int rank).andE₂
  have same : Γ ⊢[PRAAx] TerminalGeneratorProduct.roots (observed F d.degree μ) d.degree S ≐
      GaussianExactMonicSampleBounds.samples
        (TerminalGeneratorMonic.input (TerminalLatticeCyclic.normalized F d.degree) d.degree) d.degree S := by
    unfold TerminalGeneratorProduct.roots TerminalGeneratorProduct.polynomial
    ipra_rw [eq]
  exact choose_root _ _ _ _ _ T p S i h hd hs same hi

#print axioms pool_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
