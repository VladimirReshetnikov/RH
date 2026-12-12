import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealIndex

/-! Run the real path on the same mesh as the ordinary query.
A longer arithmetic source may be supplied for the real weights.
Only its rows in the shorter complex window need comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open RHContourMellinSlacks (slacks)
open RHContourQueryWeights (radius)
open RHContourRealBound (disks)
open RHContourRealIndex (indexed)
open RHContourRealPath (steps)
open RHContourRealShares (shares signs natural_factor)
open RHContourRowBound (constant)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P : PTm 1)

def duration := steps W r.w.C r.w.E D
def finalFloor := RHContourRealProgram.floor W r.w.E D c
def kernelFloor := RHContourRealProgram.kernel W r.w.E D c (r.duration W D) P
def realGrid := RHContourRealProgram.grid W r.w.E D c (r.duration W D) P
  (scalarAt r.grid.gridClock x) r.p

def majorant (g : Grid) := indexed (shares g) r.payload

def diskTest (g : Grid) (G : PTm 3) (A : PTm 1) :=
  disks (r.realGrid W D c P) (r.majorant g) c G (r.duration W D) P (var 0) A

theorem scheduled_at (R : PTm 1) (g : Grid) (G : PTm 3) (A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hR : Γ ⊢[PRAAx] le R (RHContourShortCosts.weight r.C r.l))
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (rows : Γ ⊢[PRAAx] slacks r.grid (shares g) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      R r.payload)
    (test : Γ ⊢[PRAAx] r.diskTest W D c P g G A) :
    Γ ⊢[PRAAx] r.rule.covers r.N r.y := by
  have bounds := r.rule.geometry r.N r.y hN
  have hE : Γ ⊢[PRAAx] le one r.w.E := bounds.andE₁
  have left : Γ ⊢[PRAAx] le r.w.C r.w.E := bounds.andE₂.andE₂.andE₁
  let a := scalarAt r.grid.gridClock x
  let T := r.duration W D
  have route := RHContourRealProgram.route W r.w.E D c T P a r.p r.w.C hw hE hd left
  have clocks := RHContourRealProgram.funded W r.w.E D c T P a r.p hw hE hd hP hk
  refine r.cover_of_rows_at R (r.realGrid W D c P) (r.majorant g) (var 0) c G W D P A hN hc hR cap
    route ?_ ?_ ?_ hl hp clocks ?_ ?_ test
  · unfold nodeDen
    rw [scalarAt_var]
    exact .eqRefl _
  · rw [scalarAt_var]
    change Γ ⊢[PRAAx] scalarAt zero x ≐ zero
    simp only [scalarAt,PTm.subst_zero]
    exact .eqRefl _
  · rw [scalarAt_var]
    exact .eqRefl _
  · rw [majorant,RHContourRealIndex.positive]
    exact signs g _ x r.p r.w.C r.w.E r.K r.κ r.w.f hK hκ
      (natural_factor (GeneratedExponentTables.count OrdinaryInvolutionLogEulerRows.modulus))
  · rw [majorant,RHContourRealIndex.compare]
    exact rows

theorem scheduled (g : Grid) (G : PTm 3) (A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hC : Γ ⊢[PRAAx] le (constant r.K r.κ) r.C)
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p)
    (hP : Γ ⊢[PRAAx] le (r.finalFloor W D c) P)
    (hk : Γ ⊢[PRAAx] le (r.kernelFloor W D c P) r.p)
    (rows : Γ ⊢[PRAAx] slacks r.grid (shares g) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (radius r.K r.κ r.l) r.payload)
    (test : Γ ⊢[PRAAx] r.diskTest W D c P g G A) :
    Γ ⊢[PRAAx] r.rule.covers r.N r.y :=
  r.scheduled_at W D c P _ g G A hN hK hκ hc (RHContourQueryWeights.fits _ _ _ _ hC)
    cap hw hd hl hp hP hk rows test

#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
