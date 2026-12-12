import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailRange

/-! On the initial real window only a finite prefix of the signed
table needs correction. The hypothesis is now an integer estimate
on the long arithmetic source, with no panel indices. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open NearRowsNodes (cutoffRange)
open PrimeRemainderDyadicLaplaceQuadrature (nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourInitialShares (tail from_tail)
open RHContourInitialSplit (agree)
open RHContourMellinWindow (weightBody)
open RHContourRealIndex (indexed)
open RHContourRealLength (contained)
open RHContourTailMargin (tailCoefficient)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P j : PTm 1)

private theorem three (a b : PTm 1) : Γ ⊢[PRAAx] le (num 3) (a+succ (two+b)) := by ipra_le!

private theorem prefix_bound (a b J K : PTm 1) (eq : Γ ⊢[PRAAx] a ≐ b)
    (low : Γ ⊢[PRAAx] le J K) :
    Γ ⊢[PRAAx] le (pred (unit J)*a) (unit K*b) := by
  have h : Γ ⊢[PRAAx] le (pred (unit J)) (unit J) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive J)).eqSymm (le_succ_self _)
  exact Common.mul_le_mul (le_trans h (unit_monotone low)) (le_congr (.eqRefl _) eq (le_refl _))

theorem tail_at_panel (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hk : r.K = tailCoefficient) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hj : Γ ⊢[PRAAx] le j (r.initialLevel W D c P)) :
    let L := r.initialLength W D c P
    let g := r.realGrid W D c P
    let h := r.longGrid L
    let I := panels h (unit j) x
    let N := RHContourInitialPrime.count g (r.initialLevel W D c P) (var 0)
    (Γ ⊢[PRAAx] le (RHContourTailParameters.precision L) r.p) →
    (Γ ⊢[PRAAx] cutoffRange (r.observation L) (unit j) (unit L) x) →
    (Γ ⊢[PRAAx] le I N ⋏ tail h I N x r.p r.w.C r.w.E r.K r.κ r.w.f) := by
  intro L g h I N hp bounds
  have mesh : Γ ⊢[PRAAx] nodeDen h x ≐ nodeDen g (var 0) := by
    unfold nodeDen
    rw [scalarAt_var]
    exact .eqRefl _
  have enough : Γ ⊢[PRAAx] le N (panels h (unit L) x) :=
    contained g h c (r.duration W D) P (var 0) x L mesh (le_add_left _ _)
  have off : Γ ⊢[PRAAx] scalarAt zero x ≐ zero := by
    simp only [scalarAt,PTm.subst_zero]
    exact .eqRefl _
  have near := RHContourTailRange.transfer (r.observation L) N x (unit j) (unit L)
    (unit_positive _) (unit_positive _) off (r.long_cutoff L) enough bounds
  have pos := r.positive_tail L I N hN hk hκ enough hp (three _ _) near
  exact .andI (prefix_bound _ _ _ _ mesh hj) pos

theorem tail_agreement (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hk : r.K = tailCoefficient) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hj : Γ ⊢[PRAAx] le j (r.initialLevel W D c P)) :
    let L := r.initialLength W D c P
    let g := r.realGrid W D c P
    let h := r.longGrid L
    let I := panels h (unit j) x
    let N := RHContourInitialPrime.count g (r.initialLevel W D c P) (var 0)
    (Γ ⊢[PRAAx] le (RHContourTailParameters.precision L) r.p) →
    (Γ ⊢[PRAAx] cutoffRange (r.observation L) (unit j) (unit L) x) →
    (Γ ⊢[PRAAx] le I N ⋏ agree (r.majorant h) (indexed (weightBody h) r.payload) I N (var 0)) := by
  intro L g h I N hp bounds
  ipra_rcases r.tail_at_panel W D c P j hN hk hκ hj hp bounds as ⟨hI,pos⟩
  exact .andI hI (from_tail h I N x r.p r.w.C r.w.E r.K r.κ r.w.f
    r.payload (.eqRefl _) pos)

#print axioms tail_at_panel
#print axioms tail_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
