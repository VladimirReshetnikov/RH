import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialShares

/-! Transfer integer near-power estimates on just the tail to the
positive coefficients used by the initial real disk. Every clock
guard and every parameter comparison is outside the row binder. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen sourceReady subst_sourceReady nearAt)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock)
open RHContourInitialShares (tail)
open RHContourMellinWindow (subst_nodeDen)
open RHContourRowBound (before)
open RHContourTailMargin (tailCoefficient)
open RHContourTailNode (stored centre at_node)
open RationalGaussianEmbedding (axis subst_axis)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

def near (M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶ nearAt g (var 0) (Syn.shift x))

def clock (x r : PTm n) := barrierClock (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x)) r

ipra_subst clock [subst_scalarAt,barrierClock,PrimeRemainderPositiveLaplaceBarrierAgreement.powerPrecision,
  PrimeRemainderPositiveLaplaceBarrierPower.powerCost,GaussianFastValueCut.subst_exponent]

ipra_subst RHContourTailNode.stored [centre,subst_scalarAt]

theorem transfer (M N x p C E κ f T r : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hoff : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hf : Γ ⊢[PRAAx] reciprocal f ≐ radiusPoint one (phi (scalarAt g.source.modulus x)))
    (hj : Γ ⊢[PRAAx] monus E C ≐ scalarAt g.nearOrder x)
    (hw : Γ ⊢[PRAAx] E ≐ succ (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x)))
    (hT : Γ ⊢[PRAAx] le one T) (hN : Γ ⊢[PRAAx] le N (panels g T x))
    (hu : Γ ⊢[PRAAx] le (clock g x r) (scalarAt g.barrierClock x))
    (hp : Γ ⊢[PRAAx] le r p) (hr : Γ ⊢[PRAAx] le (num 11*T) (two*unit r))
    (hκ : Γ ⊢[PRAAx] axis κ) (hc : Γ ⊢[PRAAx] distanceBounded κ (stored g x) one (unit r))
    (hn : Γ ⊢[PRAAx] near g M N x) :
    Γ ⊢[PRAAx] tail g M N x p C E tailCoefficient κ f := by
  unfold tail
  ipra_enter [hi,hm] with [hs,hoff,hf,hj,hw,hT,hN,hu,hp,hr,hκ,hc] using
    [subst_sourceReady,subst_scalarAt,phi,panels,subst_nodeDen,subst_clock,subst_axis,
      subst_stored,tailCoefficient]
  ipra_scope i sh Δ shifting [x,p,C,E,κ,f,T,r]
  have h := before g i T' x' hT hoff (le_trans hi hN)
  have ha := le_congr (.eqRefl _) (mul_comm _ _) (le_of_lt h)
  exact at_node g i x' p' C' E' κ' f' T' r' hs ((hn.allOpen.wk.wk.impE hi).impE hm)
    hf hj hw hT ha hu hp hr hκ hc

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailRows
