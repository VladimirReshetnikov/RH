import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailParameters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! The integer estimate can use its own centre numerators and
observation clock. These four grid fields never enter the signed
Mellin weights, the logarithms or the panel count. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrimeRemainderDyadicLaplaceQuadrature (Grid sourceReady)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock)
open RHContourInitialShares (tail)
open RHContourQuery (base fixed lift lifted)
open RHContourShortGrid (read clock_paid)
open RHContourTailMargin (tailCoefficient)
open RHContourTailNode (stored)
open RHContourTailParameters (order precision)
open RHContourTailRows (near clock)
open RHContourTubeMarks (C E)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {Γ : List (Fm PTm 1)}

abbrev x := base (var 0 : PTm 1)

theorem at_base (F : PTm 1) : Γ ⊢[PRAAx] scalarAt (lift F) x ≐ F := by
  have h := lifted (Γ := Γ) F (var 0 : PTm 1) zero zero
  rw [DecayGridConcrete.scalarAt_var] at h
  exact h

theorem fixed_source (q d b m e : PTm 1) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sourceReady (fixed q d b m e) x := by
  have observed := read (Γ := Γ) (lift q) (lift d) (lift b) (lift m) (lift e) x
  ipra_rcases observed as ⟨_,v,p,_,mesh,_⟩
  unfold sourceReady
  ipra_split!
  · exact le_congr v.eqSymm p.eqSymm (le_trans (le_add_right _ _) (clock_paid _ _ _ _ _))
  · exact le_congr (.eqRefl _) (at_base q).eqSymm hq
  · change Γ ⊢[PRAAx] le one (scalarAt one x)
    simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    exact le_refl _
  · exact mesh.eqTrans (congrMul (.eqRefl _) (congrAp2 powF p.eqSymm (.eqRefl _)))

variable (g : Grid) (T L A B : PTm 1)

def observe : Grid := { g with
  nearOrder := lift (order T)
  centerPos := lift A
  centerNeg := lift B
  barrierClock := lift (barrierClock (order T+succ (order T)) (precision L)) }

theorem transfer (q M N p κ : PTm 1)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hoff : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hq : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (hT : Γ ⊢[PRAAx] le one T) (hN : Γ ⊢[PRAAx] le N (panels g (unit L) x))
    (hp : Γ ⊢[PRAAx] le (precision L) p) (hκ : Γ ⊢[PRAAx] axis κ)
    (hc : Γ ⊢[PRAAx] distanceBounded κ (stored (observe g T L A B) x) one (unit (precision L)))
    (hn : Γ ⊢[PRAAx] near (observe g T L A B) M N x) :
    Γ ⊢[PRAAx] tail g M N x p (C T) (E T) tailCoefficient κ (naturalPoint (succ (count q))) := by
  let u := observe g T L A B
  have readOrder : Γ ⊢[PRAAx] scalarAt u.nearOrder x ≐ order T := at_base _
  have readClock : Γ ⊢[PRAAx] scalarAt u.barrierClock x ≐
      barrierClock (order T+succ (order T)) (precision L) := at_base _
  ipra_rcases RHContourTailParameters.exponents T hT as ⟨hj,hw⟩
  refine RHContourTailRows.transfer u M N x p (C T) (E T) κ _ (unit L) (precision L)
    hs hoff ?_ (hj.eqTrans readOrder.eqSymm) ?_ (unit_positive _) hN ?_ hp
    (RHContourTailParameters.allowance L) hκ hc hn
  · change Γ ⊢[PRAAx] _ ≐ GaussianDominantPairAlgebra.radiusPoint one
      (LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi (scalarAt g.source.modulus x))
    ipra_rw [hq]
    exact RHContourTailParameters.normalization q (le_congr (.eqRefl _) hq hs.andE₂.andE₁)
  · ipra_rw [readOrder]
    exact hw
  · unfold clock
    ipra_rw [readClock,readOrder]
    exact le_refl _

#print axioms fixed_source
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailGrid
