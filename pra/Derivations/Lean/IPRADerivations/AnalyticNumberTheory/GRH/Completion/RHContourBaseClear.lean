import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeMarks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourThreeSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-! A stronger clearance at the centre of the right side. The
retained and principal margins apply directly to the physical point
2, so this lower bound does not require a second series of marks. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourBaseClear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open ContourJoinNodeClear (onContour)
open FarRightSums (untwistedRoots rootsF levelData subst_levelData ordinals untwisted_block)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GeneratedExponentTables (count subst_count)
open JoinNoGoOrder (lower_mono)
open MarginFamilyCharacters (subst_ordinals)
open RetainedHorizontalContourGeometry (centered)
open RetainedPrincipalLeftBinMark (principalRoots)
open RHContourChartPoles (pole coordinates)
open RHContourRightMargin (scale point positive retained principal)
open RHContourThreeSides (base base_at)
open RHContourTube (outside exterior_distance)
open RHContourTubeMarks (C E S)
open TubeMarksNodes (factorsApart)
open VerticalSchemaLists (apart_congr apart_append apart_mono blocksApart fold_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_node (D : PTm n) :
    Γ ⊢[PRAAx] onContour one D D zero (two*(one*D)) (one*zero) :=
  .andI (.andI (by ipra_le!) (.andI (le_refl _) (by ipra_le!))) (.orI₁ (.orI₂ (.eqRefl _)))

theorem pole_at_base (J T D : PTm n) (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le (num 8) D) :
    Γ ⊢[PRAAx] lower (qsub (base J) (pole J (C T) (E T))) two D := by
  let r := pole J (C T) (E T)
  have hE : Γ ⊢[PRAAx] le one (E T) := by ipra_pos with [hT] using [E]
  have e := (coordinates J (C T) (E T) r hE (.eqRefl _)).andE₁
  have fit : Γ ⊢[PRAAx] le (num 4*C T+E T) (num 4*E T) := by ipra_le! with [hT] using [C,E]
  have out : Γ ⊢[PRAAx] outside J (num 4) (num 4) zero r := by
    refine .orI₁ (.orI₁ (Common.mul_cancel_le hE ?_))
    ipra_le! with [e,mul_le_mul_right (rawDen r) fit]
  have far := exterior_distance J (num 4) (num 4) zero r _ _ _ (by ipra_pos) (le_refl _) out (right_node _)
  have eq := base_at (Γ := Γ) J one (num 4) zero (le_refl _) (by ipra_pos)
  exact lower_mono _ _ _ _ _ (by ipra_pos) (le_trans (by ipra_pos) hD)
    (lower_congr (qsub_congr eq.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _) far) (by ipra_le! with [hD])

theorem at_base {R z J F : PTm n} (e : Γ ⊢[PRAAx] base J ≐ z)
    (h : Γ ⊢[PRAAx] factorsApart R z one F) :
    Γ ⊢[PRAAx] factorsApart R (base J) one F := by
  ipra_transport h with [e.eqSymm]

theorem untwisted (q J k L D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hD : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (two*scale q J) D) :
    Γ ⊢[PRAAx] factorsApart (append (untwistedRoots q J k) (principalRoots q J L)) (base J) two D := by
  let H := J+num 8
  have e : Γ ⊢[PRAAx] base J ≐ point J one (one*H) := by
    refine Prf.eqTrans ?_ (FarRightPrincipalChart.centered_vertex J (two*one) one (one*H) H (le_refl _))
    ipra_gauss_eq using [base,centered]
  have v : Γ ⊢[PRAAx] le (one*H) (two*(one*H)) := by ipra_le!
  refine apart_mono _ _ one _ two _ (positive q J) hD (by ipra_le! with [cost]) (at_base e ?_)
  refine apart_append _ _ _ _ _ ?_ (principal q J L one (one*H) hq hL (le_refl _) v)
  refine fold_apart rootsF (ordinals (count q)) (levelData q J k) (count q) _ _ _ ?_
  unfold blocksApart
  ipra_enter [ho] with [hq,hk] using [subst_ordinals,subst_levelData,subst_count,scale,point,H]
  have eq := untwisted_block _ (Syn.shift J) (Syn.shift k) (var 0) ho
  exact apart_congr _ _ _ eq.eqSymm (retained (Syn.shift q) (var 0) (Syn.shift J) (Syn.shift k) one (one*(Syn.shift J+num 8)) hq ho hk (le_refl _) (by ipra_le!))

theorem room (T M : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (two*succ M) (S T M) :=
  mul_le_mul_right _ (by ipra_le! with [hT] using [E])

#print axioms pole_at_base
#print axioms untwisted
#print axioms room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourBaseClear
