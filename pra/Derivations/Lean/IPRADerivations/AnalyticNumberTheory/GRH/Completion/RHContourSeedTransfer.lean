import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourDiskVariation

/-! Spend one bit of accuracy to move a comparison from a nearby
rounded vertex to a point of the shifted starting disk. The mesh
depends only on the local caps and the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeedTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AgreementChainModel (centreApart modelCap)
open ChartDictionaryAffine (centreCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open MetricTactics (bounded_sum_same)
open ModelGermPole (unit_succ)
open ModelGermWeighted (weightedSum)
open RHContourDiskVariation (rate polynomial model)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def resolution (F A Ru Rt M L p : PTm n) :=
  num 32*F+(rate F A+(rate F (modelCap Ru Rt one F M L)+two))*unit (succ (succ p))

ipra_subst resolution [modelCap]

private theorem move (x y x' y' a b c p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (paid : Γ ⊢[PRAAx] le ((a+c)*unit (succ (succ p))) b)
    (h : Γ ⊢[PRAAx] distanceBounded x x' a b) (k : Γ ⊢[PRAAx] distanceBounded y' y c b)
    (point : Γ ⊢[PRAAx] distanceBounded x' y' one (unit (succ (succ p)))) :
    Γ ⊢[PRAAx] distanceBounded x y one (unit (succ p)) := by
  have hd := unit_positive (Γ := Γ) (succ (succ p))
  have e : Γ ⊢[PRAAx] qadd (qsub x x') (qsub y' y) ≐ qsub (qsub x y) (qsub x' y') :=
    by ipra_gauss_eq
  have near : Γ ⊢[PRAAx] distanceBounded (qsub x y) (qsub x' y') (a+c) b :=
    bound_congr e (.eqRefl _) (.eqRefl _) (bounded_sum_same hb h k)
  have small := distance_radius_mono _ _ _ _ one _ hb hd
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) near
  exact distance_radius_mono _ _ _ _ _ _ hd (unit_positive _)
    (by ipra_le! with [unit_succ (Γ := Γ) (succ p)]) (norm_from_distance_same hd small point)

theorem at_offset (P d c K rb κ f r0 Ru Rt F A M L b p v w : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le (resolution F A Ru Rt M L p) b)
    (len : Γ ⊢[PRAAx] length P ≐ succ d)
    (major : Γ ⊢[PRAAx] centreCap P c one (two*F) A one)
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (cap : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c one (two*F) L one)
    (cv : Γ ⊢[PRAAx] canonical v) (cw : Γ ⊢[PRAAx] canonical w)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) (hw : Γ ⊢[PRAAx] bounded w one (num 16*F))
    (step : Γ ⊢[PRAAx] distanceBounded w v (num 4) b)
    (point : Γ ⊢[PRAAx] distanceBounded (evaluate P (qadd c w))
      (weightedSum K rb κ f r0 Ru Rt (qadd c w)) one (unit (succ (succ p)))) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qadd c v))
      (weightedSum K rb κ f r0 Ru Rt (qadd c v)) one (unit (succ p)) := by
  have mesh : Γ ⊢[PRAAx] le (num 32*F) b := le_trans (le_add_right _ _) hb
  have hb' : Γ ⊢[PRAAx] le one b := by ipra_le! with [hF,mesh]
  have near : Γ ⊢[PRAAx] distanceBounded (qadd c w) c one (num 16*F) :=
    bound_congr (by ipra_gauss_eq with [cw]) (.eqRefl _) (.eqRefl _) hw
  have inc : Γ ⊢[PRAAx] distanceBounded (qadd c v) (qadd c w) (num 4) b :=
    bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hb' step)
  exact move _ _ _ _ _ b _ p hb' (le_trans (le_add_left _ _) hb)
    (polynomial _ _ _ _ _ _ _ _ hF mesh len (qadd_canonical _ _) (qadd_canonical _ _) major near inc)
    (model K rb κ f r0 Ru Rt c v w F M L b hF mesh far res cap cv cw hv hw step) point

#print axioms at_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSeedTransfer
