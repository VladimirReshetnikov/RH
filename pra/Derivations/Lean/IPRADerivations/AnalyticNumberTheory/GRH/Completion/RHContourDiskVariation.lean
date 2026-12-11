import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneVariation

/-! A local Lipschitz estimate for the two sides of the shifted seed.
The rational model is compared to a Taylor polynomial only inside
this proof. The resulting variation bound uses the disk cap, with
no reference to either polynomial degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AgreementChainModel (centreApart modelCap)
open ChartDictionaryAffine (centreCap centre_cap_at centre_cap_of_disk)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (canonical evaluate qzero qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr translated translation_evaluation)
open ModelGermWeighted (weightedSum modelGerm model_germ model_approximation_at)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle)
open PrimeWindowNearOneDerivativeBound (circle_point)
open PrimeWindowNearOneVariation (difference_from_circle)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem circle (P d c z S A : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (len : Γ ⊢[PRAAx] length P ≐ succ d) (cap : Γ ⊢[PRAAx] centreCap P c one S A one)
    (near : Γ ⊢[PRAAx] distanceBounded z c one (two*S)) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P d z) (radiusPoint one (two*S)) A one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hS,len,cap,near]
  ipra_scope w sh Δ shifting [P,d,c,z,S,A]
  let t := qmul (radiusPoint one (two*S')) w
  have inside := circle_point z' w c' S' hS near hw
  have read : Δ ⊢[PRAAx] qadd c' (qsub (qadd z' t) c') ≐ qadd z' t := by ipra_gauss_eq
  exact bound_congr ((evaluate_congr (.eqRefl _) read).eqTrans
      (translation_evaluation P' d' z' t len).eqSymm) (.eqRefl _) (.eqRefl _)
    (centre_cap_at _ _ _ _ _ _ _ cap inside)

def rate (F A : PTm n) := num 8*((two*(two*F))*A)*num 4
ipra_subst rate

theorem polynomial (P d c z w F A b : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le (num 32*F) b)
    (len : Γ ⊢[PRAAx] length P ≐ succ d)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (cap : Γ ⊢[PRAAx] centreCap P c one (two*F) A one)
    (near : Γ ⊢[PRAAx] distanceBounded z c one (num 16*F))
    (step : Γ ⊢[PRAAx] distanceBounded w z (num 4) b) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate P z) (rate F A) b := by
  have hD := Common.one_le_mul _ _ Common.one_le_two hF
  have hR := Common.one_le_mul _ _ Common.one_le_two hD
  have h16 : Γ ⊢[PRAAx] le one (num 16*F) := by ipra_pos with [hF]
  have hb' : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb,hF]
  exact difference_from_circle _ _ _ _ _ _ _ _ len hz hw hR hb' step (by ipra_le! with [hb])
    (circle P d c z _ A hD len cap
      (distance_radius_mono _ _ _ _ _ _ h16 hR (by ipra_le!) near))

theorem model (K rb κ f r0 Ru Rt c v w F M L b : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le (num 32*F) b)
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (cap : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c one (two*F) L one)
    (cv : Γ ⊢[PRAAx] canonical v) (cw : Γ ⊢[PRAAx] canonical w)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*F)) (hw : Γ ⊢[PRAAx] bounded w one (num 16*F))
    (step : Γ ⊢[PRAAx] distanceBounded w v (num 4) b) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c w))
      (weightedSum K rb κ f r0 Ru Rt (qadd c v)) (rate F (modelCap Ru Rt one F M L)+two) b := by
  let D := length Ru*(two*F)+length Rt*(two*F)+M*(two*F)
  let d := succ (D*b)
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ _
  have hb' : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb,hF]
  have hD := Common.one_le_mul _ _ Common.one_le_two hF
  have h16 : Γ ⊢[PRAAx] le one (num 16*F) := by ipra_pos with [hF]
  ipra_rcases model_germ K rb κ f r0 Ru Rt c d one F M L (le_refl _) hF hd far.andE₁
    far.andE₂.andE₁ far.andE₂.andE₂ res cap as ⟨len,_,approx,major⟩
  let G := modelGerm K rb κ f r0 Ru Rt c d
  have zero : Γ ⊢[PRAAx] bounded qzero zero (two*F) :=
    bounded_radius_mono _ zero one _ _ (le_refl _) hD (by ipra_le!) (by ipra_bound_arith)
  have gcap := centre_cap_of_disk G qzero one _ _ _ _ one hD zero (by ipra_le!) major
  have near : Γ ⊢[PRAAx] distanceBounded v qzero one (num 16*F) :=
    bound_congr (by ipra_gauss_eq with [cv]) (.eqRefl _) (.eqRefl _) hv
  have change := polynomial _ _ _ v w F _ b hF hb len cv cw gcap near step
  have point (z : PTm n) (hz : Γ ⊢[PRAAx] bounded z one (num 16*F)) :
      Γ ⊢[PRAAx] distanceBounded (weightedSum K rb κ f r0 Ru Rt (qadd c z)) (evaluate G z) one b := by
    have paid := RationalClosure.succ_le_two_pow (Γ := Γ) (succ d)
    exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ (le_refl _) (unit_positive _))
      hb' (by ipra_le! with [paid] using [d,D,unit])
      (model_approximation_at _ _ _ _ _ _ _ _ _ _ _ _ _ z approx
        (bounded_radius_mono _ _ _ _ _ h16 hD (by ipra_le!) hz))
  ipra_metric_chain [point w hw,change,distance_symmetric _ _ _ _ hb' (point v hv)]

#print axioms polynomial
#print axioms model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourDiskVariation
