import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRH
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes

/-! Uniform separation from zero and one on the rectangle. For
1/2 ≤ X/S ≤ 3/4 and U/S ≥ 1, the weight f·s(s−1) has norm at least
1/8 if |f| ≥ 1. This cost is independent of the root lists, the
denominator of the marked rectangle and the final mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWeightLower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code normSq normSq_code)
open ContourJoinNodeClear (onContour)
open GaussianRationalHorner (ofGaussian ofGaussian_represents evaluate)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedHorizontalContourGeometry (point point_norm_sq centered)
open TubeMarksNodes (le_ad_left le_ad_right)
open WeightedContourRH (chartOrigin chart_point_centered)
open WeightedContourTables (weightTable weight_table_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem half (x S j U : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (two*x)) :
    Γ ⊢[PRAAx] lower (point x S j U) one two := by
  have h := le_congr (.eqRefl _) (point_norm_sq (Γ := Γ) x j U).eqSymm (le_add_right _ _)
  refine lower_from_representation _ _ _ _ _ hS Common.one_le_two (ofGaussian_represents _ _ hS) ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul hx hx)) (mul_le_mul_left _ h))

private theorem difference_norm (x S j U : PTm n) :
    Γ ⊢[PRAAx] normSq (code (⟨x,S⟩ : ZT n) (⟨j,U⟩ : ZT n)) ≐
      ad x S*ad x S+ad j U*ad j U := by
  have a := sq_nat (Γ := Γ) (⟨x,S⟩ : ZT n)
  have b := sq_nat (Γ := Γ) (⟨j,U⟩ : ZT n)
  rw [ZT.toZ_sq] at a b
  apply deriveNat
  rw [normSq_code,a,b]
  ipra_simps

theorem quarter (x S j U : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (sep : Γ ⊢[PRAAx] le S (num 4*ad x S) ⋎ le S (num 4*ad j U)) :
    Γ ⊢[PRAAx] lower (qsub (point x S j U) qone) one (num 4) := by
  let z := code (⟨x,S⟩ : ZT n) (⟨j,U⟩ : ZT n)
  have eq : Γ ⊢[PRAAx] ofGaussian z S ≐ qsub (point x S j U) qone := by
    ipra_gauss_eq with [hS] using [z,point]
  have norm := difference_norm (Γ := Γ) x S j U
  refine lower_congr eq (.eqRefl _) (.eqRefl _) (lower_from_representation _ _ _ _ _ hS
    (by ipra_pos) (ofGaussian_represents z S hS) ?_)
  ipra_cases sep as [hx,hj] with [norm]
  · have h := le_congr (.eqRefl _) norm.eqSymm (le_add_right _ _)
    exact le_congr (by ipra_ring) (.eqRefl _) (le_trans
      (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul hx hx)) (mul_le_mul_left _ h))
  · have h := le_congr (.eqRefl _) norm.eqSymm (le_add_left _ _)
    exact le_congr (by ipra_ring) (.eqRefl _) (le_trans
      (le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul hj hj)) (mul_le_mul_left _ h))

theorem separation (A S X U x j : PTm n)
    (hX : Γ ⊢[PRAAx] le (num 4*X) (num 3*S)) (hU : Γ ⊢[PRAAx] le S U)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] le (A*S) (num 4*ad x (A*S)) ⋎ le (A*S) (num 4*ad j (A*U)) := by
  have ax := mul_le_mul_left A hX
  have au := mul_le_mul_left A hU
  have leX : Γ ⊢[PRAAx] le (A*X) (A*S) := by ipra_le! with [ax]
  ipra_cases on.andE₂ as [v,h] with [leX,ax,au]
  · apply Prf.orI₁
    ipra_cases v as [l,r] with [leX,ax]
    · have eq := eq_add_of_le (le_congr l.eqSymm (.eqRefl _) leX)
      have gap := le_ad_left (le_congr eq (.eqRefl _) (le_refl _))
      ipra_le! with [l,ax,eq,gap]
    · have gap := le_ad_right (a := x) (b := A*S) (c := A*S)
        (le_congr (by ipra_ring) r.eqSymm (le_refl _))
      ipra_le! with [gap]
  · apply Prf.orI₂
    ipra_cases h as [b,t] with [au]
    · have gap := le_ad_left (a := j) (b := A*U) (c := A*U)
        (le_congr ((congrAdd b (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _) (le_refl _))
      ipra_le! with [au,gap]
    · have gap := le_ad_right (a := j) (b := A*U) (c := A*U)
        (le_congr (by ipra_ring) t.eqSymm (le_refl _))
      ipra_le! with [au,gap]

theorem weight_lower (f J A S X U x j : PTm n)
    (hf : Γ ⊢[PRAAx] lower f one one)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (left : Γ ⊢[PRAAx] le S (two*X)) (right : Γ ⊢[PRAAx] le (num 4*X) (num 3*S))
    (hU : Γ ⊢[PRAAx] le S U) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] lower (evaluate (weightTable f (chartOrigin J)) (centered J x (A*S) j (A*U)))
      one (num 8) := by
  have hAS := Common.one_le_mul _ _ hA hS
  have a := half x (A*S) j (A*U) hAS (by ipra_le! with [mul_le_mul_left A left,on.andE₁.andE₁])
  have b := quarter x (A*S) j (A*U) hAS (separation A S X U x j right hU on)
  have h := product_lower _ _ _ _ _ _ (le_refl _) (by ipra_pos) hf
    (product_lower _ _ _ _ _ _ Common.one_le_two (by ipra_pos) a b)
  have eq := chart_point_centered J x (A*S) j (A*U) hAS
  refine lower_congr ?_ (by ipra_ring) (by ipra_ring) h
  exact ((weight_table_evaluation _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (qmul_congr eq
      (GaussianRationalSyntheticDivision.qsub_congr eq (.eqRefl _))))).eqSymm

#print axioms half
#print axioms quarter
#print axioms separation
#print axioms weight_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWeightLower
