import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClocks

/-! # A conductor bound for the open-cell clock

Use the conductor including the twist in the root estimate. Both
factors and the source rank fit below the selected far cutoff, so
the fourth power costs at most sixteen powers of that cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open FinalLevelCofinalPower (piPrecision)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (fixedPlaces totalPlaceCount fixed_place_ratio radix_room)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff cofinal_cutoff_bounds field_count_fits)
open SpreadBesselScale (sourceRank)
open SpreadLinkFactors (numerator denominator)

theorem open_clock_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x (movingOrder t)
    let k := sourceRank x
    let R := conductor s.leftModulus x * s.twist
    let P := numerator (fieldDiscriminant s) f (rootScale s) (piStep s)
    let Q := denominator (rootScale s) (piStep s)
    [r.supplyGuard t] ⊢[PRAAx] le P (R*Q) ⋏ le (pw (num 8*k*R) (num 4)) b := by
  intro s x f b k R P Q
  have hd := field_of_supply r t hN
  have hf := (clocks_of_supply r t hN).andE₁.andE₁.andE₂.andE₂.andE₂.andE₁
  have price := SpreadLinkFactors.ratio (fieldDiscriminant s) f (rootScale s) R
    (piPrecision s x) (piStep s) hf hd.andE₁ hd.andE₂.andE₁ (Common.one_le_succ _)
    (FinalLevelPiBracket.precision_positive _) (le_add_right _ _)
  refine .andI price.andE₂.andE₂ ?_
  let j := movingOrder t
  let N := farCutoff s x j
  let a := (atNear s x j).geometry.scale
  let u := length (fixedPlaces s x j)
  have src := r.supply_sources t
  have large := r.supply_large t
  have floor : [r.supplyGuard t] ⊢[PRAAx] le (cutoffFloor s j) x := le_trans (le_add_right _ _) large
  have fit := fixed_place_ratio s x j floor (radix_room s x j large)
  have scales := selected_scale_separation s x j u (totalPlaceCount x) a one src.andE₁ src.andE₂
    floor fit.andE₁ (le_refl a) fit.andE₂ (le_refl one)
  ipra_rcases cofinal_guards s x j floor as ⟨_,_,_,_,ax,ha,_⟩
  have lower := le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax
  have hx := le_trans ha lower
  have xn := le_trans (le_base_pw (Common.one_le_succ (num 999999))) scales.andE₂.andE₁
  have eight : [r.supplyGuard t] ⊢[PRAAx] le (num 8) N := le_trans (by ipra_le!) (le_trans hx xn)
  have twist : [r.supplyGuard t] ⊢[PRAAx] le s.twist N :=
    le_trans (le_add_right _ _) (le_trans (field_count_fits s x j
      (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂)) (le_trans lower xn))
  have q := (cofinal_cutoff_bounds s x j src.andE₁ src.andE₂ large).andE₂.andE₂.andE₁
  have rank := (SpreadBesselScale.ranks x (le_trans (by ipra_le!) hx)).andE₂.andE₂.andE₂
  have pos : [r.supplyGuard t] ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  have small : [r.supplyGuard t] ⊢[PRAAx] le k (pw x (num 53)) := by
    ipra_le! with [rank,pos] using [k,SpreadBesselColumns.extra]
  have kn := le_trans small (le_trans (pw_le_pw_exp scales.andE₁ (by ipra_le!)) scales.andE₂.andE₁)
  have paid : [r.supplyGuard t] ⊢[PRAAx] le (num 8*k*R) (N*N*(N*N)) :=
    Common.mul_le_mul (Common.mul_le_mul eight kn) (Common.mul_le_mul q twist)
  have bound : [r.supplyGuard t] ⊢[PRAAx] le (pw (num 8*k*R) (num 4)) (pw N (num 16)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw (num 4) paid)
  exact le_trans bound (le_trans (pw_le_pw_exp (le_trans scales.andE₁ xn) (by ipra_le!))
    scales.andE₂.andE₂.andE₁)

#print axioms open_clock_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
