import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselScale

/-! Discharge the size and rank hypotheses for the Bessel degree
at the original near and far cutoffs. No prime witness is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselCofinal

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SpreadBesselScale (sourceRank halfGap)
open SpreadBesselColumns (extra)
open SpreadLinkRatio (lifts wide)
open SpreadLinkChosenPrime (rank near_rank)

private theorem sizes {n : ℕ} {Γ : List (Fm PTm n)} (x N b : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 32) x)
    (far : Γ ⊢[PRAAx] le (pw x (num 1000000)) N)
    (base : Γ ⊢[PRAAx] le (pw N (num 1000000)) b) :
    Γ ⊢[PRAAx] le (num 9) b ⋏ le (pw two (num 32)) b ⋏ le (num 32) x ⋏
      le (pw x (num 53)) (offWeight x N b) ⋏ le (offWeight x N b) b := by
  have hp : Γ ⊢[PRAAx] le one x := by ipra_le! with [hx]
  have xn := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have np := le_trans hp xn
  have n53 : Γ ⊢[PRAAx] le (pw x (num 53)) N :=
    le_trans (pw_le_pw_exp hp (by ipra_le!)) far
  have nb : Γ ⊢[PRAAx] le (N*N) b :=
    le_trans (by ipra_pow_le with [np]) base
  have lo := SpreadBesselScale.weight x N b hp n53 nb
  have hi : Γ ⊢[PRAAx] le (offWeight x N b) b := by
    apply Common.mul_cancel_le np
    exact le_trans (Division.mul_quo_le (Common.pos_of_one_le np)) (mul_le_mul_right b xn)
  have cap := le_trans lo hi
  have nine := le_trans (le_trans hx (le_base_pw (Common.one_le_succ (num 52)))) cap
  have binary : Γ ⊢[PRAAx] le (pw two (num 32)) (pw x (num 53)) :=
    le_trans (pw_le_pw (num 32) (by ipra_le! with [hx])) (pw_le_pw_exp hp (by ipra_le!))
  exact .andI (le_trans (by ipra_le!) nine)
    (.andI (le_trans binary cap) (.andI hx (.andI lo hi)))

variable {Γ : List (Fm PTm 1)}

theorem base (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let b := cofinalBase s x t
    let w := offWeight x (farCutoff s x t) b
    Γ ⊢[PRAAx] le (num 9) b ⋏ le (pw two (num 32)) b ⋏ le (num 32) x ⋏
      le (pw x (num 53)) w ⋏ le w b := by
  intro b w
  let a := (atNear s x t).geometry.scale
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have scales := selected_scale_separation s x t u c a one srcF srcG floor ratio.andE₁
    (le_refl a) ratio.andE₂ (le_refl one)
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have hx := le_trans ha (le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax)
  exact sizes x (farCutoff s x t) b (le_trans (by ipra_le!) hx)
    scales.andE₂.andE₁ scales.andE₂.andE₂.andE₁

theorem ranks (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let b := cofinalBase s x t
    let w := offWeight x (farCutoff s x t) b
    let k := sourceRank x
    let ρ := rank (nearRank x)
    Γ ⊢[PRAAx] le (succ ρ) b ⋏ wide k (lifts ρ) ⋏ le one k ⋏ le one w ⋏ le w b ⋏
      le (two*lifts ρ*extra k (lifts ρ) (halfGap x)) w := by
  intro b w k ρ
  ipra_rcases base s x t srcF srcG large as ⟨_,_,hx,lo,hi⟩
  ipra_rcases SpreadBesselScale.ranks x hx as ⟨mx,hk,wide',cost⟩
  have e : Γ ⊢[PRAAx] nearRank x ≐ lifts ρ := near_rank x (le_trans (by ipra_le!) hx)
  have xw := le_trans (le_base_pw (Common.one_le_succ (num 52))) lo
  have rm : Γ ⊢[PRAAx] le (succ ρ) (nearRank x) := le_congr (.eqRefl _) e.eqSymm
    (by unfold lifts; ipra_le!)
  have hw := le_trans (le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 32)) hx) xw
  have paid := le_trans cost lo
  ipra_rw [e] at wide' using [SpreadLinkRatio.subst_wide]
  ipra_rw [e] at paid using [SpreadBesselColumns.subst_extra]
  exact .andI (le_trans rm (le_trans mx (le_trans xw hi)))
    (.andI wide' (.andI hk (.andI hw (.andI hi paid))))

#print axioms base
#print axioms ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselCofinal
