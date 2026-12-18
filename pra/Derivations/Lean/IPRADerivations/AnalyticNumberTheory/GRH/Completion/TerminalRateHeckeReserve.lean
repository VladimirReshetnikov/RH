import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairCofinal

/-! # Room for the inverse ratios at the chosen denominator

The far cutoff is small enough to pay for a ramified pair. The same
argument covers the fixed multiplier of a main pair, including one
extra numerator unit to allow rounding up after division by the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve
open private rank_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rank_far (x r k N b : PTm n)
    (hx : Γ ⊢[PRAAx] le one x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hk : Γ ⊢[PRAAx] le k (succ r))
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le (pw N (num 6)) b) :
    Γ ⊢[PRAAx] le (k*N) (num 4*b) := by
  have cap : Γ ⊢[PRAAx] le k (num 4*pw N (num 5)) := by
    ipra_le! with [hk,hr,pw_le_pw (num 5) hN,pw_one_le hx (num 5)]
  exact le_trans (le_congr (.eqRefl _) (mul_assoc _ _ _) (mul_le_mul_right N cap))
    (mul_le_mul_left (num 4) (le_congr (pw_succ N (num 5)) (.eqRefl _) hb))

private theorem cover (K T ℓ f m k b x N : PTm n)
    (hd : Γ ⊢[PRAAx] le one (K*m)) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (ht : Γ ⊢[PRAAx] le one T)
    (hn : Γ ⊢[PRAAx] le (pw x (num 34)) N) (hx : Γ ⊢[PRAAx] le one x)
    (hm : Γ ⊢[PRAAx] le m x) (hm₂ : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hr : Γ ⊢[PRAAx] le (k*N) (num 4*b))
    (paid : Γ ⊢[PRAAx] le (K*(num 100*f*(x*b))) ℓ) :
    let β := budget K T m k ℓ
    Γ ⊢[PRAAx] le (num 10*N*T) β ⋏ le (T*f*m*b+k*(num 3*pw x (num 34)*T+one)) (k*β) := by
  intro β
  have high : Γ ⊢[PRAAx] le (K*m*(T*f*m*b+k*(num 11*N*T))) (T*ℓ) := by
    ipra_le! with [mul_le_mul_left T paid,mul_le_mul_left (K*f*T*b) hm₂,
      mul_le_mul_left (K*T) (Common.mul_le_mul hm hr),mul_le_mul_left (K*T*x*b) hf]
  have lo : Γ ⊢[PRAAx] le one (N*T) :=
    Common.one_le_mul _ _ (le_trans (pw_one_le hx _) hn) ht
  have step : Γ ⊢[PRAAx] le (T*ℓ) (K*m*k*succ β) :=
    le_of_lt (Division.lt_mul_succ_quo (Common.pos_of_one_le (Common.one_le_mul _ _ hd hk)))
  have cap : Γ ⊢[PRAAx] le (T*f*m*b+k*(num 11*N*T)) (k*succ β) :=
    Common.mul_cancel_le hd (le_trans high (le_congr (.eqRefl _) (mul_assoc _ _ _) step))
  refine .andI (Common.mul_cancel_le hk ?_) ?_
  · ipra_le! with [cap,mul_le_mul_left k lo]
  · ipra_le! with [cap,mul_le_mul_left k lo,mul_le_mul_left (k*T) hn]

variable {Λ : List (Fm PTm 1)}

theorem inverse_reserve (s : Inputs) (x t B p T : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Λ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Λ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Λ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Λ ⊢[PRAAx] le one B)
    (ht : Λ ⊢[PRAAx] le one T) :
    let o := data s x t B p
    let k := o.rank
    let β := budget (denominator s x t B) T o.lifts k (TerminalAmountReserve.level s x t B)
    Λ ⊢[PRAAx] (k ≐ two*quo k two) ⋏ le (num 10*o.far*T) β ⋏ le T (k*β) ⋏
      le (T*o.placeCount*o.lifts*o.base+k*(num 3*pw x (num 34)*T+one)) (k*β) := by
  intro o k β
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx4,hr,hm,hk,_,_,_,high⟩
  have twoX : Λ ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx4
  refine .andI (SpreadPairCofinal.even_rank twoX) ?_
  let W := (atNear s x t).geometry.scale
  let u := length o.places
  let c := totalPlaceCount x
  have large' : Λ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t large' (radix_room s x t large)
  ipra_rcases selected_scale_separation s x t u c W B srcF srcG large' ratio.andE₁
    (le_refl W) ratio.andE₂ hB as ⟨hx,near,far,_,_,_⟩
  have hn : Λ ⊢[PRAAx] le (pw x (num 34)) o.far :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) near
  have xn := le_trans (le_base_pw (Common.one_le_succ (num 33))) hn
  have hb := le_trans (pw_le_pw_exp (le_trans hx xn)
    (show Λ ⊢[PRAAx] le (num 6) (num 1000000) by ipra_le!)) far
  have m := (size x o.lifts (auxiliaryRank x) k hx4 hr hm hk).andE₁
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have hf : Λ ⊢[PRAAx] le one o.placeCount := by
    change Λ ⊢[PRAAx] le one (totalPlaceCount x*LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi s.leftModulus)
    ipra_pos [totient_positive _ srcF.andE₁] using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have paid := cover _ _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hK (pw_one_le Common.one_le_two _))
    (rank_bounds x o.lifts (auxiliaryRank x) hx4 m high).andE₁ hf ht hn hx m hm
    (rank_far x (auxiliaryRank x) k o.far o.base hx hr hk xn hb)
    (TerminalRateColumnReserve.cofinal s x t B p right srcF srcG large hB)

  have ht' : Λ ⊢[PRAAx] le T (k*β) := by
    have hprice : Λ ⊢[PRAAx] le (T*o.placeCount*o.lifts*o.base+k*(num 3*pw x (num 34)*T+one)) (k*β) := paid.andE₂
    have lower : Λ ⊢[PRAAx] le one (o.placeCount*o.lifts*o.base) := Common.one_le_mul _ _
      (Common.one_le_mul _ _ hf (show Λ ⊢[PRAAx] le one o.lifts from pw_one_le Common.one_le_two _))
      (le_trans (pw_one_le (le_trans hx xn) _) hb)
    ipra_le 𝔞 T*sl lower + sl hprice + sl (zero_le (k*(num 3*pw x (num 34)*T+one)))
  exact .andI paid.andE₁ (.andI ht' paid.andE₂)

#print axioms inverse_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
