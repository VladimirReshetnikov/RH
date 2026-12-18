import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadic

/-! # Digit allowance for the local projection

The coefficient of the local defect is 4·10⁶·f·m/k. Use a bound of
40·b·λ(b) bits for the integer that contributes the defect and allow
x^4100 bits for the remaining integral losses. One additional unit
covers rounding down the shared digit budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (le_two_pow_strictBinaryLength)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuarticTaylorBudgets (strictBinaryLength)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve
open private rank_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

variable {n : ℕ} {Γ : List (Fm PTm n)}

def defectFactor (f m : PTm n) := num 4000000*f*m
def defectBits (b : PTm n) := num 40*b*strictBinaryLength b
def classBits (x : PTm n) := pw x (num 4100)
def twistCount (r : PTm n) := one+two*(num 5*r)

private theorem defect_paid (K f m b x J Z ℓ : PTm n)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hz : Γ ⊢[PRAAx] le one Z)
    (wide : Γ ⊢[PRAAx] le (num 250000) (strictBinaryLength b))
    (digits : Γ ⊢[PRAAx] le (strictBinaryLength b*Z) (num 3*J))
    (scale : Γ ⊢[PRAAx] K*f*(x*b)*(J*J*J) ≐ ℓ*(Z*Z*Z)) :
    Γ ⊢[PRAAx] le (two*K*m*(defectFactor f m*defectBits b)) ℓ := by
  have cap : Γ ⊢[PRAAx] le (num 62500*Z) J := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) two)
    ipra_le! with [le_trans (mul_le_mul_right Z wide) digits]
  have h := Common.mul_le_mul (Common.mul_le_mul hm digits) (Common.mul_le_mul cap cap)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 11))
  ipra_le! with [mul_le_mul_left (K*f*b) h,scale] using [defectFactor,defectBits]

private theorem other_paid (K m k r x f b ℓ : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (hf : Γ ⊢[PRAAx] le one f)
    (hm : Γ ⊢[PRAAx] le m x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hk : Γ ⊢[PRAAx] le k (succ r))
    (hb : Γ ⊢[PRAAx] le (pw x (num 1000000)) b)
    (col : Γ ⊢[PRAAx] le (K*(num 100*f*(x*b))) ℓ) :
    Γ ⊢[PRAAx] le (two*K*m*k*(classBits x + two*twistCount r+one)) ℓ := by
  have h₁ := le_trans (Common.one_le_succ (num 3)) hx
  have r5 := pw_one_le h₁ (num 5)
  have k5 : Γ ⊢[PRAAx] le k (num 4*pw x (num 5)) := by ipra_le! with [hk,hr,r5]
  have high : Γ ⊢[PRAAx] le (pw x (num 5)) (classBits x) := pw_le_pw_exp h₁ (by ipra_le!)
  have low : Γ ⊢[PRAAx] le (classBits x + two*twistCount r+one) (num 64*classBits x) := by
    ipra_le! with [hr,r5,high] using [twistCount]
  have square : Γ ⊢[PRAAx] le (num 16) (pw x two) :=
    le_congr (pw_numeral 4 2) (.eqRefl _) (pw_le_pw _ hx)
  have base : Γ ⊢[PRAAx] le (pw x two*(pw x (num 5)*classBits x)) b := by
    have e : Γ ⊢[PRAAx] pw x two*(pw x (num 5)*classBits x) ≐ pw x (two+(num 5+num 4100)) :=
      (congrMul (.eqRefl _) (pw_add x (num 5) (num 4100)).eqSymm).eqTrans (pw_add _ _ _).eqSymm
    exact le_congr e.eqSymm (.eqRefl _) (le_trans (pw_le_pw_exp h₁ (by ipra_le!)) hb)
  have cap := le_trans (mul_le_mul_right _ square) base
  have h := Common.mul_le_mul hm (Common.mul_le_mul k5 low)
  ipra_le! with [mul_le_mul_left (two*K) h, mul_le_mul_left (K*num 32*x) cap,
    mul_le_mul_right (K*num 100*x*b) hf,col]

private theorem round_digits (K m k a b ℓ : PTm n)
    (h : Γ ⊢[PRAAx] le one (K*m*k))
    (ha : Γ ⊢[PRAAx] le (two*K*m*a) ℓ)
    (hb : Γ ⊢[PRAAx] le (two*K*m*k*(b+one)) ℓ) :
    Γ ⊢[PRAAx] le (a+k*b) (k*budget K one m k ℓ) := by
  have floor := Division.lt_mul_succ_quo (x := one*ℓ) (Common.pos_of_one_le h)
  apply Common.mul_cancel_le (OrderTactics.one_le_of_mul_left h)
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le! with [ha,hb,floor] using [lt,budget]

variable {Δ : List (Fm PTm 1)}

theorem base_large (s : Inputs) (x t B p : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    Δ ⊢[PRAAx] le (pw x (num 1000000)) (data s x t B p).base := by
  let o := data s x t B p
  have floor : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have scales := selected_scale_separation s x t (length o.places) (totalPlaceCount x)
    (atNear s x t).geometry.scale B srcF srcG floor ratio.andE₁ (le_refl _) ratio.andE₂ hB
  exact le_trans scales.andE₂.andE₁ (TerminalRateSelected.far_le_base s x t srcF srcG large)

theorem image_bits (s : Inputs) (x t B p : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let L := defectFactor o.placeCount o.lifts
    let u := twistCount (auxiliaryRank x)
    Δ ⊢[PRAAx] le one o.rank ⋏
      le (L*defectBits o.base + o.rank*(classBits x+two*u)) (o.rank*digits s x t B p) := by
  intro o L u
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let a := (atNear s x t).geometry.scale
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx,hr,hm,hk,_,_,_,high⟩
  have m := (size x o.lifts (auxiliaryRank x) o.rank hx hr hm hk).andE₁
  have k := (rank_bounds x o.lifts (auxiliaryRank x) hx m high).andE₁
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  refine .andI k (round_digits K o.lifts o.rank _ _ ℓ
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hK (pw_one_le Common.one_le_two _)) k) ?_ ?_)
  · have far := far_cutoff_guards s x t srcF srcG large
    have U := TerminalLogReserve.log_reserve B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
    have hJ := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) U.andE₁) U.andE₂
    have digits := TerminalIndexBinary.length B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
    have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB hJ
    have cut := cofinal_cutoff_bounds s x t srcF srcG large
    have square : Δ ⊢[PRAAx] le (num 250000) (pw a two) :=
      le_congr (pw_numeral 500 2) (.eqRefl _) (pw_le_pw two (le_trans (by ipra_le!) cut.andE₁))
    have wide : Δ ⊢[PRAAx] le (pw two (pw a two)) o.base :=
      le_trans cut.andE₂.andE₂.andE₂.andE₁ (TerminalRateSelected.far_le_base s x t srcF srcG large)
    exact defect_paid K o.placeCount o.lifts o.base x o.baseLogNum o.baseLogDen ℓ hm U.andE₁
      (le_trans square (le_of_pw_two_le (le_trans wide (le_two_pow_strictBinaryLength o.base)))) digits scale
  · have hf : Δ ⊢[PRAAx] le one o.placeCount := by
      change Δ ⊢[PRAAx] le one (totalPlaceCount x*LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi s.leftModulus)
      ipra_pos [totient_positive _ srcF.andE₁] using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
    exact other_paid K o.lifts o.rank (auxiliaryRank x) x o.placeCount o.base ℓ hx hf m hr hk
      (base_large s x t B p srcF srcG large hB)
      (TerminalRateColumnReserve.cofinal s x t B p right srcF srcG large hB)

#print axioms base_large
#print axioms image_bits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
