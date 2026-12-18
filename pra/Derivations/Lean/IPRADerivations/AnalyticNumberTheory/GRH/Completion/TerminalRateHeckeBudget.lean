import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBinary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # One denominator budget for the chain of inverse Hecke comparisons

All heights here have denominator T. The scalar level and loss units
have denominator K. Use the largest integer β for which m k copies
fit in one cubic unit. For the archimedean contribution, use the square
of the binary length as an upper bound for the squared logarithm.
The positive terms from the lifts leave the scalar and its final
rounding to be paid separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuarticTaylorBudgets (strictBinaryLength subst_strictBinaryLength)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (denominator)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (K T m k ℓ : PTm n) := quo (T*ℓ) (K*m*k)

def arch (T f m b : PTm n) :=
  let j := strictBinaryLength b
  T*f*m*b*(j*j)

ipra_subst budget [quo,subst_ap2]
ipra_subst arch [subst_strictBinaryLength]

theorem budget_le (K T m k ℓ : PTm n) (h : Γ ⊢[PRAAx] le one (K*m*k)) :
    Γ ⊢[PRAAx] le (K*m*k*budget K T m k ℓ) (T*ℓ) :=
  Division.mul_quo_le (Common.pos_of_one_le h)

theorem le_budget {K T m k ℓ β : PTm n}
    (h : Γ ⊢[PRAAx] le one (K*m*k)) (price : Γ ⊢[PRAAx] le (K*m*k*β) (T*ℓ)) :
    Γ ⊢[PRAAx] le β (budget K T m k ℓ) :=
  Division.le_quo_of_mul_le (Common.pos_of_one_le h) price

private theorem arch_paid (K T f m x b Z J ℓ : PTm n)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hz : Γ ⊢[PRAAx] le one Z) (hJ : Γ ⊢[PRAAx] le (num 100*Z) J)
    (digits : Γ ⊢[PRAAx] le (strictBinaryLength b*Z) (num 3*J))
    (scale : Γ ⊢[PRAAx] K*f*(x*b)*(J*J*J) ≐ ℓ*(Z*Z*Z)) :
    Γ ⊢[PRAAx] le (K*m*(num 3*arch T f m b)) (two*T*ℓ) := by
  have cost := Common.mul_le_mul (Common.mul_le_mul hm (Common.mul_le_mul digits digits)) hJ
  have paid := mul_le_mul_left (num 3*K*T*f*b) cost
  have cube := congrMul (Prf.eqRefl (Γ := Γ) (num 108*T)) scale
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 99))
  ipra_le! with [paid,cube] using [arch]

private theorem rank_bounds (x m r : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (hm : Γ ⊢[PRAAx] le m x)
    (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    let k := monus (succ r) m
    Γ ⊢[PRAAx] le one k ⋏ le r (two*k) := by
  intro k
  have square : Γ ⊢[PRAAx] le (num 4*x) r :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two x).eqSymm (mul_le_mul_right x hx))
      (le_trans (pw_le_pw_exp (le_trans (Common.one_le_succ (num 3)) hx) (by ipra_le!)) hr)
  have rem := Common.le_add_monus (Γ := Γ) (succ r) m
  ipra_split! <;> ipra_le! with [rem,square,hm] using [k]

private theorem small (K T f m x b N ℓ : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hf : Γ ⊢[PRAAx] le one f) (hx : Γ ⊢[PRAAx] le one x)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le N b)
    (col : Γ ⊢[PRAAx] le (K*(num 100*f*(x*b))) ℓ) :
    Γ ⊢[PRAAx] le (K*b+one) ℓ ⋏ le (K*m*(num 10*m*N*T)) (T*ℓ) := by
  have base : Γ ⊢[PRAAx] le (K*(num 100*(x*b))) ℓ := by
    ipra_le! with [col,mul_le_mul_left (K*num 100*x*b) hf]
  refine .andI ?_ ?_
  · ipra_le! with [base,Common.one_le_mul K b hK hb,mul_le_mul_left (K*b) hx]
  · ipra_le! with [mul_le_mul_left T base,mul_le_mul_left (K*num 10*T) (Common.mul_le_mul hm hN)]

theorem paid (K T m r k A N ℓ w β : PTm n)
    (rank : Γ ⊢[PRAAx] le r (two*k)) (cost : Γ ⊢[PRAAx] le (K*m*k*β) (T*ℓ))
    (first : Γ ⊢[PRAAx] le (K*m*(num 3*A)) (two*T*ℓ))
    (second : Γ ⊢[PRAAx] le (K*m*(num 10*m*N*T)) (T*ℓ))
    (room : Γ ⊢[PRAAx] le (num 100*ℓ) w) :
    Γ ⊢[PRAAx] le (K*m*(num 3*A+r*β+(num 10*m*N*T+k*(num 6*β)))) (T*w) := by
  ipra_le! with [mul_le_mul_left (K*m*β) rank,cost,first,second,mul_le_mul_left T room]

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B p T : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let o := data s x t B p
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let m := o.lifts
    let k := o.rank
    let r := auxiliaryRank x
    let A := arch T o.placeCount m o.base
    let β := budget K T m k ℓ
    Δ ⊢[PRAAx] le (K*o.base+one) ℓ ⋏
      le (K*m*(num 3*A+r*β+(num 10*m*o.far*T+k*(num 6*β)))) (T*loss s x t B) := by
  intro o K ℓ m k r A β
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B p srcF srcG large hB as
    ⟨hx4,hr,hm,hk,_,_,width,high⟩
  have ranks := rank_bounds x m r hx4 (size x m r k hx4 hr hm hk).andE₁ high
  have hK := (TerminalRateClearing.exact_scale s x t B srcF srcG large hB).andE₁
  have cost := budget_le K T m k ℓ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ hK (pw_one_le Common.one_le_two _)) ranks.andE₁)
  have far := far_cutoff_guards s x t srcF srcG large
  have U := TerminalLogReserve.log_reserve B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hJ := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) U.andE₁) U.andE₂
  have digits := TerminalIndexBinary.length B o.conductor o.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hB hJ
  have first := arch_paid K T o.placeCount m x o.base o.baseLogDen o.baseLogNum ℓ hm U.andE₁ U.andE₂ digits scale
  have hf : Δ ⊢[PRAAx] le one o.placeCount := by
    change Δ ⊢[PRAAx] le one (totalPlaceCount x*LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi s.leftModulus)
    ipra_pos [totient_positive _ srcF.andE₁] using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have col := TerminalRateColumnReserve.cofinal s x t B p right srcF srcG large hB
  have low := small K T o.placeCount m x o.base o.far ℓ hK hf (le_trans (Common.one_le_succ (num 3)) hx4)
    hm (le_trans (pw_one_le Common.one_le_two _) width)
    (TerminalRateSelected.far_le_base s x t srcF srcG large) col
  have funds := TerminalAmountReserve.funded s x t B srcF srcG large hB
  exact .andI low.andE₁ (paid K T m r k A o.far ℓ (loss s x t B) β ranks.andE₂ cost first low.andE₂ funds.andE₂)

#print axioms paid
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
