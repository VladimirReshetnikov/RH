import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeImageBits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize

/-! # Integral part of the denominator bound for a projection

The two inputs are an integer controlling odd classes and the number
of level classes. The group order is computed from the same two primes
and the same dimension as the empty row. Its exponent includes the
twist contribution, the denominator error and one final copy of the
order. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (unit_mul_bound)
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total total_pos)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x f r O G J ℓ : PTm n}

def classLimit (x : PTm n) := pw x (num 2001)

def groupExponent (r f : PTm n) :=
  let t := num 5*r
  let h := pw r (num 8)
  twistCount r*((num 4*f+num 3)*r) + num 8*f*t + two +
    ((num 4*t+one)*pw h (num 22)+h) + one

def classInput (O G J r f : PTm n) := pw O (num 5*r)*pw G (groupExponent r f)*J

def classOrder (q p r f : PTm n) := total q p (r*(num 5*r)) f

theorem class_value (r f : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ)
    (ho : Γ ⊢[PRAAx] le one O) (hg : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] val ℓ (classInput O G J r f) ≐
      num 5*r*val ℓ O + groupExponent r f*val ℓ G + val ℓ J := by
  have o := Common.pos_of_one_le (pw_one_le ho (num 5*r))
  have g := Common.pos_of_one_le (pw_one_le hg (groupExponent r f))
  exact (val_mul hp (Common.pos_of_one_le (Common.one_le_mul _ _
    (pw_one_le ho _) (pw_one_le hg _))) (Common.pos_of_one_le hj)).eqTrans
      (congrAdd ((val_mul hp o g).eqTrans
        (congrAdd (val_power _ _ _ hp ho) (val_power _ _ _ hp hg))) (.eqRefl _))

private theorem exponent_bound (r f a : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hr : Γ ⊢[PRAAx] le r a)
    (hf : Γ ⊢[PRAAx] le f a) (hh : Γ ⊢[PRAAx] le (pw r (num 8)) a) :
    Γ ⊢[PRAAx] le (groupExponent r f) (num 142*pw a (num 23)) := by
  have u : Γ ⊢[PRAAx] le (twistCount r) (num 11*a) := by ipra_le! with [hr,ha] using [twistCount]
  have v : Γ ⊢[PRAAx] le (num 4*f+num 3) (num 7*a) := by ipra_le! with [hf,ha]
  have w : Γ ⊢[PRAAx] le (num 4*(num 5*r)+one) (num 21*a) := by ipra_le! with [hr,ha]
  have t := Common.mul_le_mul u (Common.mul_le_mul v hr)
  have z := Common.mul_le_mul w (pw_le_pw (num 22) hh)
  have h₂ : Γ ⊢[PRAAx] le (a*a) (pw a (num 23)) := by ipra_pow_le with [ha]
  have h₃ : Γ ⊢[PRAAx] le (a*a*a) (pw a (num 23)) := by ipra_pow_le with [ha]
  have h₁ : Γ ⊢[PRAAx] le a (pw a (num 23)) := le_base_pw (Common.one_le_succ _)
  have zh : Γ ⊢[PRAAx] le ((num 4*(num 5*r)+one)*pw (pw r (num 8)) (num 22))
      (num 21*pw a (num 23)) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] num 21*a*pw a (num 22) ≐
      num 21*(pw a (num 22)*a)).eqTrans (congrMul (.eqRefl _) (pw_succ _ _).eqSymm)) z
  dsimp only [groupExponent]
  ipra_le sl t + 77*sl h₃ + sl zh + 40*sl (Common.mul_le_mul hf hr) + 40*sl h₂ +
    sl (le_trans hh h₁) + 3*sl (le_trans ha h₁)

theorem class_exponents (hx : Γ ⊢[PRAAx] le (num 142) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hf : Γ ⊢[PRAAx] le f (pw x (num 12))) :
    Γ ⊢[PRAAx] le (num 5*r) (classLimit x) ⋏ le (groupExponent r f) (classLimit x) := by
  have hx₁ := le_trans (Common.one_le_succ (num 141)) hx
  have r6 : Γ ⊢[PRAAx] le r (pw x (num 6)) :=
    le_trans hr (le_congr (mul_comm _ _) (pw_succ x (num 5)).eqSymm
      (mul_le_mul_left _ (le_trans (by ipra_le!) hx)))
  have h : Γ ⊢[PRAAx] le (pw r (num 8)) (pw x (num 48)) :=
    le_congr (.eqRefl _) ((pw_pow _ _ _).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
      (pw_le_pw _ r6)
  have up := exponent_bound r f (pw x (num 48)) (pw_one_le hx₁ _)
    (le_trans r6 (pw_le_pw_exp hx₁ (by ipra_le!))) (le_trans hf (pw_le_pw_exp hx₁ (by ipra_le!))) h
  unfold classLimit
  refine .andI (le_trans (Common.mul_le_mul (le_trans (by ipra_le!) hx) r6) ?_)
    (le_trans up (le_trans (mul_le_mul_right _ hx) ?_))
  · ipra_pow_le with [hx₁]
  · ipra_pow_le with [hx₁]

def classBound (U x : PTm n) := le one U ⋏ le U (pw two (classLimit x))

private theorem class_small (hx : Γ ⊢[PRAAx] le (num 142) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hf : Γ ⊢[PRAAx] le f (pw x (num 12)))
    (ho : Γ ⊢[PRAAx] classBound O x) (hg : Γ ⊢[PRAAx] classBound G x)
    (hj : Γ ⊢[PRAAx] classBound J x) :
    Γ ⊢[PRAAx] le one (classInput O G J r f) ⋏
      le (classInput O G J r f) (pw two (classBits x)) := by
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (pw_one_le ho.andE₁ _) (pw_one_le hg.andE₁ _)) hj.andE₁) ?_
  have h := class_exponents hx hr hf
  have hx₁ := le_trans (Common.one_le_succ (num 141)) hx
  let X := classLimit x
  have pay {A t : PTm n} (a : Γ ⊢[PRAAx] classBound A x) (e : Γ ⊢[PRAAx] le t X) :
      Γ ⊢[PRAAx] le (pw A t) (pw two (X*X)) :=
    le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ a.andE₂))
      (pw_le_pw_exp Common.one_le_two (mul_le_mul_left _ e))
  have high := unit_mul_bound (unit_mul_bound (pay ho h.andE₁) (pay hg h.andE₂)) hj.andE₂
  refine le_trans high (pw_le_pw_exp Common.one_le_two ?_)
  have hX : Γ ⊢[PRAAx] le one X := pw_one_le hx₁ _
  have tail : Γ ⊢[PRAAx] le X (X*X) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right X hX)
  have low : Γ ⊢[PRAAx] le (X*X+X*X+X) (num 3*(X*X)) := by ipra_le! with [tail]
  refine le_trans low (le_trans (mul_le_mul_right _ (le_trans (by ipra_le!) hx)) ?_)
  unfold X classLimit classBits
  ipra_pow_le with [hx₁]

variable {Δ : List (Fm PTm 1)}

theorem class_input (s : Inputs) (x t q p O J : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Δ ⊢[PRAAx] le two q) (hp : Δ ⊢[PRAAx] le two p)
    (qwin : Δ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Δ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11)))
    (odd : Δ ⊢[PRAAx] classBound O x) (classes : Δ ⊢[PRAAx] classBound J x) :
    let r := auxiliaryRank x
    let f := fullCount s.leftModulus x
    let H := classInput O (classOrder q p r f) J r f
    Δ ⊢[PRAAx] le one H ⋏ le H (pw two (classBits x)) := by
  intro r f H
  have floor : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have hx : Δ ⊢[PRAAx] le (num 142) x :=
    le_trans (le_trans (by ipra_le!) ha) (le_trans (le_base_pw (Common.one_le_succ _)) ax)
  have hx₁ := le_trans (Common.one_le_succ (num 141)) hx
  have hr := (admissible_rank_bounds x hx₁).andE₂.andE₂.andE₂.andE₁
  refine class_small hx hr (full_count_twelfth s x t srcF large) odd ?_ classes
  refine .andI (total_pos _ _ hq hp) ?_
  have cap := (flat_fits s x t q p zero srcF srcG large hq hp qwin pwin (zero_le _)).andE₂
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
  have grow := mul_le_mul_left (classOrder q p r f) (pw_one_le pos (num 8*f*zero))
  exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) grow)
    (le_trans cap (pw_le_pw_exp Common.one_le_two (pw_le_pw_exp hx₁ (by ipra_le!))))

#print axioms class_value
#print axioms class_exponents
#print axioms class_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
