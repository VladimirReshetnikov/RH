import IPRADerivations.Analysis.RationalArithmetic.Powers.PochhammerBounds
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeImageBits

/-! # The crystalline and level contributions to the local loss

Use the interval of integers strictly above b−30h³ through b+30h³,
where h is the half-gap r⁸. Their product occurs to power h³. The
weight base dominates 60h⁶, so the interval fits even with this
multiplicity. Both level primes are bounded by b¹¹. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (unit_mul_bound)
open LeanProofs.IPRA.Analysis.Pochhammer (centered interval_bits)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (le_two_pow_strictBinaryLength)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open QuarticTaylorBudgets (strictBinaryLength)
open TerminalGainCofinalSource (data)
open Valuation (val)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x r b p q ℓ : PTm n}

def gapCube (r : PTm n) := pw (pw r (num 8)) (num 3)

def crystalline (b r : PTm n) :=
  fact (two*b) * pw (centered b (num 30*gapCube r)) (gapCube r)

def defectInput (q p b r : PTm n) := pw (q*p) b * crystalline b r

theorem crystalline_bounds (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hb : Γ ⊢[PRAAx] le (pw x (num 1000000)) b) :
    Γ ⊢[PRAAx] le one (crystalline b r) ⋏
      le (crystalline b r) (pw two (num 6*b*strictBinaryLength b)) := by
  have hx₁ := le_trans (Common.one_le_succ (num 3)) hx
  have r6 : Γ ⊢[PRAAx] le r (pw x (num 6)) :=
    le_trans hr (le_congr (mul_comm _ _) (pw_succ x (num 5)).eqSymm
      (mul_le_mul_left _ (le_trans (le_succ_self (num 3)) hx)))
  have e : Γ ⊢[PRAAx] le (gapCube r) (pw x (num 144)) := by
    have up := pw_le_pw (num 3) (pw_le_pw (num 8) r6)
    exact le_congr (.eqRefl _) ((pw_pow _ _ _).eqTrans ((pw_pow _ _ _).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _)))) up
  have c : Γ ⊢[PRAAx] le (num 60) (pw x (num 3)) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 60) (num 64))
      (le_congr (pw_numeral 4 3) (.eqRefl _) (pw_le_pw _ hx))
  have fit : Γ ⊢[PRAAx] le (num 60*gapCube r*gapCube r) b := by
    refine le_trans (Common.mul_le_mul (Common.mul_le_mul c e) e) (le_trans ?_ hb)
    ipra_pow_le with [hx₁]
  have radius : Γ ⊢[PRAAx] le (num 30*gapCube r) b := by
    have low : Γ ⊢[PRAAx] le (num 30) (pw x (num 3)) := le_trans (by ipra_le!) c
    refine le_trans (Common.mul_le_mul low e) (le_trans ?_ hb)
    ipra_pow_le with [hx₁]
  exact interval_bits radius (le_congr (by ipra_ring) (.eqRefl _) fit)

theorem defect_value (hp : Γ ⊢[PRAAx] prime ℓ)
    (hm : Γ ⊢[PRAAx] le one (q*p)) (hc : Γ ⊢[PRAAx] le one (crystalline b r)) :
    Γ ⊢[PRAAx] val ℓ (defectInput q p b r) ≐ b*val ℓ (q*p) + val ℓ (crystalline b r) :=
  (val_mul hp (Common.pos_of_one_le (pw_one_le hm b)) (Common.pos_of_one_le hc)).eqTrans
    (congrAdd (val_power _ _ _ hp hm) (.eqRefl _))

variable {Δ : List (Fm PTm 1)}

theorem defect_input (s : Inputs) (x t B P q p : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hq : Δ ⊢[PRAAx] le two q) (hp : Δ ⊢[PRAAx] le two p)
    (qwin : Δ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Δ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    let b := (data s x t B P).base
    let A := defectInput q p b (auxiliaryRank x)
    Δ ⊢[PRAAx] le one A ⋏ le A (pw two (defectBits b)) := by
  intro b A
  have geo := TerminalGainArchRowReserve.geometry s x t B P srcF srcG large hB
  have loss := crystalline_bounds geo.andE₁ geo.andE₂.andE₁ (base_large s x t B P srcF srcG large hB)
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
  refine .andI (Common.one_le_mul _ _ (pw_one_le pos b) loss.andE₁) ?_
  have wide := le_congr (.eqRefl _) (pw_pow _ _ _)
    (pw_le_pw (num 11) (le_two_pow_strictBinaryLength (Γ := Δ) b))
  have pair := unit_mul_bound (le_trans qwin wide) (le_trans pwin wide)
  have head := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw b pair)
  refine le_trans (unit_mul_bound head loss.andE₂) (pw_le_pw_exp Common.one_le_two ?_)
  ipra_le! using [defectBits,strictBinaryLength]

#print axioms crystalline_bounds
#print axioms defect_value
#print axioms defect_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
