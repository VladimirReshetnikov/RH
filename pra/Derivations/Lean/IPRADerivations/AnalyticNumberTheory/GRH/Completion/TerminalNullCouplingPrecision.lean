import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedNatural
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedValuation

/-! Multiplication by a scalar made integral by p^v consumes at most v digits
of agreement. At order zero we still have to prove integrality of the error. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArithmetic (multiply multiply_guard)
open RationalNormalForm (wellFormed)
open RationalRepresentations (represents_multiply represents_self)
open RationalAlgebra (multiply_associative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_scale)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr sDivisible_congr_exp
  sDivisible_multiply sDivisible_zero_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_divisible_power (p k v z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] wellFormed z)
    (h : Γ ⊢[PRAAx] sDivisible p (k+v) (multiply (natCode (pw p v)) z)) :
    Γ ⊢[PRAAx] sDivisible p k z := by
  refine .andI (TerminalIndexedValuation.integral_of_nonnegative _ _ hp hz ?_) ?_
  · ipra_enter [nz] with [hp,h]
    let y := multiply (natCode (pw p v)) z
    have e := natural_multiple_value p (pw p v) z hp
      (pw_one_le (le_trans Common.one_le_two hp.andE₁) v) nz
    have den := denominator_valuation_zero p y hp h.andE₁
    have bound := ValuationAdd.le_val_of_dvd hp.andE₁ (Common.pos_of_one_le e.andE₁) h.andE₂
    have low := le_congr (WeightedMangoldt.val_pw v hp.andE₁).eqSymm (.eqRefl _)
      (le_trans (le_add_left v k) bound)
    have price : _ ⊢[PRAAx] zle (ZT.ofNat (Valuation.val p (pw p v))) (RationalPrimeValuation.value p y) :=
      le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm (add_zero _).eqSymm low
    ipra_zle zsl price with -ZT.toZ_eq e.andE₂
  · have r := represents_multiply _ _ _ _ _ _ (natCode_represents (Γ := Γ) (pw p v)) (represents_self z)
    have d := absolute_multiple _ _ _ _ _ hp (sDivisible_congr_exp p _ (add_comm k v) h) r
    exact MinorMoment.cancel_power _ _ _ _ hp (dvd_congr (zabs_scale _ _) d)

theorem coupling_precision (p k v c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p v)) c))
    (h : Γ ⊢[PRAAx] agreesAt p (k+v) x y) :
    Γ ⊢[PRAAx] agreesAt p k (multiply c x) (multiply c y) := by
  have d := sDivisible_congr_exp p _ (zero_add _) (sDivisible_multiply hp (sDivisible_zero_exp hc) h)
  have scaled := sDivisible_congr _ _ (multiply_associative _ _ _) d
  exact sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _)))
    (cancel_divisible_power p k v _ hp (multiply_guard _ _) scaled)

#print axioms cancel_divisible_power
#print axioms coupling_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
