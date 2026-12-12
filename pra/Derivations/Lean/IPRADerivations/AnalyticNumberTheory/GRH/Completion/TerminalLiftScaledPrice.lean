import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScaledRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuoteBound

/-! A single signed comparison at the original diagram denominator D
covers the entire price test. No relation of divisibility between D
and the exponential scale J is imposed. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftScaledRows

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (classes within variableCost total charge perClass)
open TerminalLiftSigned (partialCost)
open TerminalLiftTuple (small)
open TerminalRateCeiling (under top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reserve (k X J : PTm n) :=
  two*J+two*k*(J*pw X (num 30))+k*extra X J+k*(two*J+one)+one

def enough (k X J D R : PTm n) (i a z : ZT n) :=
  zle (ZT.ofNat D*(i+a+ZT.ofNat (reserve k X J))+ZT.ofNat (J*R)) (ZT.ofNat D*z)

theorem pay (f : PTm 2) (k X J D y : PTm n) (i a z : ZT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] enough k X J D (ap2 (sumF f) k y) i a z) :
    Γ ⊢[PRAAx] within (ZB.ofNat (body f)) (input X J D y) J k X i a z := by
  have sum := sum_bound f k X J D y hd
  unfold fits at sum
  unfold enough at h
  unfold within
  apply PolynomialBisection.zle_scale_cancel hd
  unfold variableCost total charge perClass partialCost
  unfold reserve at h
  refine LeanProofs.IPRA.zle_of_comb (zsl h + sl sum) ?_ (by znn)
  ipra_close [ZB.toZ_sum_ofNat]

theorem price (s : Program) (f : PTm 2) (k X J D y p I H P Q : PTm n) (i a z : ZT n)
    (hj : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] small s.radix (pairT p (pairT J (input X J D y))) k (classes X))
    (hi : Γ ⊢[PRAAx] under I H J i)
    (hb : Γ ⊢[PRAAx] under P Q J a)
    (h : Γ ⊢[PRAAx] enough k X J D (ap2 (sumF f) k y) i a z) :
    Γ ⊢[PRAAx] (s.withRates (ZB.ofNat (body f))).price I H
      (pairT p (pairT J (input X J D y))) k P Q (top J z) (bottom J z) :=
  s.quoted_price _ _ _ _ _ _ _ _ _ _ _ _ _ hj hc hi hb (pay f k X J D y i a z hd h)

#print axioms pay
#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftScaledRows
