import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCenteredTest

/-! Pay the column bound, the harmonic error and all rounding charges
using the cubic level terms. The loss and completion terms remain intact. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateColumnReserve

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleMultiple (weight_base_window)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalAmountReserve (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

theorem charges (K S F r v u ℓ Y : PTm 1) (b : ZT 1)
    (hk : Γ ⊢[PRAAx] le one K) (hs : Γ ⊢[PRAAx] le one S)
    (hy : Γ ⊢[PRAAx] le (num 100) Y) (hv : Γ ⊢[PRAAx] le one v)
    (hu : Γ ⊢[PRAAx] le u v) (budget : Γ ⊢[PRAAx] le (K*Y) ℓ)
    (cap : Γ ⊢[PRAAx] zle b (ZT.ofNat Y)) :
    let j := succ (two+two+u*(two+two))
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (K*r)*(ZT.ofNat (S*F)*b + ZT.ofNat F) + ZT.ofNat (S*F*succ j))
      (ZT.ofNat (S*F*(two*(r*ℓ) + v*ℓ))) := by
  intro j
  have h₁ : Γ ⊢[PRAAx] le K ℓ :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left K (le_trans (Common.one_le_succ (num 99)) hy))) budget
  have h₂ : Γ ⊢[PRAAx] le (num 100) ℓ :=
    le_trans hy (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Y hk)) budget)
  have round : Γ ⊢[PRAAx] le (succ j) (v*ℓ) := by
    dsimp only [j]
    ipra_le 𝔞 v*sl h₂ + 4*sl hu + 6*sl hv + 90*𝔞 v
  ipra_zle 𝔞 (K*r*S*F)*zsl cap + 𝔞 (r*S*F)*sl budget +
    𝔞 (r*S*F)*sl h₁ + 𝔞 (r*K*F)*sl hs + 𝔞 (S*F)*sl round

theorem column_room (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let o := data s x t B p
    Γ ⊢[PRAAx] le (num 100) (num 100*o.placeCount*(x*o.base)) := by
  intro o
  have small : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have hx : Γ ⊢[PRAAx] le one x := le_trans (pw_one_le Common.one_le_two _) small
  have far := far_cutoff_guards s x t srcF srcG large
  have win := weight_base_window o.conductor o.far far.andE₂.andE₁
    (le_trans Common.one_le_two far.andE₁) far.andE₂.andE₂
  have hb : Γ ⊢[PRAAx] le one o.base :=
    le_trans (pw_one_le Common.one_le_two _) win.andE₂.andE₁
  have hc : Γ ⊢[PRAAx] le one (totalPlaceCount x) := by
    ipra_pos using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have hf : Γ ⊢[PRAAx] le one o.placeCount :=
    Common.one_le_mul _ _ hc (totient_positive s.leftModulus srcF.andE₁)
  have ha := Common.one_le_mul _ _ hx hb
  ipra_le 100*sl hf + 100*𝔞 o.placeCount*sl ha

theorem paid (s : Inputs) (x t B p F r v u : PTm 1) (b : ZT 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one v)
    (hu : Γ ⊢[PRAAx] le u v) :
    let o := data s x t B p
    let K := denominator s x t B
    let S := fact o.far
    let ℓ := level s x t B
    let j := succ (two+two+u*(two+two))
    (Γ ⊢[PRAAx] zle b (ZT.ofNat (num 100*o.placeCount*(x*o.base)))) →
    (Γ ⊢[PRAAx] zle
      (ZT.ofNat (K*r)*(ZT.ofNat (S*F)*b + ZT.ofNat F) + ZT.ofNat (S*F*succ j))
      (ZT.ofNat (S*F*(two*(r*ℓ) + v*ℓ)))) := by
  intro o K S ℓ j cap
  exact charges K S F r v u ℓ _ b (exact_scale s x t B srcF srcG large hB).andE₁
    (factorial_positive _) (column_room s x t B p srcF srcG large) hv hu
    (cofinal s x t B p right srcF srcG large hB) cap

#print axioms charges
#print axioms column_room
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateColumnReserve
