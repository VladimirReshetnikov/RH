import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAbelAllHigh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelRows

/-! The primitive inducing conductor is bounded by the catalogue
level. This pays the extra progression factor in the Abel bound from
the original width, without enlarging the strip cap. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelBudget

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GeneratedExponentTables (count)
open RetainedPrimitivePacket (conductor selected_induces induces)
open TwistCharacterPowerBound (dyadicExponent)
open TwistChoiceCount (width widthExponent)
open TwistThetaNativePrefixRadius (cap)
open TwistThetaOrdinaryAbelAllHigh (width_head_guards)
open TwistThetaOrdinaryAbelBudget (conductor_index_budget)
open TwistThetaPrimePrefixRadius (radius)
open TwistThetaSquareRootMesh (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (q d : PTm n) := num 8*(one+q*(num 4*(dyadicExponent d+two)+two))
ipra_subst factor [dyadicExponent, two, one]

theorem factor_scale (q d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 8*(one+cap q d)) (factor q d*scale (q*d)) := by
  have small := le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d hq)
  have root : Γ ⊢[PRAAx] le (scale d) (scale (q*d)) :=
    add_le_add_right one (Isqrt.le_of_sq_le (le_trans (isqrt_le d) small))
  have pos : Γ ⊢[PRAAx] le one (scale (q*d)) := le_add_left _ _
  let e := dyadicExponent d+two
  have row : Γ ⊢[PRAAx] le (num 4*(e*scale d)+two) ((num 4*e+two)*scale (q*d)) := by
    ipra_le 4*𝔞 e*sl root+2*sl pos
  change Γ ⊢[PRAAx] le (num 8*(one+q*(num 4*(e*scale d)+two))) (num 8*(one+q*(num 4*e+two))*scale (q*d))
  ipra_le 8*𝔞 q*sl row+8*sl pos

theorem conductor_bounds (Q o : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q)) :
    Γ ⊢[PRAAx] le one (conductor Q o) ⋏ le (conductor Q o) Q := by
  have selected := selected_induces Q o (Common.pos_of_one_le hQ) ho
  unfold induces at selected
  ipra_rcases selected as ⟨hq, div, _, _⟩
  exact .andI hq (dvd_le' (Common.pos_of_one_le hq) div (Common.pos_of_one_le hQ))

private theorem cost (Q q S d : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (hq : Γ ⊢[PRAAx] le q Q) (hd : Γ ⊢[PRAAx] le (dyadicExponent d+two) (num 20*S)) :
    Γ ⊢[PRAAx] le (one+num 40*factor q d) (num 32768*(Q*S)) := by
  have terms : Γ ⊢[PRAAx] le (num 4*(dyadicExponent d+two)+two) (num 82*S) := by
    ipra_le! with [hd, hS]
  have prod := Common.mul_le_mul hq terms
  have pos := le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hQ hS)
  unfold factor
  ipra_le 320*sl prod+321*sl pos+6207*𝔞 Q*𝔞 S

theorem head_cost_paid (Q o g W h d : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (width Q g h) W)
    (hd : Γ ⊢[PRAAx] le one d)
    (size : Γ ⊢[PRAAx] le (conductor Q o*d) (pw (Q*W) (two*g))) :
    Γ ⊢[PRAAx] le (one+num 40*factor (conductor Q o) d) ((Q*W)*(Q*W)) := by
  ipra_rcases (conductor_bounds Q o hQ ho) as ⟨hq, small⟩
  have base := (width_head_guards Q g W h hQ hg scheduled).andE₂
  have hS := le_trans (pw_one_le Common.one_le_two g) base
  have lower := le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d hq)
  have log := conductor_index_budget (Q*W) g d hS hd base (le_trans lower size)
  have fifty : Γ ⊢[PRAAx] le (num 50) (widthExponent Q g h) := le_add_left _ _
  have wide : Γ ⊢[PRAAx] le (num 32768) W :=
    le_trans (le_congr (pw_numeral 2 15) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (le_trans (by ipra_le!) fifty))) scheduled
  exact le_trans (cost Q (conductor Q o) (Q*W) d hQ hS small log)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (Q*W) (mul_le_mul_left Q wide)))

#print axioms factor_scale
#print axioms head_cost_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedAbelBudget
