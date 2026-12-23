import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceOffsetCosts
import IPRADerivations.Foundations.MonusBounds

/-! # The rank increment and gap at the actual near cutoff

The initial rank is r+1−L, each increment is 5r+1 and the half-gap
is r⁸. The 48th power of the near cutoff already controls both the
half-gap and every stage up to the last lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

open_ipra
open LeanProofs.IPRA.Analysis.ProductBounds (mul_le_of_scaled_squares)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open SpreadBesselScale (sourceRank halfGap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x j N : PTm n}

def rankIncrement (x : PTm n) := succ (num 5*auxiliaryRank x)

theorem stage_sizes (hx : Γ ⊢[PRAAx] le (num 16) x)
    (far : Γ ⊢[PRAAx] le (pw x (num 48)) N)
    (hj : Γ ⊢[PRAAx] lt j (nearRank x)) :
    let L := nearRank x
    let m := sourceRank x
    let h := rankIncrement x
    let g := halfGap x
    Γ ⊢[PRAAx] lt one m ⋏ le one h ⋏ le (baseShift m h) (succ two*g) ⋏
      le (two*L) x ⋏ le (level m h j) N ⋏ le g N := by
  intro L m h g
  let r := auxiliaryRank x
  have pos : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  ipra_rcases admissible_rank_bounds x pos as ⟨_,sq,lo,hi,_⟩
  have half : Γ ⊢[PRAAx] le (two*L) x :=
    mul_le_of_scaled_squares sq (le_trans (by ipra_le!) hx)
  have xR : Γ ⊢[PRAAx] le x r := le_trans (le_base_pw (Common.one_le_succ (num 4))) lo
  have R : Γ ⊢[PRAAx] le one r := le_trans pos xR
  have start : Γ ⊢[PRAAx] lt one m := by
    apply le_monus_of_add_le
    ipra_le sl (le_trans half xR) + sl (le_trans (Common.one_le_succ j) hj)
  have mr : Γ ⊢[PRAAx] le m (two*r) := by
    refine le_trans (Common.monus_le_self _ _) ?_
    ipra_le sl R
  have hr : Γ ⊢[PRAAx] le h (num 6*r) := by
    change Γ ⊢[PRAAx] le (succ (num 5*r)) _
    ipra_le sl R
  have eight : Γ ⊢[PRAAx] le (num 8) x := le_trans (by ipra_le!) hx
  have room : Γ ⊢[PRAAx] le (baseShift m h) g := by
    refine le_trans (Division.quo_le_self (c := one) (.eqRefl _)) ?_
    refine le_trans (Common.add_le_add mr hr) (le_trans ?_
      (show Γ ⊢[PRAAx] le (r*r) (pw r (num 8)) by ipra_pow_le with [R]))
    ipra_le 𝔞 r*sl (le_trans eight xR)
  have r6 : Γ ⊢[PRAAx] le r (pw x (num 6)) := le_trans hi (by ipra_pow_le with [hx])
  have gN : Γ ⊢[PRAAx] le g N :=
    le_trans (pw_le_pw (num 8) r6) (le_congr (by ipra_pow_eq) (.eqRefl _) far)
  refine .andI start (.andI (Common.one_le_succ _) (.andI
    (le_trans room (by ipra_le!)) (.andI half (.andI ?_ gN))))
  have jx : Γ ⊢[PRAAx] le (succ j) x := le_trans hj (le_trans (by ipra_le!) half)
  refine le_trans (Common.add_le_add mr (Common.mul_le_mul jx hr)) ?_
  refine le_trans ?_ (le_trans (mul_le_mul_left (x*x) r6)
    (le_trans (by ipra_pow_le with [pos]) far))
  ipra_le 𝔞 (two*r)*sl pos + 𝔞 (x*r)*sl eight

#print axioms stage_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage
