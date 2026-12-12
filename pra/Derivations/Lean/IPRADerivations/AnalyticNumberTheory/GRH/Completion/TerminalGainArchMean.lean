import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelLogTarget

/-! The average of the two actual place weights agrees with the
logarithmic center correction, up to one harmonic mesh error per place. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchMean

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (cofinal_count_bounds fullCount)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open TerminalGainCofinalSource (data ready)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted (x N b w u f M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w)
    (hu : Γ ⊢[PRAAx] le u f) (aEq : Γ ⊢[PRAAx] N*w ≐ x*b)
    (paid : Γ ⊢[PRAAx] le (M*(x*b)) L) :
    let F := fact L
    let total := u*logNum M F b+monus f u*logNum M F w
    let left := total+u*logNum M F x+f*logNum M F N
    let right := f*logNum M F (x*b)+u*logNum M F N
    Γ ⊢[PRAAx] le left right ⋏ le right (left+f*quo F M) := by
  intro F total left right
  let V := logNum M F (x*b)
  let C := logNum M F b+logNum M F x
  let D := logNum M F w+logNum M F N
  let R := quo F M
  let v := monus f u
  have off := harmonic_log_numerator_mul_bounds hM hN hw
    (le_congr (congrMul (.eqRefl M) aEq.eqSymm) (.eqRefl L) paid)
  have markedProduct := harmonic_log_numerator_mul_bounds hM hx hb paid
  have key : Γ ⊢[PRAAx] logNum M F (N*w) ≐ V := by
    ipra_congr (logNum (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl M,.eqRefl F,aEq] using [logNum,V]
  have onLo : Γ ⊢[PRAAx] le C V := le_congr (add_comm _ _) (.eqRefl _) markedProduct.andE₁
  have onHi : Γ ⊢[PRAAx] le V (C+R) := le_congr (.eqRefl _) (congrAdd (add_comm _ _) (.eqRefl _)) markedProduct.andE₂
  have offLo : Γ ⊢[PRAAx] le D V := le_congr (add_comm _ _) key off.andE₁
  have offHi : Γ ⊢[PRAAx] le V (D+R) := le_congr key (congrAdd (add_comm _ _) (.eqRefl _)) off.andE₂
  have split := eq_add_of_le hu
  have eqLeft : Γ ⊢[PRAAx] (u*C+v*D)+u*logNum M F N ≐ left := by
    have ln := congrMul split (.eqRefl (logNum M F N))
    ipra_lc [C,D,v,left,total] -natEq ln
  have eqRight : Γ ⊢[PRAAx] (u*V+v*V)+u*logNum M F N ≐ right := by
    have lv := congrMul split (.eqRefl V)
    ipra_lc [v,right,V] -natEq lv
  have low := add_le_add_right (u*logNum M F N)
    (add_le_add₂ (mul_le_mul_left u onLo) (mul_le_mul_left v offLo))
  have high := add_le_add_right (u*logNum M F N)
    (add_le_add₂ (mul_le_mul_left u onHi) (mul_le_mul_left v offHi))
  have expense : Γ ⊢[PRAAx] (u*(C+R)+v*(D+R))+u*logNum M F N ≐ left+f*R := by
    have lr := congrMul split (.eqRefl R)
    ipra_lc [C,D,v] natEq eqLeft -natEq lr
  exact .andI (le_congr eqLeft eqRight low) (le_congr eqRight expense high)

variable {Δ : List (Fm PTm 1)}

/-- Specialize to the same place count and cutoff as the signed gain. -/
theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (guards : Δ ⊢[PRAAx] ready (data s x t B P) (PrimeRemainderCofinalPlaces.totalPlaceCount x))
    (hM : Δ ⊢[PRAAx] le one M) (paid : Δ ⊢[PRAAx] le (M*(x*(data s x t B P).base)) L) :
    let z := data s x t B P
    let F := fact L
    let u := length z.places
    let f := fullCount s.leftModulus x
    let A := meanNumerator u f M F x z.far z.base
    let left := A+u*logNum M F x+f*logNum M F z.far
    let right := f*logNum M F (x*z.base)+u*logNum M F z.far
    Δ ⊢[PRAAx] le left right ⋏ le right (left+f*quo F M) := by
  intro z F u f A left right
  unfold ready at guards
  ipra_rcases guards as ⟨_,_,_,hQ,_,hx,hN,hb,div,_,_,_,_⟩
  have oneQ := le_trans Common.one_le_two hQ
  have weights := split_weight_bounds z.conductor x z.far z.base oneQ hx hN hb div
  have marked := (cofinal_count_bounds s x t large srcF.andE₁ six).andE₂
  exact weighted x z.far z.base (offWeight x z.far z.base) u f M L hM hx (le_trans hx hN) hb
    weights.andE₂.andE₂.andE₁ marked weights.andE₂.andE₂.andE₂.andE₂ paid

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchMean
