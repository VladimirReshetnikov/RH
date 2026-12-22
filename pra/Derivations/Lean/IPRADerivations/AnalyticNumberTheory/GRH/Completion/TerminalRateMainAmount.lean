import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirection

/-! The lift count pays the sparsity of the selected places. The
remaining rank pays half of the fifth power of the near cutoff,
yielding a lower bound on the rank-weighted direction amount. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMainAmount

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (cofinal_full_count_bound fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (amount scale)

variable {Γ : List (Fm PTm 1)}

private theorem half (x m r : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 8) x)
    (cap : Γ ⊢[PRAAx] le (m*m) (num 4*x)) (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    Γ ⊢[PRAAx] le (pw x (num 5)) (two*monus (succ r) m) := by
  have small := le_trans (le_congr (.eqRefl _) (Common.pw_two m) (le_base_pw Common.one_le_two)) cap
  have twice : Γ ⊢[PRAAx] le (two*m) (pw x (num 5)) :=
    le_trans (mul_le_mul_left two small) (by ipra_pow_le with [hx])
  ipra_le sl twice + 2*sl hr + 2*sl (Common.le_add_monus (succ r) m) + 2

theorem capacity (s : Inputs) (x t B P : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let z := data s x t B P
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le f (length z.places*z.lifts) ⋏ le (pw x (num 5)) (two*z.rank) := by
  intro z f
  let a := (atNear s x t).geometry.scale
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,room,wide,_⟩
  have hx : Γ ⊢[PRAAx] le (num 8) x :=
    le_trans (le_trans (by ipra_le!) wide) (le_trans (le_base_pw (Common.one_le_succ (num 2499))) room)
  have rank := admissible_rank_bounds x (le_trans (by ipra_le!) hx)
  have covers : Γ ⊢[PRAAx] le (pw a (num 5)) z.lifts := by
    apply Common.le_of_sq_le
    exact le_trans (by ipra_pow_le with [wide] using [a]) (le_trans room rank.andE₁)
  exact .andI (le_trans (cofinal_full_count_bound s x t large hq six)
    (mul_le_mul_left (length z.places) covers))
    (half x z.lifts _ hx rank.andE₂.andE₁ rank.andE₂.andE₂.andE₁)

theorem lower (s : Inputs) (x t B D M L : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (low : Γ ⊢[PRAAx] le (num 13*scale s x t B M L) (amount s x t B D M L)) :
    let z := data s x t B (level s x t D)
    let f := fullCount s.leftModulus x
    let A := logNum M (fact L) z.base
    Γ ⊢[PRAAx] le (num 6*pw x (num 4)*f*(x*z.base)*fact z.far*levelPower f*A)
      (z.lifts*z.rank*amount s x t B D M L) := by
  intro z f A
  have cap := capacity s x t B (level s x t D) large hq six
  have fit := Common.mul_le_mul cap.andE₂ cap.andE₁
  have h : Γ ⊢[PRAAx] le (pw x (num 4)*x*f) (two*z.rank*(length z.places*z.lifts)) :=
    le_congr (congrMul (pw_succ x (num 4)) (.eqRefl _)) (.eqRefl _) fit
  have paid := mul_le_mul_left (num 6*z.base*fact z.far*levelPower f*A) h
  have main : Γ ⊢[PRAAx] le
      (num 13*(fact z.far*levelPower f*(length z.places*z.base+monus f (length z.places)*
        PrimeRemainderPlaceWeights.offWeight x z.far z.base)*A)) (amount s x t B D M L) := low
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) paid)
    (le_trans (by ipra_le!) (mul_le_mul_left (z.lifts*z.rank) main))

#print axioms capacity
#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateMainAmount
