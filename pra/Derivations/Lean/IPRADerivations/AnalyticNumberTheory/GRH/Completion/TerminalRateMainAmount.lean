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
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds place_ratio_payment)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (amount scale)

variable {Γ : List (Fm PTm 1)}

private theorem half (x m r : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 8) x) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] le (m*m) (num 4*x)) (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    Γ ⊢[PRAAx] le (pw x (num 5)) (two*monus (succ r) m) := by
  have small : Γ ⊢[PRAAx] le m (num 4*x) :=
    le_trans (le_congr (one_mul m) (.eqRefl _) (mul_le_mul_right m hm)) cap
  have room := mul_le_mul_right x (le_trans hx (le_base_pw (Common.one_le_succ (num 3))))
  have twice : Γ ⊢[PRAAx] le (two*m) (pw x (num 5)) := by
    exact le_trans (mul_le_mul_left two small) (le_congr (by ipra_ring) (pw_succ x (num 4)).eqSymm room)
  have fit : Γ ⊢[PRAAx] le m (succ r) := by ipra_le! with [twice,hr]
  ipra_le! with [twice,hr,eq_add_of_le fit]

theorem capacity (s : Inputs) (x t B P : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let z := data s x t B P
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le f (length z.places*z.lifts) ⋏ le (pw x (num 5)) (two*z.rank) := by
  intro z f
  let a := (atNear s x t).geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,phiRoom,_,room,wide,_⟩
  have hx : Γ ⊢[PRAAx] le (num 8) x :=
    le_trans (le_trans (by ipra_le!) wide) (le_trans (le_base_pw (Common.one_le_succ (num 2499))) room)
  have rank := admissible_rank_bounds x (le_trans (by ipra_le!) hx)
  have covers : Γ ⊢[PRAAx] le (pw a (num 12)) z.lifts := by
    apply Common.le_of_sq_le
    have sq := (pw_add (Γ := Γ) a (num 12) (num 12)).eqSymm
    exact le_congr sq.eqSymm (.eqRefl _) (le_trans
      (pw_le_pw_exp (le_trans (by ipra_le!) wide) (by ipra_le!)) (le_trans room rank.andE₁))
  have mod : Γ ⊢[PRAAx] le (phi s.leftModulus) (pw a (num 6)) :=
    le_trans (by ipra_le! with [phiRoom] using [a]) (le_base_pw (Common.one_le_succ (num 5)))
  have fit := place_ratio_payment a a u c (phi s.leftModulus) (le_refl _) ratio.andE₂ mod
  have read : Γ ⊢[PRAAx] f ≐ c*phi s.leftModulus := full_count_eq s.leftModulus x hq six
  exact .andI (le_congr read.eqSymm (.eqRefl _) (le_trans fit (mul_le_mul_left u covers)))
    (half x z.lifts _ hx (pw_one_le Common.one_le_two _) rank.andE₂.andE₁ rank.andE₂.andE₂.andE₁)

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
