import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchBranchReserve

/-! The source's actual row slack sums fit in the other half of the
cubic-logarithm error, allowing thirty logarithms per slack box. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchRowReserve

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainCofinalSource (data)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def finalRank (k m r : PTm n) := k+m*(num 5*r+one)

private theorem size (x m r k : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le m x ⋏ le (finalRank k m r*(pw r (num 8)*pw r (num 8))) (pw x (num 124)) := by
  have x₂ : Γ ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  have x₁ := le_trans Common.one_le_two x₂
  have mCap := Common.le_of_sq_le (le_trans hm (mul_le_mul_right x hx))
  have three : Γ ⊢[PRAAx] le (num 3) (pw x two) :=
    le_trans (show Γ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!)
      (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two x₂))
  have rCap : Γ ⊢[PRAAx] le r (pw x (num 7)) :=
    le_trans hr (le_congr (.eqRefl _) ((pw_add x two (num 5)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl x))) (mul_le_mul_right (pw x (num 5)) three))
  let A := pw x (num 7)
  have A₁ := pw_one_le x₁ (num 7)
  have kBound : Γ ⊢[PRAAx] le k (pw x (num 8)) := by
    have k2 : Γ ⊢[PRAAx] le (succ r) (two*A) := by ipra_le! with [rCap,A₁] using [A]
    exact le_trans (le_trans hk k2)
      (le_congr (mul_comm _ _) (pw_succ x (num 7)).eqSymm (mul_le_mul_left A x₂))
  have six : Γ ⊢[PRAAx] le (num 6) (pw x (num 3)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 6) (num 8) by ipra_le!)
      (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw (num 3) x₂))
  have step : Γ ⊢[PRAAx] le (num 5*r+one) (pw x (num 10)) := by
    have under : Γ ⊢[PRAAx] le (num 5*r+one) (A*num 6) := by
      ipra_le! with [mul_le_mul_left (num 5) rCap,A₁] using [A]
    exact le_trans under (le_congr (.eqRefl _) ((pw_add x (num 7) (num 3)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl x))) (mul_le_mul_left A six))
  have added : Γ ⊢[PRAAx] le (m*(num 5*r+one)) (pw x (num 11)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ x (num 10)).eqSymm)
      (Common.mul_le_mul mCap step)
  have fit : Γ ⊢[PRAAx] le (finalRank k m r) (pw x (num 12)) := by
    have up := le_trans kBound (pw_le_pw_exp x₁ (show Γ ⊢[PRAAx] le (num 8) (num 11) by ipra_le!))
    have twice := add_le_add₂ up added
    have shape : Γ ⊢[PRAAx] pw x (num 11)+pw x (num 11) ≐ pw x (num 11)*two := by ipra_ring
    exact le_trans (le_congr (.eqRefl _) shape twice)
      (le_congr (.eqRefl _) (pw_succ x (num 11)).eqSymm (mul_le_mul_left _ x₂))
  have squareGap : Γ ⊢[PRAAx] le (pw r (num 8)*pw r (num 8)) (pw x (num 112)) :=
    le_congr ((congrAp2 powF (by ipra_ring) (.eqRefl r)).eqTrans (pw_add r (num 8) (num 8)))
      ((pw_pow x (num 7) (num 16)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl x)))
      (pw_le_pw (num 16) rCap)
  exact .andI mCap (le_congr (.eqRefl _) ((pw_add x (num 12) (num 112)).eqSymm.eqTrans
    (congrAp2 powF (by ipra_ring) (.eqRefl x))) (Common.mul_le_mul fit squareGap))

theorem paid (x b w m r k f A F : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hk : Γ ⊢[PRAAx] le k (succ r))
    (hb : Γ ⊢[PRAAx] le (pw x (num 124)) b)
    (hw : Γ ⊢[PRAAx] le w b)
    (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] le (two*(F*F)*(num 30*f*m*A*(b+w+finalRank k m r*(pw r (num 8)*pw r (num 8)))))
      (f*(x*b)*pw A (num 3)) := by
  have bounds := size x m r k hx hr hm hk
  have slack : Γ ⊢[PRAAx] le (b+w+finalRank k m r*(pw r (num 8)*pw r (num 8))) (num 3*b) := by
    ipra_le! with [hw,le_trans bounds.andE₂ hb]
  have pot := Common.mul_le_mul bounds.andE₁ slack
  have lhs : Γ ⊢[PRAAx] le (two*(F*F)*(num 30*f*m*A*(b+w+finalRank k m r*(pw r (num 8)*pw r (num 8)))))
      (num 180*(F*F)*(f*(x*b)*A)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 60*(F*F)*f*A) pot)
  have square : Γ ⊢[PRAAx] le (num 256*(F*F)) (A*A) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul logs logs)
  have small : Γ ⊢[PRAAx] le (num 180*(F*F)) (A*A) :=
    le_trans (mul_le_mul_right (F*F) (show Γ ⊢[PRAAx] le (num 180) (num 256) by ipra_le!)) square
  have cube : Γ ⊢[PRAAx] (A*A)*A ≐ pw A (num 3) :=
    (congrMul (Common.pw_two A) (.eqRefl A)).eqSymm.eqTrans (pw_succ A two).eqSymm
  exact le_trans lhs (le_congr (mul_comm _ _) ((by ipra_ring :
    Γ ⊢[PRAAx] f*(x*b)*A*(A*A) ≐ f*(x*b)*((A*A)*A)).eqTrans (congrMul (.eqRefl _) cube))
    (mul_le_mul_left (f*(x*b)*A) small))

variable {Δ : List (Fm PTm 1)}

export TerminalGainCofinalSource (geometry)

theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (fit : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*z.base) L) :
    let z := data s x t B P
    let b := z.base
    let w := offWeight x z.far b
    let r := auxiliaryRank x
    let F := fact L
    let A := logNum M F b
    let m := z.lifts
    let f := z.placeCount
    Δ ⊢[PRAAx] le (two*(F*F)*(num 30*f*m*A*(b+w+finalRank z.rank m r*(pw r (num 8)*pw r (num 8)))))
      (f*(x*b)*pw A (num 3)) := by
  intro z b w r F A m f
  ipra_rcases geometry s x t B P srcF srcG large hB as ⟨hx,hr,hm,hk,hb,hw,wide,_⟩
  have logs := log_lower M F b hM wide (le_trans fit (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  exact paid x b w m r z.rank f A F hx hr hm hk hb hw logs

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchRowReserve
