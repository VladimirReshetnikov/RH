import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramRows

/-! # Multiplicities in the short column estimate

The number of factorial charges and the coefficient of the positive
level logarithm are at most f a each. The period error is multiplied
by the total row length, which is at most x⁶ f a. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve
open private box_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinalChain

variable {Γ : List (Fm PTm 1)}

/-- The diagram with the same lift, place and row indices at unit period
and zero factorial price. The argument p is the selected level prime. -/
def total (s : Inputs) (x t B p M L : PTm 1) :=
  let z := data s x t B p
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let b := z.base
  let k := z.rank
  let r := auxiliaryRank x
  let m := z.lifts
  let y := input k r (x*b) b (offWeight x z.far b)
  ap2 (sumF (lifts (rows true false))) m (pack c k r M L zero one y)+
    ap2 (sumF (lifts (rows false true))) m (pack u k r M L zero one y)+
    ap2 (sumF (lifts (rows false false))) m (pack (monus f (c+u)) k r M L zero one y)

private theorem per_place (x k r b : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le (x*b+k*b+b) (pw x (num 6)*b) := by
  have h₁ : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  have square : Γ ⊢[PRAAx] le (x+two) (x*x) := by ipra_le! with [hx,mul_le_mul_left x hx]
  have spare := le_trans (le_congr (.eqRefl _) (Common.pw_two x).eqSymm square)
    (pw_le_pw_exp h₁ (show Γ ⊢[PRAAx] le two (num 5) by ipra_le!))
  have bound : Γ ⊢[PRAAx] le (x+k+one) (pw x (num 6)) := by
    ipra_rw [pw_succ x (num 5)]
    ipra_le! with [spare,hr,hk,mul_le_mul_left (pw x (num 5)) hx]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right b bound)

theorem cofinal (s : Inputs) (x t B p M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    let m := z.lifts
    let k := z.rank
    let r := auxiliaryRank x
    let f := fullCount s.leftModulus x
    let b := z.base
    let w := offWeight x z.far b
    Γ ⊢[PRAAx] le (total s x t B p M L) (pw x (num 6)*f*(x*b)) ⋏
      le (f*m*finalRank k m r) (f*(x*b)) ⋏ le (f*m*pw r (num 8)) (f*(x*b)) ⋏
      guards m k r (x*b) b w := by
  intro z m k r f b w
  let h := pw r (num 8)
  let g := h*h
  let T := finalRank k m r
  let c := totalPlaceCount x
  let u := length z.places
  let v := monus f (c+u)
  ipra_rcases TerminalGainCofinalSource.geometry s x t B p srcF srcG large hB as
    ⟨hx,hr,hm,kEnd,hb,hw,_,rMin⟩
  have cap := size x m r k hx hr hm kEnd
  have xr := le_trans (le_base_pw (show Γ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin
  have mr := le_trans cap.andE₁ xr
  have hk : Γ ⊢[PRAAx] le one k :=
    Common.one_le_monus_of_lt m (succ r) (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
      (add_le_add_right one mr))
  have ht : Γ ⊢[PRAAx] le one T := le_trans hk (le_add_right _ _)
  have hh : Γ ⊢[PRAAx] le one h := pw_one_le (le_trans (le_trans (by ipra_le!) hx) xr) _
  have hg := Common.one_le_mul h h hh hh
  have prod : Γ ⊢[PRAAx] le (T*g) b := le_trans cap.andE₂ hb
  have small : Γ ⊢[PRAAx] le g b :=
    le_trans (le_congr (one_mul g) (.eqRefl _) (mul_le_mul_right g ht)) prod
  have slots : Γ ⊢[PRAAx] le T b :=
    le_trans (le_congr (Common.mul_one_right T) (.eqRefl _) (mul_le_mul_left T hg)) prod
  have half : Γ ⊢[PRAAx] le h b :=
    le_trans (le_congr (Common.mul_one_right h) (.eqRefl _) (mul_le_mul_left h hh)) small
  have ok : Γ ⊢[PRAAx] guards m k r (x*b) b w :=
    .andI hk (.andI hw (.andI (TerminalGainArchLiftDiagrams.half_gap_paid m r (le_trans hx xr) mr)
      (.andI prod (box_bounds x b w g hx hb hw small).andE₁)))
  have count : Γ ⊢[PRAAx] f ≐ c+u+v :=
    eq_add_of_le (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have rowsCap := add_le_add₂
    (add_le_add₂ (block true false m c k r (x*b) b w M L ok) (block false true m u k r (x*b) b w M L ok))
    (block false false m v k r (x*b) b w M L ok)
  have bound : Γ ⊢[PRAAx] le (total s x t B p M L) (f*(m*(x*b+k*b+b))) := by
    refine le_congr (.eqRefl _) ?_ rowsCap
    ipra_lc -𝔞 (m*(x*b+k*b+b))*natEq count
  have paid := mul_le_mul_left f (Common.mul_le_mul cap.andE₁ (per_place x k r b hx hr kEnd))
  have within (d : PTm 1) (hd : Γ ⊢[PRAAx] le d b) : Γ ⊢[PRAAx] le (f*m*d) (f*(x*b)) :=
    le_congr (mul_assoc f m d).eqSymm (.eqRefl _) (mul_le_mul_left f (Common.mul_le_mul cap.andE₁ hd))
  exact .andI (le_trans bound (le_congr (.eqRefl _) (by ipra_ring) paid))
    (.andI (within T slots) (.andI (within h half) ok))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
