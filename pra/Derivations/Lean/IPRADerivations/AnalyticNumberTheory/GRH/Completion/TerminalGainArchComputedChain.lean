import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms

/-! The cofinal chain bound for the original computed diagram rows.
No pointwise row bounds are needed as inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchComputedChain

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainCofinalSource (data)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchDiagramPrograms (rows input shape_at)
open TerminalGainArchLiftDiagrams (half_gap_paid)
open TerminalGainArchScaledJet (jet)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {Γ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B P M L E V : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hM : Γ ⊢[PRAAx] le one M)
    (paid : let H := pw (data s x t B P).base two; Γ ⊢[PRAAx] le (M*(fact H*pw H H)) L)
    (prices : let F := fact L; let A := logNum M F (data s x t B P).base
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A)) :
    let z := data s x t B P
    let u := length z.places
    let f := z.placeCount
    let c := totalPlaceCount x
    let v := monus f (c+u)
    let m := z.lifts
    let k := z.rank
    let b := z.base
    let w := offWeight x z.far b
    let a := x*b
    let r := auxiliaryRank x
    let F := fact L
    let A := logNum M F b
    let J := jet M L E V
    let y := input k r a b w
    let first := ap2 (sumF (lifts (rows true false))) m (pack c k r M L E V y)
    let second := ap2 (sumF (lifts (rows false true))) m (pack u k r M L E V y)
    let last := ap2 (sumF (lifts (rows false false))) m (pack v k r M L E V y)
    let main := m*(c*J a+k*(u*J b+monus f u*J w))
    Γ ⊢[PRAAx] le (two*(F*F)*(first+second+last)) (two*(F*F)*main+E*f*a*pw A (num 3)) := by
  intro z u f c v m k b w a r F A J y first second last main
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B P srcF srcG large hB as ⟨hx,hr,hm,kEnd,_,_,_,rMin⟩
  have mr := le_trans (size x m r k hx hr hm kEnd).andE₁
    (le_trans (le_base_pw (show Γ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin)
  have r₄ := le_trans hx (le_trans (le_base_pw (show Γ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin)
  have hk : Γ ⊢[PRAAx] le one k :=
    Common.one_le_monus_of_lt m (succ r) (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
      (add_le_add_right one mr))
  have gap := half_gap_paid m r r₄ mr
  exact TerminalGainArchCofinalChain.cofinal (rows true false) (rows false true) (rows false false) s x t B P M L E V y
    srcF srcG six large hB hM paid prices
    (.andI (shape_at true false m c k r a b w hk gap)
      (.andI (shape_at false true m u k r a b w hk gap) (shape_at false false m v k r a b w hk gap)))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchComputedChain
