import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchPlacePartition

/-! Pay the whole finite row-size reserve at the cofinal inputs.
Separate the original excess places, sparse large weights, and remaining places. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinalChain

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (full_count_eq)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainCofinalSource (data)
open TerminalGainArchChain (shape lifts pack)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchScaledJet (jet)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve
open private zero_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem box_bounds (x b w g : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (large : Γ ⊢[PRAAx] le (pw x (num 124)) b)
    (off : Γ ⊢[PRAAx] le w b) (gap : Γ ⊢[PRAAx] le g b) :
    Γ ⊢[PRAAx] le (x*b+(b+w+g)) (pw b two) ⋏
      le (b+g) (pw b two) ⋏ le (w+g) (pw b two) ⋏ le g (pw b two) := by
  have hx₁ := le_trans (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!) hx
  have hx₂ := le_trans (show Γ ⊢[PRAAx] le two (num 4) by ipra_le!) hx
  have twice := mul_le_mul_left x hx₂
  have hxx : Γ ⊢[PRAAx] le (x+num 3) (x*x) := by ipra_le! with [twice,hx]
  have hb := le_trans (le_congr (.eqRefl _) (Common.pw_two x).eqSymm hxx)
    (le_trans (pw_le_pw_exp hx₁ (show Γ ⊢[PRAAx] le two (num 124) by ipra_le!)) large)
  have cost : Γ ⊢[PRAAx] le ((x+num 3)*b) (pw b two) :=
    le_congr (.eqRefl _) (Common.pw_two b).eqSymm (mul_le_mul_right b hb)
  have first : Γ ⊢[PRAAx] le (x*b+(b+w+g)) (pw b two) := by ipra_le! with [cost,off,gap]
  have next : Γ ⊢[PRAAx] le (b+g) (pw b two) := by ipra_le! with [first]
  ipra_split!
  · exact first
  · exact next
  · exact le_trans (add_le_add_right g off) next
  · exact le_trans (le_add_left _ _) next

variable {Δ : List (Fm PTm 1)}

/-- The slack in the actual three place blocks uses at most one half of the
error unit. The inputs still describe the diagrams of the required lift
family, using one row program per place type. -/
theorem cofinal (excess heavy other : PTm 2) (s : Inputs) (x t B P M L E V y : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (paid : let H := pw (data s x t B P).base two; Δ ⊢[PRAAx] le (M*(fact H*pw H H)) L)
    (prices : let F := fact L; let A := logNum M F (data s x t B P).base
      Δ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A))
    (geometry : let z := data s x t B P
      let u := length z.places
      let b := z.base
      let w := offWeight x z.far b
      let a := x*b
      let r := auxiliaryRank x
      let g := pw r (num 8)*pw r (num 8)
      let c := totalPlaceCount x
      Δ ⊢[PRAAx] shape excess z.lifts c y z.rank r a w (b+w+g) g ⋏
        shape heavy z.lifts u y z.rank r zero b (b+w+g) g ⋏
        shape other z.lifts (monus z.placeCount (c+u)) y z.rank r zero w (b+w+g) g) :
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
    let first := ap2 (sumF (lifts excess)) m (pack c k r M L E V y)
    let second := ap2 (sumF (lifts heavy)) m (pack u k r M L E V y)
    let last := ap2 (sumF (lifts other)) m (pack v k r M L E V y)
    let main := m*(c*J a+k*(u*J b+monus f u*J w))
    Δ ⊢[PRAAx] le (two*(F*F)*(first+second+last)) (two*(F*F)*main+E*f*a*pw A (num 3)) := by
  intro z u f c v m k b w a r F A J first second last main
  let T := finalRank k m r
  let g := pw r (num 8)*pw r (num 8)
  let U := b+w+T*g
  let C := num 30*E*A
  let R := num 30*f*m*A*U
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B P srcF srcG large hB as ⟨hx,hr,hm,kEnd,bLarge,hw,_,rMin⟩
  have h₁ : Δ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  have sizeCap := size x m r k hx hr hm kEnd
  have rLarge := le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin
  have r₁ : Δ ⊢[PRAAx] le one r := le_trans h₁ rLarge
  have hb : Δ ⊢[PRAAx] le one b := le_trans (pw_one_le h₁ _) bLarge
  have hk : Δ ⊢[PRAAx] le one k :=
    Common.one_le_monus_of_lt m (succ r) (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right one (le_trans sizeCap.andE₁ rLarge)))
  have t₁ := le_trans hk (le_add_right k (m*(num 5*r+one)))
  have g₁ : Δ ⊢[PRAAx] le one g := by ipra_pos [r₁] using [g]
  have gap : Δ ⊢[PRAAx] le g b :=
    le_trans (le_congr (one_mul g) (.eqRefl (T*g)) (mul_le_mul_right g t₁)) (le_trans sizeCap.andE₂ bLarge)
  have boxes := box_bounds x b w g hx bLarge hw gap
  have firstBound : Δ ⊢[PRAAx] le first (m*(c*(J a+k*J w+U*C))) :=
    TerminalGainArchChain.chain excess m c M L E V b k r a w w y hM hb hk g₁
      (.andI boxes.andE₁ (.andI boxes.andE₂.andE₂.andE₁ boxes.andE₂.andE₂.andE₂)) paid prices geometry.andE₁
  have zeroBox : Δ ⊢[PRAAx] le (zero+(b+w+g)) (pw b two) :=
    le_trans (add_le_add_right _ (zero_le a)) boxes.andE₁
  have secondBound : Δ ⊢[PRAAx] le second (m*(u*(J zero+k*J b+U*C))) :=
    TerminalGainArchChain.chain heavy m u M L E V b k r zero b w y hM hb hk g₁
      (.andI zeroBox (.andI boxes.andE₂.andE₁ boxes.andE₂.andE₂.andE₂)) paid prices geometry.andE₂.andE₁
  have lastBound : Δ ⊢[PRAAx] le last (m*(v*(J zero+k*J w+U*C))) :=
    TerminalGainArchChain.chain other m v M L E V b k r zero w w y hM hb hk g₁
      (.andI zeroBox (.andI boxes.andE₂.andE₂.andE₁ boxes.andE₂.andE₂.andE₂)) paid prices geometry.andE₂.andE₂
  have fullEq : Δ ⊢[PRAAx] FinalLevelPlaceCount.fullCount s.leftModulus x ≐ f :=
    full_count_eq s.leftModulus x srcF.andE₁ six
  have fitCount : Δ ⊢[PRAAx] le (c+u) f := le_congr (.eqRefl _) fullEq
    (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have allCount : Δ ⊢[PRAAx] f ≐ c+u+v := eq_add_of_le fitCount
  have offCount : Δ ⊢[PRAAx] monus f u ≐ c+v :=
    (congrMonus (allCount.eqTrans (by ipra_ring)) (zero_add u).eqSymm).eqTrans
      ((monus_add_add (c+v) zero u).eqTrans (monus_zero _))
  have charge : Δ ⊢[PRAAx]
      m*(c*(J a+k*J w+U*C))+m*(u*(J zero+k*J b+U*C))+m*(v*(J zero+k*J w+U*C)) ≐ main+E*R := by
    have eqPay := congrMul allCount (.eqRefl (m*U*C))
    have eqOff := congrMul offCount (.eqRefl (m*k*J w))
    have j₀ : Δ ⊢[PRAAx] (m*(u+v))*J zero ≐ (m*(u+v))*zero := congrMul (.eqRefl _) (zero_cost M L E V)
    ipra_lc [main,R,C] -natEq eqPay -natEq eqOff + natEq j₀
  have whole := le_congr (.eqRefl (first+second+last)) charge (add_le_add₂ (add_le_add₂ firstBound secondBound) lastBound)
  let H := pw b two
  have hbH : Δ ⊢[PRAAx] le b H := le_base_pw Common.one_le_two
  have hP : Δ ⊢[PRAAx] le one (pw H H) := pw_one_le (pw_one_le hb two) H
  have cover : Δ ⊢[PRAAx] le b (fact H*pw H H) :=
    le_trans hbH (le_trans (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact H)
      (le_congr (Common.mul_one_right (fact H)) (.eqRefl _) (mul_le_mul_left (fact H) hP)))
  have fit := le_trans (mul_le_mul_left M cover) paid
  have budget := TerminalGainArchRowReserve.cofinal s x t B P M L srcF srcG large hB hM fit
  have pay : Δ ⊢[PRAAx] le (E*(two*(F*F)*R)) (E*(f*a*pw A (num 3))) := mul_le_mul_left E budget
  exact le_trans (mul_le_mul_left (two*(F*F)) whole)
    (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (two*(F*F)*main) pay))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCofinalChain
