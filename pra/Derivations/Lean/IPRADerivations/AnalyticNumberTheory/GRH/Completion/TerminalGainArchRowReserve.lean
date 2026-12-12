import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchBranchReserve

/-! The source's actual row slack sums fit in the other half of the
cubic-logarithm error, allowing thirty logarithms per slack box. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchRowReserve

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open TerminalGainCofinalSource (data)
open private log_lower from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss
open private reflect_power from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelUpper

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
  have square := le_congr (Common.pw_two m).eqSymm (Common.pw_two x).eqSymm
    (le_trans hm (mul_le_mul_right x hx))
  have mCap := reflect_power m x two x₁ Common.one_le_two square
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

/-- The common row and rank bounds at the actual near and far cutoffs.
These are independent of the later harmonic-logarithm mesh. -/
theorem geometry (s : Inputs) (x t B P : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    let r := auxiliaryRank x
    Δ ⊢[PRAAx] le (num 4) x ⋏ le r (num 3*pw x (num 5)) ⋏ le (z.lifts*z.lifts) (num 4*x) ⋏
      le z.rank (succ r) ⋏ le (pw x (num 124)) z.base ⋏ le (offWeight x z.far z.base) z.base ⋏
      le (pw two (num 34)) z.base ⋏ le (pw x (num 5)) r := by
  intro z r
  let b := z.base
  let W := (atNear s x t).geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let q := z.conductor
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c W B srcF srcG baseLarge ratio.andE₁ (le_refl W) ratio.andE₂ hB
  have hx := scales.andE₁
  have ranks := admissible_rank_bounds x hx
  have near := scales.andE₂.andE₁
  have far := scales.andE₂.andE₂.andE₁
  have xN : Δ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have Nb : Δ ⊢[PRAAx] le N b := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have x124 : Δ ⊢[PRAAx] le (pw x (num 124)) b :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans near Nb)
  have guards := cofinal_guards s x t baseLarge
  have w₄ : Δ ⊢[PRAAx] le (num 4) W := le_trans (by ipra_le!) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have x₄ : Δ ⊢[PRAAx] le (num 4) x :=
    le_trans w₄ (le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent]))
      guards.andE₁.andE₁)
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have wide : Δ ⊢[PRAAx] le (pw two (num 34)) b :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (show Δ ⊢[PRAAx] le (num 34) (num 62501) by ipra_le!)
        (le_trans cfd.andE₁ (le_base_pw Common.one_le_two))))
      (le_trans cfd.andE₂.andE₂.andE₂.andE₁ Nb)
  have weights := split_weight_bounds q x N b cfd.andE₂.andE₁ hx xN (le_trans hx (le_trans xN Nb))
    scales.andE₂.andE₂.andE₂.andE₂.andE₁
  have hk : Δ ⊢[PRAAx] le z.rank (succ r) := Common.monus_le_self _ _
  ipra_split!
  · exact x₄
  · exact ranks.andE₂.andE₂.andE₂.andE₁
  · exact ranks.andE₂.andE₁
  · exact hk
  · exact x124
  · exact weights.andE₂.andE₂.andE₂.andE₁
  · exact wide
  · exact ranks.andE₂.andE₂.andE₁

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
