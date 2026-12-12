import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchFactorial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

/-! The cofinal near rank and weight base pay the entire Stirling
error of the source jet length. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetBudget

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalGainArchLevelReadback (log_mono)
open private log_lower from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paid (x m b M L : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (small : Γ ⊢[PRAAx] le x b)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hM : Γ ⊢[PRAAx] le (x*b) M) (hL : Γ ⊢[PRAAx] le (M*fact (x*b)) L) :
    let a := x*b
    let F := fact L
    Γ ⊢[PRAAx] le (m*(logNum M F (fact a)+a*F))
      (m*a*logNum M F a+a*logNum M F b) := by
  intro a F
  let logB := logNum M F b
  have hb := le_trans hx small
  have ha := Common.one_le_mul x b hx hb
  have hM₁ := le_trans ha hM
  have aLen : Γ ⊢[PRAAx] le (M*a) L :=
    le_trans (mul_le_mul_left M (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact a)) hL
  have bLe : Γ ⊢[PRAAx] le b a :=
    le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx)
  have bPaid := le_trans (mul_le_mul_left M bLe)
    (le_trans aLen (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have logLower := log_lower M F b hM₁ wide bPaid
  have oneLog : Γ ⊢[PRAAx] le (num 3*F) logB := by
    ipra_le! with [logLower] using [logB]
  have oneUnit : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM₁))
      (Division.mul_quo_le (Common.pos_of_one_le hM₁))
  have product := (harmonic_log_numerator_mul_bounds hM₁ hx hb aLen).andE₂
  have atB := log_mono M F x b hb small
  have logErr : Γ ⊢[PRAAx] le (logNum M F a+two*F) (num 3*logB) := by
    ipra_le! with [product, atB, oneLog, oneUnit] using [F,logB,logNum,harmonicLogNumerator]
  have mFour := le_trans (le_congr (.eqRefl m) (Common.pw_two m) (le_base_pw Common.one_le_two)) rank
  have bLarge : Γ ⊢[PRAAx] le (num 12) b := by
    have pow := le_congr (pw_numeral 2 4) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (show Γ ⊢[PRAAx] le (num 4) (num 34) by ipra_le!))
    exact le_trans (show Γ ⊢[PRAAx] le (num 12) (num 16) by ipra_le!) (le_trans pow wide)
  have mThree : Γ ⊢[PRAAx] le (num 3*m) a := by
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3) mFour))
      (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left x bLarge))
  have errorPaid : Γ ⊢[PRAAx] le (m*(logNum M F a+two*F)) (a*logB) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left m logErr)) (mul_le_mul_right logB mThree)
  have stirling := TerminalGainArchFactorial.upper a M L ha hM hL
  ipra_le! with [mul_le_mul_left m stirling,errorPaid] using [F,logB]

variable {Δ : List (Fm PTm 1)}

/-- At the original cofinal jet length the rank-weighted logarithm
of the factorial is bounded using the actual weight base. -/
theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le (x*(data s x t B P).base) M)
    (hL : Δ ⊢[PRAAx] le (M*fact (x*(data s x t B P).base)) L) :
    let z := data s x t B P
    let a := x*z.base
    let F := fact L
    Δ ⊢[PRAAx] le (z.lifts*(logNum M F (fact a)+a*F))
      (z.lifts*a*logNum M F a+a*logNum M F z.base) := by
  intro z a F
  let config := atNear s x t
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let scale := config.geometry.scale
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have values := selected_scale_separation s x t u c scale B srcF srcG baseLarge ratio.andE₁
    (le_refl scale) ratio.andE₂ hB
  have hx := values.andE₁
  have near := values.andE₂.andE₁
  have far := values.andE₂.andE₂.andE₁
  have hN : Δ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have xLe : Δ ⊢[PRAAx] le x z.base :=
    le_trans hN (le_trans (le_base_pw (Common.one_le_succ (num 999999))) far)
  have guards := cofinal_guards s x t baseLarge
  have s2 : Δ ⊢[PRAAx] le two scale := le_trans (by ipra_le!) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have x2 : Δ ⊢[PRAAx] le two x :=
    le_trans s2 (le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent]))
      guards.andE₁.andE₁)
  have wide : Δ ⊢[PRAAx] le (pw two (num 34)) z.base :=
    le_trans (pw_le_pw (num 34) (le_trans x2 hN))
      (le_trans (pw_le_pw_exp (le_trans hx hN) (by ipra_le!)) far)
  exact paid x z.lifts z.base M L hx xLe wide (admissible_rank_bounds x hx).andE₂.andE₁ hM hL

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetBudget
