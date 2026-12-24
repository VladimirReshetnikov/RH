import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchMean

/-! The signed error in the weighted harmonic mean fits inside the
existing branch reserve. Use the prime log at the common horizon and
the original mesh floor. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramMean

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data cofinal_ready)
open TerminalRateDirectionBalance (branch)
open TerminalRateSchedule (window)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)

variable {Γ : List (Fm PTm 1)}

def defect (f u W X T Y : PTm 1) := monus (f*Y+u*T) (W+u*X+f*T)

private theorem absorb (f u W X T Y m a c M F P O : PTm 1)
    (mean : Γ ⊢[PRAAx] le (W+u*X+f*T) (f*Y+u*T) ⋏ le (f*Y+u*T) (W+u*X+f*T+f*quo F M))
    (mesh : Γ ⊢[PRAAx] le a M) (hM : Γ ⊢[PRAAx] le one M) (hc : Γ ⊢[PRAAx] le c f)
    (prime : Γ ⊢[PRAAx] le F P) (budget : Γ ⊢[PRAAx] le (f*m*P) O) :
    Γ ⊢[PRAAx] (W+u*X+f*T+defect f u W X T Y ≐ f*Y+u*T) ⋏
      le (two*c*m*a*defect f u W X T Y) (levelPower f*O) := by
  have eq := eq_add_of_le mean.andE₁
  have bound : Γ ⊢[PRAAx] le (defect f u W X T Y) (f*quo F M) :=
    by ipra_le! with [eq,mean.andE₂] using [defect]
  have step := le_trans (mul_le_mul_right (quo F M) mesh)
    (Division.mul_quo_le (Common.pos_of_one_le hM))
  have paid : Γ ⊢[PRAAx] le (c*m*(a*quo F M)) O :=
    le_trans (Common.mul_le_mul (mul_le_mul_right m hc) (le_trans step prime)) budget
  exact .andI eq.eqSymm (by
    ipra_le! with [mul_le_mul_left (two*c*m*a) bound,mul_le_mul_left (two*f) paid] using [levelPower])

theorem cofinal (s : Inputs) (x t B p M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (mesh : Γ ⊢[PRAAx] le (x*(data s x t B p).base) M)
    (win : Γ ⊢[PRAAx] window (data s x t B p))
    (paid : Γ ⊢[PRAAx] le (M*(x*(data s x t B p).base)) L)
    (levelPaid : let z := data s x t B p
      Γ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B p
    let a := x*z.base
    let f := fullCount s.leftModulus x
    let u := length z.places
    let F := fact L
    let P := logNum M F p
    let X := logNum M F x
    let T := logNum M F z.far
    let Y := logNum M F a
    let W := meanNumerator u f M F x z.far z.base
    let O := branch x z.lifts f F P
    Γ ⊢[PRAAx] (W+u*X+f*T+defect f u W X T Y ≐ f*Y+u*T) ⋏
      le (two*totalPlaceCount x*z.lifts*a*defect f u W X T Y) (levelPower f*O) := by
  intro z a f u F P X T Y W O
  have three : Γ ⊢[PRAAx] le (num 3) s.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have guards := cofinal_ready s x t B p srcF srcG large hB three four six
  have mean := TerminalGainArchMean.cofinal s x t B p M L srcF six large guards hM paid
  have cut := cofinal_cutoff_bounds s x t srcF srcG large
  have wide : Γ ⊢[PRAAx] le (pw two (num 34)) z.far :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (le_trans (by ipra_le!) cut.andE₁) (le_base_pw Common.one_le_two)))
      cut.andE₂.andE₂.andE₂.andE₁
  have log := log_lower M F p hM (le_trans wide win.andE₁)
    (le_trans (le_trans (mul_le_mul_left M win.andE₂) levelPaid)
      (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have hp : Γ ⊢[PRAAx] le F P := le_trans (by ipra_le!) log
  have places := TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six
  have hc : Γ ⊢[PRAAx] le (totalPlaceCount x) f := le_trans (le_add_right _ _) places.andE₂
  have hr : Γ ⊢[PRAAx] le one (auxiliaryRank x) :=
    pw_one_le (Common.one_le_succ two) _
  have reserve : Γ ⊢[PRAAx] le (f*z.lifts*P) O := by
    ipra_le! with [mul_le_mul_left (f*z.lifts*P) (pw_one_le hr (num 8))] using [O,branch]
  exact absorb f u W X T Y z.lifts a (totalPlaceCount x) M F P O mean mesh hM hc hp reserve

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramMean
