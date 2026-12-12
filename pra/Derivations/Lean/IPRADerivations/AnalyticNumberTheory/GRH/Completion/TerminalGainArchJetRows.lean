import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelReadback
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree

/-! Adding boxes to a jet row costs its logarithmic weight,
the period adjustment and a bounded observation error. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetRows

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialThree (fact_le_falling)
open LeanProofs.IPRA.Analysis.RationalCofactorMinorBounds (factorial_mono)
open TerminalGainArchLevelReadback (log_mono)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jet (M L period j : PTm n) := logNum M (fact L) (fact j)+j*period

/-- The actual logarithm of a jet factorial has the same bounded
growth as its row length, with two mesh units per added box. -/
theorem above (l r e B M L period : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r+e))
    (box : Γ ⊢[PRAAx] le (r+e) B)
    (paid : Γ ⊢[PRAAx] le (M*(fact r*pw B e)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (jet M L period l)
      (jet M L period r+e*(logNum M F B+period+two*quo F M)) := by
  intro F
  let R := fact r
  let H := pw B e
  have hR : Γ ⊢[PRAAx] le one R := OrderTactics.factF_one_le _ _
  have hH := pw_one_le hB e
  have upper := le_trans (factorial_mono l (r+e) len)
    (le_trans (fact_le_falling r e) (mul_le_mul_left R (pw_le_pw e box)))
  have hProd := Common.one_le_mul R H hR hH
  have Hpaid : Γ ⊢[PRAAx] le (M*H) L :=
    le_trans (mul_le_mul_left M (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hR))) paid
  have log := log_mono M F (fact l) (R*H) hProd upper
  have split := (harmonic_log_numerator_mul_bounds hM hR hH paid).andE₂
  have power := (harmonic_log_numerator_pow_bounds hM hB Hpaid).andE₂
  have rem := mul_le_mul_right (quo F M) he
  ipra_le! with [log,split,power,rem,mul_le_mul_right period len] using [jet,F,R,H,logNum,harmonicLogNumerator]

/-- For boxes with total length at most the square of the weight
base, charge the sharper logarithm of that actual weight. -/
theorem above_at_weight (l r e b M L period : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] le l (r+e))
    (box : Γ ⊢[PRAAx] le (r+e) (pw b two))
    (paid : Γ ⊢[PRAAx] le (M*(fact r*pw (pw b two) e)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (jet M L period l)
      (jet M L period r+e*(two*logNum M F b+period+num 4*quo F M)) := by
  intro F
  let B := pw b two
  have hB := pw_one_le hb two
  have boxPaid : Γ ⊢[PRAAx] le (M*B) L := by
    have sub := le_base_pw (a := B) he
    have hR : Γ ⊢[PRAAx] le one (fact r) := OrderTactics.factF_one_le _ _
    exact le_trans (mul_le_mul_left M (le_trans sub (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ hR)))) paid
  have log := (harmonic_log_numerator_pow_bounds hM hb boxPaid).andE₂
  have bound := above l r e B M L period hM hB he len box paid
  ipra_le! with [bound,mul_le_mul_left e log] using [F,logNum,harmonicLogNumerator]

#print axioms above
#print axioms above_at_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetRows
