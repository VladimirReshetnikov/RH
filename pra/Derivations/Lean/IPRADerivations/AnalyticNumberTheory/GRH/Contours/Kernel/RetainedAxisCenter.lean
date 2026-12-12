import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedNonrealAxisCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareDecision

/-! A primitive-recursive bounded search chooses the correct proof for
the original center value of any live generated nonprincipal character. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisCenter

open_ipra
open LeanProofs.IPRA.Analysis

open GeneratedExponentTables (count)
open GeneratedCharacterSquareDecision (witness square_cases)
open RetainedTaylorEvaluationName (nameF)
open RetainedRealAxisCenter (centerData)
open RetainedEulerCenterReadback (lipschitz squareCap)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalLowerBounds (lower)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both branches use the same explicit shift denominator as the
nonreal Euler payment. -/
def centerDenominator (q J : PTm n) : PTm n := RetainedNonrealAxisCenter.shift q J J

def centerClock (q o J : PTm n) : PTm n :=
  RetainedRealAxisCenter.centerClock q+RetainedNonrealAxisCenter.centerClock q o J J

private theorem le_mul_by_positive {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a*b) := by ipra_le! with [hb]

private theorem le_positive_mul {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (b*a) := by ipra_le! with [hb]

private theorem modulus_le_lipschitz (q J : PTm n) :
    Γ ⊢[PRAAx] le q (lipschitz q J) := by
  let R := outerNumerator J
  have pos : Γ ⊢[PRAAx] le one (pw two (num 11)*pw (succ (anchor J)) two*(R*R)) := by ipra_pos
  have hM := le_trans (le_succ_self q) (le_positive_mul pos)
  ipra_le! with [hM] using [R, lipschitz, RetainedTaylorValueLipschitz.cap, magnitude]

/-- The common denominator has enough room for the real-character branch's
explicit cutoff margin. -/
theorem denominator_ge (q J : PTm n) :
    Γ ⊢[PRAAx] le (num 4*q*lipschitz q J) (centerDenominator q J) := by
  let L := lipschitz q J
  let C := num 12*L
  let M := squareCap q J*two
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos using [C, L, lipschitz]
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos using [M, squareCap]
  have hSquare : Γ ⊢[PRAAx] le (q*L) (pw C two) := by
    ipra_le! with [mul_le_mul_right L (modulus_le_lipschitz q J), Common.pw_two C] using [C, L]
  have hPow := le_trans hSquare (pw_le_pw_exp hC (show Γ ⊢[PRAAx] le two (num 4) by ipra_le!))
  have h4 : Γ ⊢[PRAAx] le (num 4*q*L) (NonrealEulerCenterPayment.requiredDenominator C M) :=
    le_trans (show Γ ⊢[PRAAx] le (num 4*q*L) (num 128*pw C (num 4)) by ipra_le! with [hPow])
      (le_mul_by_positive hM)
  exact le_trans h4 (le_trans (le_succ_self _) (NonrealEulerCenterPayment.cube_scale_pays C M))

theorem denominator_positive (q J : PTm n) :
    Γ ⊢[PRAAx] le one (centerDenominator q J) := by ipra_pos using [centerDenominator]

/-- Every live retained character has a uniform explicit lower bound on
the original Taylor value at one, with no branch premise. -/
theorem center_lower (q o J s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (centerClock q o J) s) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData q o J)) (lipschitz q J) (centerDenominator q J) := by
  let E := centerDenominator q J
  let B := num 8*q
  let L := lipschitz q J
  let r := witness q o
  have hE := denominator_positive (Γ := Γ) q J
  have hden := denominator_ge (Γ := Γ) q J
  ipra_rcases square_cases q o as hprin | ⟨h1, h2⟩ with [hq, ho, hs, hE, hden]
  · exact lower_weaken _ L E two B hE (by ipra_pos using [B])
      (by ipra_le! with [hden] using [L, B])
      (RetainedRealAxisCenter.center_lower q o J s hq ho hprin (by ipra_le! with [hs] using [centerClock]))
  · exact RetainedNonrealAxisCenter.center_lower q o r J J s hq ho h1 h2
      (by ipra_le! with [hs] using [centerClock])

def apartClock (q o J : PTm n) : PTm n :=
  centerClock q o J+binaryLength (centerDenominator q J)

/-- The original real-axis Taylor name of any live character satisfies the
standard reciprocal input apartness guard. -/
theorem center_apart (q o J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart nameF (apartClock q o J) (centerData q o J) := by
  let h := apartClock q o J
  let t := GaussianNameReciprocal.anchor h
  let E := centerDenominator q J
  have ht : Γ ⊢[PRAAx] le (centerClock q o J) t := le_trans (le_add_right _ _) (le_add_right _ _)
  have den : Γ ⊢[PRAAx] le E (unit h) :=
    le_trans (binary_length_correct E).andE₁ (unit_monotone (by ipra_le! using [h, apartClock, E]))
  exact lower_weaken _ one (unit h) (lipschitz q J) E (by ipra_pos) (denominator_positive q J)
    (by ipra_le! with [den, show Γ ⊢[PRAAx] le one (lipschitz q J) by ipra_pos using [lipschitz]])
    (center_lower q o J t hq ho ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisCenter
