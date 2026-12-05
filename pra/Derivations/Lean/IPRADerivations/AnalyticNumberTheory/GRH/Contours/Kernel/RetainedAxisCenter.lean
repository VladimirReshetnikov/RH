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
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedCharacterSquareDecision (witness square_cases)
open GeneratedRealCharacterDigits (squarePrincipal)
open RetainedTaylorEvaluationName (nameF)
open RetainedRealAxisCenter (centerData)
open RetainedEulerCenterReadback (lipschitz squareCap)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open PrincipalRawPoleSample (lower_weaken)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both branches use the same explicit shift denominator as the
nonreal Euler payment. -/
def centerDenominator (q J : PTm n) : PTm n := RetainedNonrealAxisCenter.shift q J J

def centerClock (q o J : PTm n) : PTm n :=
  RetainedRealAxisCenter.centerClock q+RetainedNonrealAxisCenter.centerClock q o J J

private theorem le_mul_by_positive {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (a*b) :=
  le_congr (Common.mul_one_right a) (.eqRefl _) (mul_le_mul_left a hb)

private theorem le_positive_mul {a b : PTm n} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le a (b*a) :=
  le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hb)

private theorem modulus_le_lipschitz (q J : PTm n) :
    Γ ⊢[PRAAx] le q (lipschitz q J) := by
  let R := outerNumerator J
  let M := magnitude q J
  let T := M*R*R
  have p0 : Γ ⊢[PRAAx] le one (pw two (num 11)) := pw_one_le (Common.one_le_succ _) _
  have p1 : Γ ⊢[PRAAx] le one (pw (succ (anchor J)) two) := pw_one_le (Common.one_le_succ _) _
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hM : Γ ⊢[PRAAx] le q M :=
    le_trans (le_succ_self q) (le_trans (le_positive_mul p0) (le_mul_by_positive p1))
  have hT : Γ ⊢[PRAAx] le q T :=
    le_trans hM (le_trans (le_mul_by_positive hR) (le_mul_by_positive hR))
  exact le_trans hT (le_trans (le_add_left T (T*R)) (le_add_left (T*R+T) one))

/-- The common denominator has enough room for the real-character branch's
explicit cutoff margin. -/
theorem denominator_ge (q J : PTm n) :
    Γ ⊢[PRAAx] le (num 4*q*lipschitz q J) (centerDenominator q J) := by
  let L := lipschitz q J
  let C := num 12*L
  let M := squareCap q J*two
  have hL : Γ ⊢[PRAAx] le one L := le_add_right _ _
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (Common.one_le_succ (num 11)) hL
  have hM : Γ ⊢[PRAAx] le one M := positive_product _ _
    (le_trans (Common.one_le_succ one) (le_add_right _ _)) (Common.one_le_succ one)
  have cL : Γ ⊢[PRAAx] le L C := le_positive_mul (Common.one_le_succ (num 11))
  have hSquare : Γ ⊢[PRAAx] le (q*L) (pw C two) :=
    le_congr (.eqRefl _) ((pw_succ C one).eqTrans (congrMul (pw_one _) (.eqRefl _))).eqSymm
      (Common.mul_le_mul (le_trans (modulus_le_lipschitz q J) cL) cL)
  have hPow : Γ ⊢[PRAAx] le (q*L) (pw C (num 4)) :=
    le_trans hSquare (pw_le_pw_exp hC (le_of_eq_add (d := two) (by ipra_ring)))
  have h128 : Γ ⊢[PRAAx] le (num 4 : PTm n) (num 128) :=
    le_of_eq_add (d := num 124) (by ipra_ring)
  have h4 : Γ ⊢[PRAAx] le (num 4*q*L) (NonrealEulerCenterPayment.requiredDenominator C M) :=
    le_trans (le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) hPow))
      (mul_le_mul_right _ h128))
      (le_mul_by_positive hM)
  exact le_trans h4 (le_trans (le_succ_self _) (NonrealEulerCenterPayment.cube_scale_pays C M))

theorem denominator_positive (q J : PTm n) :
    Γ ⊢[PRAAx] le one (centerDenominator q J) := pw_one_le (Common.one_le_succ _) _

/-- Every live retained character has a uniform explicit lower bound on
the original Taylor value at one, with no branch premise. -/
theorem center_lower (q o J s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le (centerClock q o J) s) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (centerData q o J)) (lipschitz q J) (centerDenominator q J) := by
  let E := centerDenominator q J
  let B := num 8*q
  let L := lipschitz q J
  let z := ap2 nameF s (centerData q o J)
  let r := witness q o
  have hE := denominator_positive (Γ := Γ) q J
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 7)) (Common.one_le_of_pos hq)
  have h₁ := le_trans (le_add_right (RetainedRealAxisCenter.centerClock q) _) hs
  have h₂ := le_trans (le_add_left (RetainedNonrealAxisCenter.centerClock q o J J) _) hs
  refine .orE (square_cases q o) ?_ ?_
  · have hfit : (squarePrincipal q o::Γ) ⊢[PRAAx] le (L*B) (two*E) :=
      le_congr (by dsimp only [B,L]; ipra_ring) (.eqRefl _)
        (mul_le_mul_left two (denominator_ge q J))
    exact lower_weaken z L E two B hE.wk hB.wk hfit
      (RetainedRealAxisCenter.center_lower q o J s hq.wk ho.wk Prf.hyp0 h₁.wk)
  · let Δ := (lt r q ⋏ lt one (squareSourceDigit q o r))::Γ
    have h : Δ ⊢[PRAAx] lt r q ⋏ lt one (squareSourceDigit q o r) := Prf.hyp0
    exact RetainedNonrealAxisCenter.center_lower q o r J J s hq.wk ho.wk h.andE₁ h.andE₂ h₂.wk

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
    le_trans (binary_length_correct E).andE₁ (unit_monotone (le_add_left _ _))
  exact lower_weaken _ one (unit h) (lipschitz q J) E (unit_positive _) (denominator_positive q J)
    (Common.mul_le_mul (le_add_right one _) den) (center_lower q o J t hq ho ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAxisCenter
