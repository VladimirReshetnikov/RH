import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortGrid

/-! Linear bit bounds for the common right-hand grid. Increasing the
observation clock to compare the determinant names does not change
the logarithm of the cutoff or the Taylor order. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RHContourShortCutoff (bits cost)
open RHContourShortGrid (precision)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open StageOneOverlapClassSum (nameClock)
open StageOneOverlapLogDerivative (progressionPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem later (q d b m extra r : PTm n) (h : Γ ⊢[PRAAx] le r extra) :
    Γ ⊢[PRAAx] le (progressionPrecision r b) (nameClock (precision q d b m extra) b) := by
  refine le_trans ?_ (RetainedEulerQuotientSchedule.observation_later _ _ _)
  have hr : Γ ⊢[PRAAx] le r (precision q d b m extra) := le_trans h (le_add_left _ _)
  exact add_le_add_right _ (add_le_add_right _ hr)

private theorem sixth (b : PTm n) :
    Γ ⊢[PRAAx] le ((b*b)*(b*b)*(b*b)) (unit (num 6*binaryLength b)) := by
  let p := binaryLength b
  have hb := (binary_length_correct (Γ := Γ) b).andE₁
  have h : Γ ⊢[PRAAx] le (b*b) (unit (p+p)) :=
    le_congr (.eqRefl _) (pw_add two p p).eqSymm (Common.mul_le_mul hb hb)
  have e : Γ ⊢[PRAAx] unit (num 6*p) ≐ unit (p+p)*unit (p+p)*unit (p+p) :=
    (congrAp2 powF (show Γ ⊢[PRAAx] num 6*p ≐ (p+p)+(p+p)+(p+p) by ipra_ring) (.eqRefl _)).eqTrans
      ((pw_add two _ _).eqTrans (congrMul (pw_add two _ _) (.eqRefl _)))
  exact le_congr (.eqRefl _) e.eqSymm (Common.mul_le_mul (Common.mul_le_mul h h) h)

theorem cost_bits (q b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (binaryLength (cost q b))
      (binaryLength (succ (count q))+num 6*binaryLength b+num 12) := by
  let c := succ (count q)
  let u := b*b
  let C := binaryLength c
  let B := num 6*binaryLength b
  have hu : Γ ⊢[PRAAx] le one u := Common.one_le_mul _ _ hb hb
  have h : Γ ⊢[PRAAx] le u (u*u*u) := by
    ipra_le! with [mul_le_mul_left u hu,mul_le_mul_left (u*u) hu]
  have hi : Γ ⊢[PRAAx] le (cost q b) ((c*(u*u*u))*(num 64*num 64)) := by
    ipra_le! with [mul_le_mul_left c hu,mul_le_mul_left c h] using [cost,MellinTwistQuadrature.twistTailError,
      MellinTwistTail.residueCap,RawCharacterFractionalLogWeight.stride,c,u]
  have e : Γ ⊢[PRAAx] unit (num 12 : PTm n) ≐ num 64*num 64 :=
    (congrAp2 powF (show Γ ⊢[PRAAx] num 12 ≐ num 6+num 6 by ipra_ring) (.eqRefl _)).eqTrans
      ((pw_add two (num 6) (num 6)).eqTrans (congrMul (pw_numeral 2 6) (pw_numeral 2 6)))
  have bound : Γ ⊢[PRAAx] le (c*(u*u*u)) (unit (C+B)) :=
    le_congr (.eqRefl _) (pw_add two C B).eqSymm
      (Common.mul_le_mul (binary_length_correct _).andE₁ (sixth b))
  exact binary_length_le_of_unit _ _ (le_trans hi (le_congr (.eqRefl _)
    ((pw_add two (C+B) (num 12)).eqTrans (congrMul (.eqRefl _) e)).eqSymm
    (mul_le_mul_right _ bound)))

theorem linear (q b m : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (bits q b m) (two*(binaryLength (succ (count q))+num 6*binaryLength b+m+num 15)) := by
  ipra_le! with [cost_bits q b hb] using [bits,RHContourShortCutoff.half]

#print axioms later
#print axioms cost_bits
#print axioms linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortBounds
