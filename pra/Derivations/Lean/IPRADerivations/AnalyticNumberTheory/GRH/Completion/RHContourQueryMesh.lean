import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeedTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTaylorPayment

/-! The mesh required to move from rounded vertices to the full
starting disk costs only one copy of the requested digits plus the bit
lengths of the model cap and the inverse radius. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryMesh

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (modelCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ModelGermPole (unit_succ)
open RetainedReportRadiusBudget (binary_length_le_of_unit)
open RHContourContinuation (L)
open RHContourDiskVariation (rate)
open RHContourSeedTransfer (resolution)
open RHContourShiftContinuation (seedPrecision)
open RHContourTaylorPayment (level scale)
open RHContourWindow (Window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bound (F A M p : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le (num 32*F+(rate F A+(rate F M+two))*unit (succ (succ p)))
      (unit (binaryLength F+binaryLength (A+M)+p+num 10)) := by
  let U := unit (binaryLength (A+M))
  have hl : Γ ⊢[PRAAx] le (A+M) U := (binary_length_correct (Γ := Γ) (A+M)).andE₁
  have h : Γ ⊢[PRAAx] le F (F*U) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left F (unit_positive _))
  have hu : Γ ⊢[PRAAx] le F (F*U*unit p) :=
    le_trans h (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (unit_positive _)))
  have hc : Γ ⊢[PRAAx] le (F*U*unit p) (unit (binaryLength F+binaryLength (A+M)+p)) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right _
      (le_congr (.eqRefl _) (pw_add two _ _).eqSymm
        (mul_le_mul_right _ (binary_length_correct _).andE₁)))
  have k : Γ ⊢[PRAAx] unit (num 10 : PTm n) ≐ num 32*num 32 :=
    (congrAp2 powF (show Γ ⊢[PRAAx] num 10 ≐ num 5+num 5 by ipra_ring) (.eqRefl _)).eqTrans
      ((pw_add two (num 5) (num 5)).eqTrans (congrMul (pw_numeral 2 5) (pw_numeral 2 5)))
  refine le_trans ?_ (le_congr (.eqRefl _) ((pw_add two _ (num 10)).eqTrans
    (congrMul (.eqRefl _) k)).eqSymm (mul_le_mul_right (num 32*num 32) hc))
  ipra_rw [unit_succ (succ p),unit_succ p]
  unfold rate
  ipra_le 32*sl hu+8*sl (mul_le_mul_right (unit p) (le_trans hF h))+
    512*sl (mul_le_mul_left (F*unit p) hl)+472*sl (zero_le (F*U*unit p))

def mesh (w : Window n) (B : PTm n) :=
  resolution w.S B w.Ru w.Rt w.Bc (L w) (seedPrecision w B)

theorem large (w : Window n) (B : PTm n) (hS : Γ ⊢[PRAAx] le one w.S) :
    Γ ⊢[PRAAx] le two (mesh w B) := by
  refine le_trans ?_ (le_add_right _ _)
  ipra_le! with [hS]

theorem bit_length (w : Window n) (B : PTm n) (hS : Γ ⊢[PRAAx] le one w.S) :
    Γ ⊢[PRAAx] le (binaryLength (mesh w B)) (binaryLength w.S+scale w B+num 9) := by
  have h := binary_length_le_of_unit _ _ (bound w.S B (modelCap w.Ru w.Rt one w.S w.Bc (L w))
    (seedPrecision w B) hS)
  exact le_trans h (by ipra_le! using [scale,level,RHContourSweepOrder.height])

def coefficient (S c : PTm n) := binaryLength S+num 10+c
ipra_subst coefficient

/-- The multiplier is fixed before choosing any Taylor stage. -/
theorem paid (w : Window n) (B c r : PTm n) (hS : Γ ⊢[PRAAx] le one w.S)
    (hr : Γ ⊢[PRAAx] le r (c*scale w B)) :
    Γ ⊢[PRAAx] le (binaryLength (mesh w B)+r) (coefficient w.S c*scale w B) := by
  have hs : Γ ⊢[PRAAx] le one (scale w B) := le_add_left _ _
  ipra_le! with [bit_length w B hS,hr,mul_le_mul_left (binaryLength w.S+num 9) hs] using [coefficient]

#print axioms large
#print axioms bit_length
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryMesh
