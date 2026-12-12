import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.Core.OrderTactics

/-! One phase precision pays both signed divisor folds of the original
cyclotomic trace. All contributing smaller moduli are at most the
conductor, so the observation precision is independent of the divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision)
open CharacterRootQuarterSeparation (halfTurnDenominator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (P : PTm n) := P*cyclicProductBudget*separationDenominator P

def errorBits (P t : PTm n) :=
  t+binaryLength (two*(succ P)*charge P)+separationPrecision P

def phase (P t : PTm n) := phasePrecisionFloor (errorBits P t)

ipra_subst charge [separationDenominator,halfTurnDenominator,CharacterRootQuarterFactors.separationFactor,
  cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
  pw,one,two,PTm.subst_num]
ipra_subst errorBits [subst_charge,separationPrecision,halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
  CharacterRootComplement.complementProductBudget,CharacterRootPhaseCutoffs.productBudget,
  GaussianRootSchedule.subst_binaryLength,pw,one,two,PTm.subst_num]
ipra_subst phase [subst_errorBits,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

private theorem binary_mono {A B : PTm n} (h : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] le (binaryLength A) (binaryLength B) := by
  refine .orE (lt_or_le (binaryLength B) (binaryLength A)) ?_ Prf.hyp0
  exact .botE _ ((binary_length_minimal A (binaryLength B) Prf.hyp0).impE
    (le_trans h.wk (binary_length_correct B).andE₁))

private theorem half_mono {F P : PTm n} (h : Γ ⊢[PRAAx] le F P) :
    Γ ⊢[PRAAx] le (halfTurnDenominator F) (halfTurnDenominator P) :=
  mul_le_mul_left _ (mul_le_mul_left _ h)

theorem charge_mono {F P : PTm n} (h : Γ ⊢[PRAAx] le F P) :
    Γ ⊢[PRAAx] le (charge F) (charge P) := by
  unfold charge separationDenominator
  exact Common.mul_le_mul (mul_le_mul_right _ h)
    (mul_le_mul_right _ (mul_le_mul_left _ (half_mono h)))

/-- The conductor clock satisfies the separation requirement at every
smaller modulus, and clears the complete signed sum of the cycle errors. -/
theorem paid (F P t : PTm n) (h : Γ ⊢[PRAAx] le F P) :
    let s := errorBits P t
    Γ ⊢[PRAAx] le (separationPrecision F) s ⋏
      le (two*(succ P)*charge F*unit t) (unit s) := by
  intro s
  let x := two*(succ P)*charge P
  let b := binaryLength x
  let p := separationPrecision P
  have separation : Γ ⊢[PRAAx] le (separationPrecision F) p := by
    unfold separationPrecision
    exact binary_mono (mul_le_mul_left _ (half_mono h))
  have lower : Γ ⊢[PRAAx] le (separationPrecision F) s :=
    le_trans separation (le_add_left _ _)
  have errors := mul_le_mul_right (unit t) (mul_le_mul_left (two*(succ P)) (charge_mono h))
  have fit := mul_le_mul_right (unit t) (binary_length_correct (Γ := Γ) x).andE₁
  have raised : Γ ⊢[PRAAx] unit b*unit t ≐ unit (t+b) :=
    (mul_comm _ _).eqTrans (pw_add two t b).eqSymm
  have timeOrder : Γ ⊢[PRAAx] le (unit (t+b)) (unit s) :=
    le_congr (Common.mul_one_right _) (pw_add two (t+b) p).eqSymm
      (mul_le_mul_left (unit (t+b)) (unit_positive p))
  exact .andI lower (le_trans errors (le_trans (le_congr (.eqRefl _) raised fit) timeOrder))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanSchedule
