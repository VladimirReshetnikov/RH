import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainFillingWeight

/-! The two signed coordinate jets of the filling polynomial are both
supported on the computed charge. This applies to any coefficient
prefix, including the full filling horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (exponents exponents_at coordinates coordinates_at coefficient coordinate_zero)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N : PTm 1)

theorem single_charge (C m y : PTm n)
    (uniform : Γ ⊢[PRAAx] uniformColumns C (inst1 F y) (inst1 d y))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y)) :
    Γ ⊢[PRAAx] singleCharge (exponents T N) N (coordinates imag F d T) C m y
      (fillingCharge C (inst1 F y) (inst1 d y)) := by
  unfold singleCharge
  ipra_enter [_hi] with [uniform,labels,radix] using [subst_uniformColumns,subst_columnsLabelRange,
    subst_traceHeightSum,subst_inst1,subst_fillingCharge]
  rw [coordinates_at,exponents_at]
  ipra_cases (eq_or_ne (coefficient (inst1 F (Syn.shift y)) (inst1 d (Syn.shift y))
    (inst1 T (Syn.shift y)) (var 0)) qzero) as [zeroCoeff,support] with [uniform,labels,radix]
  · exact .orI₁ (coordinate_zero imag _ zeroCoeff)
  · exact .orI₂ (supported_charge _ _ _ _ _ _ support uniform labels radix)

#print axioms single_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
