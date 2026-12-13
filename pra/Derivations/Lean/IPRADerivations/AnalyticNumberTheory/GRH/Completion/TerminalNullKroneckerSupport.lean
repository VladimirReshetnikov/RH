import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingCoefficients

/-! The support of the actual filling polynomial fits in the radix box,
even if the stored polynomial horizon extends beyond it. Recover its
Kronecker exponent and exclude reduction by the ambient monic modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (substituted_exponent_bound)
open TerminalFillingTraceLabelCounts (degreeCounts traceHeightSum)
open SourceCoefficientReductionPivotDigits (supported_counts trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalJetDivisibility (coordinate coordinate_zero coefficient)
open GaussianRationalHorner (qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem supported_degree_lt (F d T N j : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] lt j (pw (succ T) N) := by
  have h := supported_counts F d j N T support
    (trace_labels_bound_of_columns F (succ T) d j N labels)
  exact lt_congr h.andE₁ (.eqRefl _)
    (substituted_exponent_bound _ T N (le_congr h.andE₂.eqSymm (.eqRefl _) radix))

theorem supported_kronecker (p J D F d T N j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) D)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    Γ ⊢[PRAAx] (kroneckerExponent p J (succ T) (degreeCounts (succ T) j N) N ≐ pw p J*j) ⋏
      lt (pw p J*j) D := by
  have bound := supported_degree_lt F d T N j support labels radix
  exact .andI (degree_exponent p J (succ T) N j (Order.lt_succ_of_le (zero_le _)) bound)
    (lt_of_lt_of_le (Order.mul_lt_mul_left (pw_one_le hp J) bound) hd)

theorem coordinate_outside_box (imag : Bool) (F d T N j : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T)
    (outside : Γ ⊢[PRAAx] le (pw (succ T) N) j) :
    Γ ⊢[PRAAx] ZT.eq (coordinate imag (coefficient F d T j)) (ZT.ofNat zero) := by
  apply coordinate_zero
  ipra_cases (eq_or_ne (coefficient F d T j) qzero) as [h,support] with [labels,radix,outside]
  · exact h
  exact le_lt_absurd _ outside (supported_degree_lt _ _ _ _ _ support labels radix)

#print axioms supported_degree_lt
#print axioms supported_kronecker
#print axioms coordinate_outside_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
