import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountShort
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCapacity

/-! Bound the short price before enumerating retained fillings. Only the radix, number of columns, total height and base enter the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow unit_mul_bound)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadNeighborRankWeights.Program (filter_bound)
open TerminalFillingProductAction (retainedFillingCount fillingRadix)
open TerminalSourceFamilyTable (columns)

variable {Γ : List (Fm PTm 1)}

def bits (S q l : PTm 1) :=
  let d := columns S
  let R := fillingRadix (cellDiagram S q l) d
  let w := binaryLength q*heightTotal S l
  binaryLength R*d + (w+w)

private theorem binary_power (a j : PTm 1) :
    Γ ⊢[PRAAx] le (pw a j) (pw two (binaryLength a*j)) :=
  le_congr (.eqRefl _) (pw_pow two (binaryLength a) j) (pw_le_pw j (binary_length_correct a).andE₁)

theorem bits_bound (S q l : PTm 1) :
    Γ ⊢[PRAAx] le (binaryLength (size S q l)) (bits S q l) := by
  let d := columns S
  let F := cellDiagram S q l
  let R := fillingRadix F d
  have count : Γ ⊢[PRAAx] le (retainedFillingCount F d) (pw R d) := filter_bound _ _ _
  have h := binary_power (Γ := Γ) q (heightTotal S l)
  exact binary_length_le_of_le_pow _ _ (unit_mul_bound
    (le_trans count (binary_power R d)) (unit_mul_bound h h))

#print axioms bits_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
