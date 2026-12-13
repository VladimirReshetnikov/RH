import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection
import IPRADerivations.Foundations.RuntimePermutationInverseParity
import IPRADerivations.Foundations.RuntimePermutationSums

/-! Transpose on the live square of two coded matrices. Reading a
Leibniz factor in the first matrix amounts to reading the inverse
permutation in the second matrix at the permuted column. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (inverse digit_inverse_left)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (reader reader_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound horizon permutationBit)
open HeckeColengthResidueDeterminant (factorBody factorData factor_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transposedRow (A B h i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (var 0) (Syn.shift i))
ipra_subst transposedRow [Syn.subst_shift,Syn.shift_subst,subst_cell]

def transposed (A B h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ transposedRow (Syn.shift A) (Syn.shift B) (Syn.shift h) (var 0))
ipra_subst transposed [Syn.subst_shift,Syn.shift_subst,subst_transposedRow]

theorem transposed_at (A B h i j : PTm n) (t : Γ ⊢[PRAAx] transposed A B h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B j i := by
  have r : Γ ⊢[PRAAx] transposedRow A B h i := by
    ipra_elim t at i with [hi] using [transposed,subst_transposedRow]
  ipra_elim r at j with [hj] using [transposedRow,subst_cell]

theorem transpose_factor (A B h w j : PTm n) (t : Γ ⊢[PRAAx] transposed A B h)
    (hw : Γ ⊢[PRAAx] lt w (horizon h)) (ok : Γ ⊢[PRAAx] permutationBit h w ≐ one)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] inst2 factorBody j (factorData A h w) ≐
      inst2 (reader factorBody) j (Foundations.RuntimePermutationSums.data h w
        (factorData B h (inverse h w))) := by
  have left := (factor_body_at (Γ := Γ) A h w j).eqTrans
    (transposed_at A B h (digit h w j) j t (digit_bound h w j hj) hj)
  have right := (reader_at (Γ := Γ) factorBody h w (factorData B h (inverse h w)) j).eqTrans
    ((factor_body_at B h (inverse h w) (digit h w j)).eqTrans
      (cell_congr (.eqRefl B) (digit_inverse_left h w j hw ok hj) (.eqRefl _)))
  exact left.eqTrans right.eqSymm

#print axioms transposed_at
#print axioms transpose_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
