import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstantGramIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetStacks

/-! # Constant local lifts of rational column bases

A full rational rectangular frame, repeated in both slots, has
nonzero determinant norm at any monic modulus. The auxiliary
polynomials can be chosen to be the unit. The frame itself may
depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks

open_ipra
open LeanProofs.IPRA.Analysis
open RationalConstantFrame (frame frame_nonzero buffer_norm subst_frame)
open RationalConstantMatrix (buffer subst_buffer)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalFullRankSolver (fullColumns)
open RationalMonicGramPrime (rational)
open RationalPolynomialPadding (pad)
open RationalPrimeValuation (nonzero nonzero_one nonzero_iff_of_rationalEq nonzero_power)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_factors (a : Data n) (V d : PTm n)
    (width : a.entryDegree = d+d) (hm : Γ ⊢[PRAAx] le one a.degree)
    (rank : Γ ⊢[PRAAx] fullColumns V a.rowCount a.columnCount) :
    let U := frame V a.rowCount a.columnCount d
    let I := buffer scalarOne d
    Γ ⊢[PRAAx] factorTests a d U U I I := by
  intro U I
  have live := (nonzero_iff_of_rationalEq (buffer_norm a.modulus scalarOne a.degree d hm)).iffMpr
    (nonzero_power a.degree nonzero_one)
  refine .andI ?_ (.andI live live)
  let P := pad U d a.rowCount a.columnCount
  change Γ ⊢[PRAAx] nonzero (rational a.modulus a.degree P P a.rowCount a.columnCount a.entryDegree)
  rw [width]
  exact frame_nonzero a.modulus V a.rowCount a.columnCount a.degree d hm rank

def constantStacks (a : Data 1) (V : PTm 2) : Stacks :=
  let d := Syn.shift (TerminalThetaPolynomial.degree (pred a.degree))
  let U := frame V (Syn.shift a.rowCount) (Syn.shift a.columnCount) d
  let I := buffer scalarOne d
  ⟨U,U,I,I⟩

theorem constant_factors_at {Δ : List (Fm PTm 1)} (a : Data 1) (V : PTm 2) (p : PTm 1)
    (width : a.entryDegree = TerminalThetaRows.width (pred a.degree))
    (hm : Δ ⊢[PRAAx] le one a.degree)
    (rank : Δ ⊢[PRAAx] fullColumns (inst2 V p (var 0)) a.rowCount a.columnCount) :
    Δ ⊢[PRAAx] (constantStacks a V).factorTestsAt a p := by
  simp only [factorTestsAt,constantStacks,inst2,subst_frame,subst_buffer,subst_scalarOne,subst_shift_unary]
  exact constant_factors a (inst2 V p (var 0)) (TerminalThetaPolynomial.degree (pred a.degree)) width hm rank

#print axioms constant_factors
#print axioms constant_factors_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks
