import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSolver
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalCells

/-! The prime-by-prime test only supplies a basis. Form X B for
X = A^F, solve B Y = X B, and check the signed prices on the nonzero
entries of that rational solution. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConjugation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bounded_reflection formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalRankNullityCriterion (rank)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)
open Primes (prime)
open RationalMatrixProductDeterminant (product product_cell_embedding subst_product)
open RationalMonicScalarNorm (agreementBit agreementSyntax)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalLocalCells (priced)
open TerminalLocalLattice (action)
open TerminalLocalProfile (operator)
open TerminalLocalSolver (full solve equation subst_full subst_solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basis (B m : PTm n) := rank (matrix B m m) m m ≐ m ⋏ full B m
def conjugate (X B m : PTm n) := solve B (product X B m) m
def embedded (X B m : PTm n) := matrixProduct (matrix X m m) (matrix B m m) m

ipra_subst basis
ipra_subst conjugate
ipra_subst embedded
ipra_subst operator [TerminalLocalPower.subst_iterate,RationalGaussianEmbedding.subst_scalarOne]

theorem cell_eq (X B m i j : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embedded X B m) i j ≐ cell (embedded B (conjugate X B m) m) i j :=
  (product_cell_embedding X B m i j hi hj).eqSymm.eqTrans (equation B _ m i j h hi hj)

private theorem bit (A B m : PTm n) (h : Γ ⊢[PRAAx] formula (agreementSyntax A B m)) :
    Γ ⊢[PRAAx] agreementBit A B m ≐ one := by
  apply (bounded_reflection (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,m]).iffMpr
  simpa only [agreementSyntax,formula,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_recode,
    subst_cell,Syn.subst_var,Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h

theorem change_basis (X B m : PTm n) (h : Γ ⊢[PRAAx] basis B m) :
    Γ ⊢[PRAAx] action X B (conjugate X B m) m := by
  refine .andI h.andE₁ (bit (embedded X B m) (embedded B (conjugate X B m) m) m ?_)
  have fullRank := h.andE₂
  simp only [agreementSyntax,formula]
  ipra_enter [hi,hj] with [fullRank] using [subst_recode,subst_cell,subst_embedded,subst_conjugate,subst_full]
  exact recode_congr (cell_eq _ _ _ _ _ fullRank hi hj)

def program (A m F : PTm 1) (B : PTm 2) : PTm 2 :=
  let z := (var 1 : PTm 2)
  conjugate (operator (scalarAt A z) (scalarAt m z) (scalarAt F z)) B (scalarAt m z)

theorem read (A m F : PTm 1) (B : PTm 2) (p x : PTm n) :
    inst2 (program A m F B) p x =
      conjugate (operator (scalarAt A x) (scalarAt m x) (scalarAt F x)) (inst2 B p x) (scalarAt m x) := by
  simp only [inst2,program,subst_conjugate,subst_operator,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def tests (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    basis (inst2 B (var 0) z) (scalarAt m z) ⋏
    priced a E F (var 0) (scalarAt m z) z (inst2 (program A m F B) (var 0) z))

theorem checked (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] tests a E A m F B N x) :
    Γ ⊢[PRAAx] TerminalLocalCells.checks a E A m F B (program A m F B) N x := by
  dsimp only [TerminalLocalCells.checks]
  ipra_enter [hi,hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  refine .andI ?_ row.andE₂
  rw [read]
  exact change_basis _ _ _ row.andE₁

#print axioms change_basis
#print axioms checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConjugation
