import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBitProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCommonFibers

/-! # A column of weights evaluated by a matrix of masks

A mask may have a different parameter for each row. Prove the
entry formula with rational equality on the summands so arbitrary
rational codes are allowed in the weight column. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra


open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalMatrixAlgebra (matMul matMul_term matMul_cell natCode_selected)
open RationalRowSpanGaussianEmbedding (combinationAt columnBody)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 3} {A V : PTm 2} {M N i X z u : PTm n}

def maskMatrix (D : PTm 3) (M N u : PTm n) := table (natCode D) M N u

def columnWeight : PTm 2 := cell (var 1) (var 0) zero

ipra_subst maskMatrix [subst_table]

theorem columnWeight_at (X k : PTm n) :
    Γ ⊢[PRAAx] inst2 columnWeight k X ≐ cell X k zero := by
  ipra_eval! [columnWeight,subst_cell]

theorem maskMatrix_at (D : PTm 3) (u : PTm n) {k : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] cell (maskMatrix D M N u) i k ≐ natCode (inst3 D i k u) := by
  ipra_table hi hk [maskMatrix,subst_natCode,inst3]

def readsMask (D : PTm 3) (A V : PTm 2) (i N u z X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let b := inst2 A (var 0) (Syn.shift z)
    inst3 D (Syn.shift i) (var 0) (Syn.shift u) ≐ b ⋏ Bit b ⋏
      inst2 V (var 0) (Syn.shift z) ≐ cell (Syn.shift X) (var 0) zero)

ipra_subst readsMask [Syn.shift_subst,Syn.subst_shift,Bit,subst_inst3,subst_inst2,subst_cell]

theorem readsMask.product (hi : Γ ⊢[PRAAx] lt i M) (h : Γ ⊢[PRAAx] readsMask D A V i N u z X) :
    Γ ⊢[PRAAx] cell (matMul (maskMatrix D M N u) X M N one) i zero ≐
      sum (maskWeights A V) N z := by
  refine (matMul_cell _ X M N one i zero hi (le_refl one)).eqTrans ?_
  unfold combinationAt
  refine sum_ext columnBody _ _ _ _ ?_
  unfold termwiseEq term
  ipra_enter [hk] with [hi,h] using [subst_rationalEq,subst_inst2,subst_readsMask,
    subst_maskMatrix,GaussianRationalRowSpan.subst_columnData,subst_entry]
  ipra_scope k sh Δ shifting [z,u]
  ipra_specialize h at k as row with [hk] using [readsMask,Bit,subst_inst3,subst_inst2,subst_cell]
  ipra_obtain ⟨bit,bb,wt⟩ := row
  rw [maskWeights_at]
  ipra_rw [matMul_term,maskMatrix_at D u' hi hk,bit,← wt] using [subst_rationalEq,
    subst_multiply,subst_natCode]
  exact natCode_selected _ bb

#print axioms columnWeight_at
#print axioms maskMatrix_at
#print axioms readsMask.product

end LeanProofs.IPRA.Analysis.RationalFiberSum
