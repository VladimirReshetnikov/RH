import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Core.SpecializeTactic

/-! # Trace from one diagonal entry per block

A rectangular array of m blocks of N diagonal positions may have a
different constant on each block. Read the principal submatrix on the
block origins, then multiply its trace by N. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_one_right rationalEq_recode rationalEq_trans rationalEq_of_eq)
open RationalFiniteSum (sum_ext term termwiseEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_at matTrace_matKron kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m N i j t : PTm n}

def originBlock (A m N : PTm n) :=
  table (cell (fstT (var 2)) (var 0 * sndT (var 2)) (var 1 * sndT (var 2))) m m (pairT A N)
ipra_subst originBlock

theorem origin_block_at (A N : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (originBlock A m N) i j ≐ cell A (i*N) (j*N) := by
  unfold originBlock
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  simp only [subst_cell,PTm.subst_mul,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact cell_congr (fst_pair A N) (congrMul (.eqRefl i) (snd_pair A N)) (congrMul (.eqRefl j) (snd_pair A N))

def repeatedBlock (A i N : PTm n) :=
  let r := Syn.shift i * Syn.shift N
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalEq
    (cell (Syn.shift A) r r) (cell (Syn.shift A) (r+var 0) (r+var 0)))
def repeatedDiagonal (A m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ repeatedBlock (Syn.shift A) (var 0) (Syn.shift N))
ipra_subst repeatedBlock [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_cell]
ipra_subst repeatedDiagonal [Syn.subst_shift,Syn.shift_subst,subst_repeatedBlock]

theorem repeated_at (h : Γ ⊢[PRAAx] repeatedDiagonal A m N) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rationalEq (cell A (i*N) (i*N)) (cell A (i*N+t) (i*N+t)) := by
  unfold repeatedDiagonal at h
  ipra_specialize h at i as row with [hi] using [subst_repeatedBlock]
  unfold repeatedBlock at row
  ipra_specialize row at t as e with [ht] using [subst_rationalEq,subst_cell]
  exact e

private theorem diagonal_at (h : Γ ⊢[PRAAx] repeatedDiagonal A m N) (hj : Γ ⊢[PRAAx] lt j (m*N)) :
    Γ ⊢[PRAAx] rationalEq (cell (matKron (originBlock A m N) (identityMat N) m m N N) j j)
      (cell A j j) := by
  have hi := kron_quo_lt hj
  have qr := div_mod_at (x := j) (lt_factor_right hj)
  have ht := qr.andE₂
  have e := (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm
  have d := (matKron_at (originBlock A m N) (identityMat N) _ _ _ _ _ _ hj hj).eqTrans
    ((multiply_congr (origin_block_at A N hi hi) (identityMat_diag _ _ _ ht ht (.eqRefl _))).eqTrans
      (multiply_one_right _))
  exact rationalEq_trans (rationalEq_of_eq d) (rationalEq_trans (rationalEq_recode _)
    (rationalEq_congr (.eqRefl _) (cell_congr (.eqRefl _) e e) (repeated_at h hi ht)))

theorem trace_at_origins (h : Γ ⊢[PRAAx] repeatedDiagonal A m N) :
    Γ ⊢[PRAAx] matTrace A (m*N) ≐ multiply (matTrace (originBlock A m N) m) (natCode N) := by
  refine Prf.eqTrans (Prf.eqSymm ?_) ((matTrace_matKron (originBlock A m N) (identityMat N) m N).eqTrans
    (multiply_congr (.eqRefl _) (matTrace_id _)))
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hj] with [h] using [subst_repeatedDiagonal,subst_matKron,subst_originBlock,subst_identityMat]
  rw [term,inst2_diagSumBody,term,inst2_diagSumBody]
  exact diagonal_at h hj

#print axioms origin_block_at
#print axioms repeated_at
#print axioms trace_at_origins

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
