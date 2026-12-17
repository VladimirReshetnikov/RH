import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Matrix powers along paths of block columns

At each step a block column lands in one block row. Its matrix
multiplies the accumulated product on the left. If all paths return
with identity products, the power is the identity. If none returns,
every diagonal block vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockSchur (blk blk_at)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_left)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero)
open RationalKroneckerProduct (lt_factor_right kron_quo_lt)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero diagSumBody inst2_diagSumBody)
open RationalBlockRank (selector subst_selector onSelectors matEq_of_selectors)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A J B m N i k j paths blocks : PTm n}

private def startProduct : PTm 1 := identityMat (fstT (var 0))

private def prependBlock : PTm 3 :=
  let m := fstT (var 2)
  matMul (entry (sndT (var 2)) (var 0)) (var 1) m m m

def pathProduct (B m i : PTm n) := ap2 (rec2 startProduct prependBlock) i (pairT m B)

ipra_subst pathProduct

theorem pathProduct_zero (B m : PTm n) : Γ ⊢[PRAAx] pathProduct B m zero ≐ identityMat m := by
  ipra_eval [pathProduct,startProduct,subst_identityMat]

theorem pathProduct_succ (B m i : PTm n) :
    Γ ⊢[PRAAx] pathProduct B m (succ i) ≐ matMul (entry B i) (pathProduct B m i) m m m := by
  ipra_eval [pathProduct,prependBlock,subst_matMul,subst_entry]

/-- The positions are read from `J` and the successive matrices from `B`. -/
def columnPath (A J B m N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    let h := Syn.shift m
    let r := Syn.shift N
    let x := entry (Syn.shift J) (var 0)
    let y := entry (Syn.shift J) (succ (var 0))
    matEq (matMul (Syn.shift A) (selector r h x) (r*h) (r*h) h)
      (matMul (selector r h y) (entry (Syn.shift B) (var 0)) (r*h) h h) (r*h) h)

ipra_subst columnPath [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_matEq,subst_matMul,subst_selector]

theorem columnPath_at (h : Γ ⊢[PRAAx] columnPath A J B m N i)
    (hk : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] matEq (matMul A (selector N m (entry J k)) (N*m) (N*m) m)
      (matMul (selector N m (entry J (succ k))) (entry B k) (N*m) m m) (N*m) m := by
  ipra_elim h at k with [hk] using [columnPath,subst_entry,subst_matEq,subst_matMul,subst_selector]

theorem power_column (h : Γ ⊢[PRAAx] columnPath A J B m N i) :
    Γ ⊢[PRAAx] matEq (matMul (power A (N*m) i) (selector N m (entry J zero)) (N*m) (N*m) m)
      (matMul (selector N m (entry J i)) (pathProduct B m i) (N*m) m m) (N*m) m := by
  ipra_binduct_upto i using [subst_matEq,subst_matMul,subst_power,subst_selector,subst_entry,subst_pathProduct]
  · ipra_rw [power_zero,pathProduct_zero] using [subst_matEq,subst_matMul]
    exact matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _))
  · ipra_step [ih,hk] with [h] using [subst_columnPath,subst_matEq,subst_matMul,subst_power,
      subst_selector,subst_entry,subst_pathProduct]
    ipra_rw [power_succ,pathProduct_succ] using [subst_matEq,subst_matMul]
    refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ ih) ?_)
    refine matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_
    exact matEq_trans (matMul_congr_left _ _ _ _ (columnPath_at h hk)) (matMul_assoc _ _ _ _ _ _ _)

def closedPaths (A paths blocks m N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let J := entry (Syn.shift paths) (var 0)
    let B := entry (Syn.shift blocks) (var 0)
    let h := Syn.shift m
    columnPath (Syn.shift A) J B h (Syn.shift N) (Syn.shift i) ⋏
      entry J zero ≐ var 0 ⋏ entry J (Syn.shift i) ≐ var 0 ⋏
      matEq (pathProduct B h (Syn.shift i)) (identityMat h) h h)

ipra_subst closedPaths [Syn.shift_subst,Syn.subst_shift,subst_columnPath,subst_entry,
  subst_matEq,subst_pathProduct,subst_identityMat]

theorem closedPaths_at (h : Γ ⊢[PRAAx] closedPaths A paths blocks m N i)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let J := entry paths j
    let B := entry blocks j
    Γ ⊢[PRAAx] columnPath A J B m N i ⋏ entry J zero ≐ j ⋏ entry J i ≐ j ⋏
      matEq (pathProduct B m i) (identityMat m) m m := by
  ipra_elim h at j with [hj] using [closedPaths,subst_columnPath,subst_entry,
    subst_matEq,subst_pathProduct,subst_identityMat]

theorem power_identity (h : Γ ⊢[PRAAx] closedPaths A paths blocks m N i) :
    Γ ⊢[PRAAx] matEq (power A (N*m) i) (identityMat (N*m)) (N*m) (N*m) := by
  apply matEq_of_selectors
  unfold onSelectors
  ipra_enter [hj] with [h] using [subst_closedPaths,subst_selector,subst_power,
    subst_matEq,subst_matMul,subst_identityMat]
  have p := closedPaths_at h hj
  have col := power_column p.andE₁
  ipra_rw [p.andE₂.andE₁,p.andE₂.andE₂.andE₁] at col using [subst_matEq,subst_matMul,subst_selector]
  refine matEq_trans col (matEq_trans (matMul_congr_right _ _ _ _ p.andE₂.andE₂.andE₂) ?_)
  exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))

def movedPaths (A paths blocks m N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let J := entry (Syn.shift paths) (var 0)
    let B := entry (Syn.shift blocks) (var 0)
    let t := entry J (Syn.shift i)
    columnPath (Syn.shift A) J B (Syn.shift m) (Syn.shift N) (Syn.shift i) ⋏
      entry J zero ≐ var 0 ⋏ lt t (Syn.shift N) ⋏ neg (var 0 ≐ t))

ipra_subst movedPaths [Syn.shift_subst,Syn.subst_shift,subst_columnPath,subst_entry,neg]

theorem movedPaths_at (h : Γ ⊢[PRAAx] movedPaths A paths blocks m N i)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let J := entry paths j
    let B := entry blocks j
    Γ ⊢[PRAAx] columnPath A J B m N i ⋏ entry J zero ≐ j ⋏
      lt (entry J i) N ⋏ neg (j ≐ entry J i) := by
  ipra_elim h at j with [hj] using [movedPaths,subst_columnPath,subst_entry,neg]

theorem moved_diagonal (h : Γ ⊢[PRAAx] movedPaths A paths blocks m N i)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (power A (N*m) i) j j m) (zeroMat m m) m m := by
  have p := movedPaths_at h hj
  have col := power_column p.andE₁
  ipra_rw [p.andE₂.andE₁] at col using [subst_matEq,subst_matMul,subst_selector]
  have off := selector_off m hj p.andE₂.andE₂.andE₁ p.andE₂.andE₂.andE₂
  refine matEq_trans (matEq_symm (project_block _ m hj hj)) (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
  refine matEq_trans (matMul_congr_right _ _ _ _ col) (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) ?_)
  exact matEq_trans (matMul_congr_left _ _ _ _ off) (matMul_zero_left _ _ _ _)

theorem moved_cell (h : Γ ⊢[PRAAx] movedPaths A paths blocks m N i)
    (hk : Γ ⊢[PRAAx] lt k (N*m)) :
    Γ ⊢[PRAAx] rationalEq (cell (power A (N*m) i) k k) scalarZero := by
  have d := div_mod_at (x := k) (lt_factor_right hk)
  have pos := d.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have e := (cell_congr (.eqRefl (power A (N*m) i)) pos pos).eqTrans
    (blk_at _ _ _ _ _ _ d.andE₂ d.andE₂).eqSymm
  exact rationalEq_trans (rationalEq_of_eq e) (rationalEq_trans
    (matEq_at (moved_diagonal h (kron_quo_lt hk)) d.andE₂ d.andE₂)
    (rationalEq_of_eq (zeroMat_at _ _ _ _ d.andE₂ d.andE₂)))

theorem power_trace_zero (h : Γ ⊢[PRAAx] movedPaths A paths blocks m N i) :
    Γ ⊢[PRAAx] matTrace (power A (N*m) i) (N*m) ≐ scalarZero := by
  refine Prf.eqTrans ?_ (matTrace_zero (N*m))
  refine sum_ext diagSumBody diagSumBody (N*m) _ _ ?_
  unfold termwiseEq
  ipra_enter [hk] with [h] using [term,inst2_diagSumBody,subst_cell,subst_rationalEq,
    subst_power,subst_zeroMat,subst_movedPaths]
  exact rationalEq_trans (moved_cell h hk) (rationalEq_of_eq (zeroMat_at _ _ _ _ hk hk).eqSymm)

#print axioms power_column
#print axioms power_identity
#print axioms power_trace_zero

end LeanProofs.IPRA.Analysis.RationalBlockProjection
