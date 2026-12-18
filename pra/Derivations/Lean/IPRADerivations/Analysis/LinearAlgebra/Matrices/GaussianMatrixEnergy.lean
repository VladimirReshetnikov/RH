import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealRotationBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric

/-! # Squared Hilbert–Schmidt norm as a sum of Gaussian entry energies

With the coordinate metrics the two rational traces sum to
∑ⱼ ∑ᵢ |Tᵢⱼ|². This permits a bound on the whole second moment
without a worst-case estimate on every amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_rationalEq_congr
  add_rationalEq_congr)
open RationalFiniteSum (sum term subst_term subst_sum sum_ext termwiseEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matTrace_congr_matEq)
open RationalRealification (energy adjoint_id_metric)
open RationalStarAlgebraTraceForm (matMulSumBody inst2_matMulSumBody matMul_cell_eq_ratSum)
open RationalSumAdditivity (addedBody added_term sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y T m s i j : PTm n}

def columnParts (T X Y m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let z := cell (Syn.shift T) (var 0) (Syn.shift j)
    rationalEq (cell (Syn.shift X) (var 0) (Syn.shift j)) (fstT z) ⋏
    rationalEq (cell (Syn.shift Y) (var 0) (Syn.shift j)) (sndT z))

def parts (T X Y m s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    columnParts (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift m) (var 0))

ipra_subst columnParts [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_fstT,subst_sndT,subst_cell]
ipra_subst parts [Syn.shift_subst,Syn.subst_shift,subst_columnParts]

theorem parts_at (h : Γ ⊢[PRAAx] parts T X Y m s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] rationalEq (cell X i j) (fstT (cell T i j)) ⋏
      rationalEq (cell Y i j) (sndT (cell T i j)) := by
  have col : Γ ⊢[PRAAx] columnParts T X Y m j := by
    ipra_elim h at j with [hj] using [parts,subst_columnParts]
  ipra_elim col at i with [hi] using [columnParts,subst_rationalEq,subst_fstT,subst_sndT,subst_cell]

def entryBody : PTm 2 := qnormSq (cell (fstT (var 1)) (var 0) (sndT (var 1)))

def column (T m j : PTm n) := sum entryBody m (pairT T j)

def columnBody : PTm 2 := column (fstT (var 1)) (sndT (var 1)) (var 0)

def total (T m s : PTm n) := sum columnBody s (pairT T m)

ipra_subst column [subst_sum]
ipra_subst total [subst_sum]

theorem entry_at (T i j : PTm n) :
    Γ ⊢[PRAAx] term entryBody i (pairT T j) ≐ qnormSq (cell T i j) := by
  simp only [term,entryBody,inst2,subst_qnormSq,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_qnormSq,subst_cell]

theorem column_at (T m j : PTm n) :
    Γ ⊢[PRAAx] term columnBody j (pairT T m) ≐ column T m j := by
  simp only [term,columnBody,inst2,subst_column,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_column]

private theorem diagonal (h : Γ ⊢[PRAAx] parts T X Y m s) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] RationalArithmetic.add
      (cell (matMul (transpose X m s) X s m s) j j) (cell (matMul (transpose Y m s) Y s m s) j j)
      ≐ column T m j := by
  refine (add_rationalEq_congr (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hj hj)
    (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hj hj)).eqTrans ?_
  refine (sum_additive _ _ _ _ _).eqSymm.eqTrans (sum_ext _ _ _ _ _ ?_)
  unfold termwiseEq
  ipra_enter [hi] with [h,hj] using [subst_rationalEq,subst_term,subst_transpose,subst_parts]
  ipra_scope i sh Δ shifting [T,X,Y,m,s,j]
  have e := parts_at h hi hj
  have r := rationalEq_trans (rationalEq_of_eq (transpose_lookup X' m' s' j' i hj hi)) e.andE₁
  have t := rationalEq_trans (rationalEq_of_eq (transpose_lookup Y' m' s' j' i hj hi)) e.andE₂
  refine rationalEq_of_eq ((added_term _ _ _ _ _).eqTrans ((add_congr ?_ ?_).eqTrans
    (entry_at T' i j').eqSymm))
  · exact (inst2_matMulSumBody _ _ _ _ _).eqTrans (multiply_rationalEq_congr r e.andE₁)
  · exact (inst2_matMulSumBody _ _ _ _ _).eqTrans (multiply_rationalEq_congr t e.andE₂)

theorem energy_eq_total (h : Γ ⊢[PRAAx] parts T X Y m s) :
    Γ ⊢[PRAAx] energy (identityMat m) (identityMat s) X Y m s ≐ total T m s := by
  have adj (A : PTm n) := matTrace_congr_matEq (Γ := Γ)
    (matMul_congr_left A s m s (adjoint_id_metric A m s))
  refine (add_congr (adj X) (adj Y)).eqTrans ?_
  refine (sum_additive diagSumBody diagSumBody s _ _).eqSymm.eqTrans (sum_ext _ _ _ _ _ ?_)
  unfold termwiseEq
  ipra_enter [hj] with [h] using [subst_rationalEq,subst_term,subst_transpose,subst_matMul,subst_parts]
  refine rationalEq_of_eq ((added_term _ _ _ _ _).eqTrans ?_)
  simp only [term,inst2_diagSumBody]
  exact (diagonal h hj).eqTrans (column_at _ _ _).eqSymm

#print axioms parts_at
#print axioms energy_eq_total

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
