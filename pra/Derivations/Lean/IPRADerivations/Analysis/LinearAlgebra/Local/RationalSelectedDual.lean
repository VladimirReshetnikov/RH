import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSeparation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowFactor

/-! # Assembling columns dual to a list of selected rows

The program F receives a row label and a shared parameter, and returns
one column. Pairing each column with the selected rows gives a right
inverse modulo a prime power. The original matrix may be rectangular. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table table_lookup)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (subMat_at)
open RationalBlockTriangular (zeroMat_at)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_subtract_congr)
open RationalFiniteSum (sum_ext termwiseEq)
open RationalIntegralBlocks (integral_of_integer integer_identity)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalMatrixValuation (modAt subst_modAt bound boundRow cell_bound nat_scale_congr)
open RationalNaturalScaling (scale_zero)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F : PTm 2} {p e R H M m r x i j : PTm n}

private def columnBody (F : PTm 2) : PTm 3 :=
  cell (inst2 F (entry (fstT (var 2)) (var 1)) (sndT (var 2))) (var 0) zero

def columns (F : PTm 2) (R m r x : PTm n) := table (columnBody F) m r (pairT R x)

ipra_subst columns [subst_table,subst_pairT]

theorem columns_at (F : PTm 2) (R x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (columns F R m r x) i j ≐ cell (inst2 F (entry R j) x) i zero := by
  refine (table_lookup (columnBody F) m r (pairT R x) i j hi hj).eqTrans ?_
  simp only [columnBody,subst_cell,subst_inst2,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val,PTm.subst_zero]
  exact cell_congr (congrInst2 _ (entry_congr (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))
    (.eqRefl _) (.eqRefl _)

theorem selection_integral (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] valid R r M) :
    Γ ⊢[PRAAx] integralRect p (selection R r M) r M :=
  integral_of_integer hp (integer_rows ok (integer_identity M))

def columnsIntegral (F : PTm 2) (p R m r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ integralRect (Syn.shift p)
    (inst2 F (entry (Syn.shift R) (var 0)) (Syn.shift x)) (Syn.shift m) one)

ipra_subst columnsIntegral [subst_integralRect,subst_inst2,subst_entry,Syn.subst_shift,Syn.shift_subst]

private theorem column_integral_at (h : Γ ⊢[PRAAx] columnsIntegral F p R m r x)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] integralRect p (inst2 F (entry R j) x) m one := by
  ipra_elim h at j with [hj] using [columnsIntegral,subst_integralRect,subst_inst2,subst_entry]

theorem columns_integral (h : Γ ⊢[PRAAx] columnsIntegral F p R m r x) :
    Γ ⊢[PRAAx] integralRect p (columns F R m r x) m r := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [h] using [subst_columnsIntegral,subst_columns,subst_integral,subst_cell]
  have col := column_integral_at h hj
  exact integral_congr (.eqRefl _) (columns_at F _ _ hi hj).eqSymm
    (integralRect_at col hi (zero_lt_succ zero))

private theorem row_cell (H i : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (nextRow H i m) zero j ≐ cell H i j :=
  (subMat_at H i zero one m zero j (zero_lt_succ zero) hj).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))

theorem column_pairing (F : PTm 2) (R H m x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul H (columns F R m r x) M m r) i j)
      (cell (matMul (nextRow H i m) (inst2 F (entry R j) x) one m one) zero zero) := by
  have z : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ hi hj)
    (rationalEq_trans ?_ (rationalEq_symm (matMul_cell_eq_ratSum _ _ _ _ _ _ _ z z)))
  refine rationalEq_of_eq (sum_ext _ _ m _ _ ?_)
  unfold termwiseEq
  ipra_enter [hk] with [hj] using [subst_pairT,subst_columns,subst_nextRow,subst_entry,subst_inst2]
  exact rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((multiply_congr (row_cell _ _ hk).eqSymm
      (columns_at F _ _ hk hj)).eqTrans (inst2_matMulSumBody _ _ _ _ _).eqSymm))

theorem selected_pairing (F : PTm 2) (H m x : PTm n)
    (ok : Γ ⊢[PRAAx] valid R r M) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (matMul (selection R r M) H r M m) (columns F R m r x) r m r) i j)
      (cell (matMul (nextRow H (entry R i) m) (inst2 F (entry R j) x) one m one) zero zero) :=
  rationalEq_trans (matEq_at (matMul_assoc _ _ _ _ _ _ _) hi hj)
    (rationalEq_trans (selected_at _ hi (valid_at ok hi) hj)
      (column_pairing F R H m x (valid_at ok hi) hj))

private theorem delta_cell (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (identityMat r) i j)
      (cell (scaleMat (natCode (eqb i j)) (identityMat one) one one) zero zero) := by
  have z : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
  ipra_cases (eq_or_ne i j) as [eq,ne] with [hi,hj,z]
  · refine rationalEq_trans (rationalEq_of_eq ((identityMat_diag _ _ _ hi hj eq).eqTrans
      (identityMat_diag one zero zero z z (.eqRefl _)).eqSymm)) ?_
    exact rationalEq_symm (matEq_at (matEq_trans (nat_scale_congr _ _ _ (eqb_of_eq eq))
      (scaleMat_one _ _ _)) z z)
  · refine rationalEq_trans (rationalEq_of_eq ((identityMat_off _ _ _ hi hj ne).eqTrans
      (zeroMat_at one one zero zero z z).eqSymm)) ?_
    exact rationalEq_symm (matEq_at (matEq_trans (nat_scale_congr _ _ _ (eqb_of_ne ne))
      (scale_zero _ _ _)) z z)

def dualEntry (F : PTm 2) (p e R H m x i j : PTm n) :=
  modAt p e (matMul (nextRow H (entry R i) m) (inst2 F (entry R j) x) one m one)
    (scaleMat (natCode (eqb i j)) (identityMat one) one one) one one

ipra_subst dualEntry [subst_modAt,subst_matMul,subst_nextRow,subst_entry,subst_inst2,
  subst_scaleMat,subst_natCode,subst_eqb,subst_identityMat]

def dualRow (F : PTm 2) (p e R H m r x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ dualEntry F (Syn.shift p) (Syn.shift e) (Syn.shift R)
    (Syn.shift H) (Syn.shift m) (Syn.shift x) (Syn.shift i) (var 0))

def dual (F : PTm 2) (p e R H m r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ dualRow F (Syn.shift p) (Syn.shift e) (Syn.shift R)
    (Syn.shift H) (Syn.shift m) (Syn.shift r) (Syn.shift x) (var 0))

ipra_subst dualRow [subst_dualEntry,Syn.subst_shift,Syn.shift_subst]
ipra_subst dual [subst_dualRow,Syn.subst_shift,Syn.shift_subst]

theorem dual_at (h : Γ ⊢[PRAAx] dual F p e R H m r x)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] dualEntry F p e R H m x i j := by
  ipra_elim h at i with [hi] using [dual,subst_dualRow]
    at j with [hj] using [dualRow,subst_dualEntry]

theorem dual_modAt (hp : Γ ⊢[PRAAx] prime p) (ok : Γ ⊢[PRAAx] valid R r M)
    (h : Γ ⊢[PRAAx] dual F p e R H m r x) :
    Γ ⊢[PRAAx] modAt p e
      (matMul (matMul (selection R r M) H r M m) (columns F R m r x) r m r)
      (identityMat r) r r := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,ok,h] using [subst_prime,subst_valid,subst_dual,subst_matMul,
    subst_selection,subst_columns,subst_identityMat,subst_matSub,subst_cell,subst_atLeast]
  have d := dual_at h hi hj
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound d (zero_lt_succ zero) (zero_lt_succ zero))
  refine rationalEq_trans (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj)) ?_
  exact rationalEq_trans (rationalEq_subtract_congr (selected_pairing F _ _ _ ok hi hj)
    (delta_cell hi hj)) (rationalEq_of_eq
      (matSub_at _ _ _ _ _ _ (zero_lt_succ zero) (zero_lt_succ zero)).eqSymm)

#print axioms subst_columns
#print axioms columns_at
#print axioms selection_integral
#print axioms subst_columnsIntegral
#print axioms columns_integral
#print axioms column_pairing
#print axioms selected_pairing
#print axioms subst_dualEntry
#print axioms subst_dualRow
#print axioms subst_dual
#print axioms dual_at
#print axioms dual_modAt

end LeanProofs.IPRA.Analysis.RationalRowLookup
