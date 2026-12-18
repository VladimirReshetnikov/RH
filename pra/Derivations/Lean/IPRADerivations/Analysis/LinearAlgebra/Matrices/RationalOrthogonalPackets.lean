import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRank
import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers

/-! # Adding orthogonal packets of functions

A row of P may be the rational sum of a packet of nonrational functions.
Only the row sums are used here. For pairwise orthogonal rows, each of
squared length m times its value at zero, the same relation holds on
adding all rows. The number of rows may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalPackets

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply subst_natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (body mass subst_mass body_at partition)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq reflexive)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_one_left multiply_one_right multiply_rationalEq_congr
  rationalEq_recode rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_refl)
open RationalFiniteSum (term termwiseEq sum_ext)
open RationalIndependentColumns (column_mul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody row_at)
open RationalOrthogonalBasis (colVec colVec_at subst_colVec)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_right)
open RationalRowSampling (ones subst_ones)
open RationalSignedPairing (squares)
open RationalStarAlgebraTraceForm (matMul_cell_eq_ratSum inst2_matMulSumBody)
open RationalSumConstants (sum_nat_codes)
open RationalTranslatedRank (budget)
open private ones_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open private lt_one_eq_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {P k m a x : PTm n} {W : PTm 2}

def orthogonal (P k m : PTm n) :=
  let Q := transpose P k m
  matEq (matMul P Q k m k) (scaleMat (natCode m) (diagMat k (entry Q zero)) k k) k k

def weights (W : PTm 2) (P k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    rationalEq (cell (Syn.shift P) (var 0) zero) (natCode (inst2 W (var 0) (Syn.shift x))))

def total (P k m : PTm n) := matMul (ones k) P one k m
def data (P k m : PTm n) := pairT (total P k m) zero

ipra_subst orthogonal [subst_matEq,subst_matMul,subst_scaleMat,subst_diagMat,subst_entry,
  subst_transpose,subst_natCode]
ipra_subst weights [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_natCode,subst_inst2]
ipra_subst total [subst_matMul,subst_ones]
ipra_subst data [subst_total]

theorem origin (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] weights W P k x) :
    Γ ⊢[PRAAx] rationalEq (cell (total P k m) zero zero) (natCode (ap2 (sumF W) k x)) := by
  refine rationalEq_trans (matMul_cell_eq_ratSum _ _ _ _ _ _ _ (le_refl one) hm)
    (rationalEq_of_eq (Prf.eqTrans ?_ (sum_nat_codes W k x)))
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hi] using [subst_ones,subst_inst2,subst_rationalEq]
  have w := h.allOpen.wk.impE hi
  refine rationalEq_trans (rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans
    ((multiply_congr (ones_at (le_refl one) hi) (.eqRefl _)).eqTrans (multiply_one_left _)))) ?_
  unfold inst2
  rw [subst_natCode]
  exact rationalEq_trans (rationalEq_recode _) w

private theorem read_column (P k : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] matEq (matMul (diagMat k (entry (transpose P k m) zero))
      (transpose (ones k) one k) k k one) (colVec P k zero) k one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hm] using [subst_cell,subst_rationalEq,subst_matMul,subst_diagMat,
    subst_entry,subst_transpose,subst_ones,subst_colVec]
  ipra_rw [lt_one_eq_zero hj] using [subst_cell,subst_rationalEq]
  refine rationalEq_trans (matMul_diag_left _ _ _ _ _ _ hi (le_refl one)) ?_
  have a := (transpose_lookup _ _ _ _ _ hi (le_refl one)).eqTrans (ones_at (le_refl one) hi)
  have b := transpose_lookup (Γ := _) (Syn.shift (Syn.shift P)) _ _ _ _ hm hi
  exact rationalEq_trans (rationalEq_of_eq ((multiply_congr b a).eqTrans (multiply_one_right _)))
    (rationalEq_trans (rationalEq_recode _) (rationalEq_of_eq (colVec_at _ _ _ _ hi).eqSymm))

theorem total_square (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] orthogonal P k m) :
    let S := total P k m
    Γ ⊢[PRAAx] matEq (matMul S (transpose S one m) one m one)
      (scaleMat (natCode m) (colVec S one zero) one one) one one := by
  intro S
  let e := ones k
  let t := transpose e one k
  let Q := transpose P k m
  have path := matEq_trans (matEq_symm (matMul_assoc P Q t k m k one))
    (matEq_trans (matMul_congr_left t k k one h)
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_refl _) (read_column P k hm))))
  refine matEq_trans (matMul_congr_right S one m one (transpose_matMul e P one k m)) ?_
  refine matEq_trans (matMul_assoc e P _ one k m one) (matEq_trans
    (matMul_congr_right e one k one path) ?_)
  exact matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (column_mul e P one k m zero hm))

theorem row_square (S m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (squares rowBody m (pairT S zero))
      (cell (matMul S (transpose S one m) one m one) zero zero) := by
  refine rationalEq_symm (rationalEq_trans
    (matMul_cell_eq_ratSum _ _ _ _ _ _ _ (le_refl one) (le_refl one)) (rationalEq_of_eq ?_))
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hi] using [subst_rationalEq,subst_inst2,subst_transpose]
  refine rationalEq_of_eq ((inst2_matMulSumBody _ _ _ _ _).eqTrans ?_)
  unfold inst2
  rw [subst_multiply]
  ipra_scope j sh Δ shifting [S]
  have e := (row_at (Γ := Δ) S' zero j).eqSymm
  exact multiply_congr e ((transpose_lookup _ _ _ _ _ hi (le_refl one)).eqTrans e)

theorem total_energy (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] orthogonal P k m) :
    Γ ⊢[PRAAx] rationalEq (squares rowBody m (data P k m))
      (multiply (natCode m) (cell (total P k m) zero zero)) := by
  refine rationalEq_trans (row_square _ _) (rationalEq_trans
    (matEq_at (total_square hm h) (le_refl one) (le_refl one)) ?_)
  exact rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans
    (multiply_congr (.eqRefl _) (colVec_at _ _ _ _ (le_refl one))))

theorem budget_of_origin (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] orthogonal P k m)
    (unit : Γ ⊢[PRAAx] rationalEq (cell (total P k m) zero zero) (natCode a)) :
    Γ ⊢[PRAAx] budget rowBody m (data P k m) a := by
  refine .andI (rationalEq_trans (rationalEq_of_eq (row_at _ _ _)) unit) ?_
  exact rationalLE_of_rationalEq_right (rationalEq_trans (total_energy hm h)
    (rationalEq_of_eq ((multiply_rationalEq_congr (rationalEq_refl _) unit).eqTrans
      (natCode_multiply _ _)))) (reflexive _)

theorem budget_of_packets (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] orthogonal P k m)
    (hw : Γ ⊢[PRAAx] weights W P k x) :
    Γ ⊢[PRAAx] budget rowBody m (data P k m) (ap2 (sumF W) k x) :=
  budget_of_origin hm h (origin hm hw)

/-- Group an arbitrary list of natural weights by packet. Repeated
tags and empty packets are both permitted. -/
def grouped (tag W : PTm 2) (P k m N z x : PTm n) :=
  covers tag N k z ⋏ orthogonal P k m ⋏
    Fm.all (lt (var 0) (Syn.shift k) ⟶
      rationalEq (cell (Syn.shift P) (var 0) zero)
        (natCode (mass tag W (Syn.shift N) (var 0) (Syn.shift z) (Syn.shift x))))

ipra_subst grouped [subst_covers,subst_orthogonal,subst_mass,subst_cell,subst_natCode,
  subst_rationalEq,Syn.shift_subst,Syn.subst_shift]

theorem budget_of_grouping {tag : PTm 2} {N z : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] grouped tag W P k m N z x) :
    Γ ⊢[PRAAx] budget rowBody m (data P k m) (ap2 (sumF W) N x) := by
  have hw : Γ ⊢[PRAAx] weights (body tag W) P k (pairT N (pairT z x)) := by
    unfold weights
    ipra_enter [hi] using [subst_rationalEq,subst_natCode,subst_cell,subst_inst2]
    ipra_rw [body_at] using [subst_rationalEq,subst_natCode]
    exact h.andE₂.andE₂.allOpen.wk.impE hi
  have b := budget_of_packets hm h.andE₂.andE₁ hw
  ipra_rw [partition tag W _ _ _ _ h.andE₁] at b using [RationalTranslatedRank.subst_budget]
  exact b

#print axioms budget_of_grouping
#print axioms origin
#print axioms total_energy
#print axioms budget_of_packets

end LeanProofs.IPRA.Analysis.RationalOrthogonalPackets
