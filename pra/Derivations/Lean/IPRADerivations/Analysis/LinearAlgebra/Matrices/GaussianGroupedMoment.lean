import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkCharges

/-! # Splitting the Gaussian second moment of grouped matrix terms

Sum the K pieces separately in each rational coordinate, then join
the two matrices into a Gaussian matrix. The squared norm splits
over the coordinates before bounding the mixed terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_congr add_shuffle)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalFiniteSum (term sum subst_term subst_sum sum_monotone termwiseLE)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq_of_eq)
open RationalMatrixFamilies (pieceSum sumData subst_sumData diagonalBody pieceData subst_pieceData
  diagonal_at errorBody errorData subst_errorData error_at crossError cross_bound cross_error_bounds
  pieceSum_at)
open RationalMetricTraceInequalities (hsNormSq)
open RationalSumAdditivity (sum_additive added_term addedBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def groupedData (s K x y : PTm n) := pairT s (pairT K (pairT x y))

def grouped (X Y : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let v := sndT (var 1)
  let K := fstT v
  let u := sndT v
  assemble (inst2 (pieceSum X) (var 0) (sumData s K (fstT u)))
    (inst2 (pieceSum Y) (var 0) (sumData s K (sndT u))) s s

def mixedTerms (X : PTm 2) := errorBody (crossError (pieceSum X) X)

def diagonalData (s K x : PTm n) := pieceData (identityMat s) s K x

def mixedData (s K x : PTm n) :=
  pairT K (errorData (identityMat s) (identityMat s) s (sumData s K x) x)

def diagonalTotal (X Y : PTm 2) (N s K x y : PTm n) :=
  add (sum (diagonalBody X) N (diagonalData s K x)) (sum (diagonalBody Y) N (diagonalData s K y))

def mixedTotal (X Y : PTm 2) (N s K x y : PTm n) :=
  add (sum (mixedTerms X) N (mixedData s K x)) (sum (mixedTerms Y) N (mixedData s K y))

ipra_subst groupedData
ipra_subst diagonalData [subst_pieceData,subst_identityMat]
ipra_subst mixedData [subst_errorData,subst_identityMat,subst_sumData]
ipra_subst diagonalTotal [subst_add,subst_sum,subst_diagonalData]
ipra_subst mixedTotal [subst_add,subst_sum,subst_mixedData]

theorem grouped_at (X Y : PTm 2) (s K x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped X Y) i (groupedData s K x y) ≐
      assemble (inst2 (pieceSum X) i (sumData s K x)) (inst2 (pieceSum Y) i (sumData s K y)) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,groupedData s K x y] (grouped X Y) ≐ _
  simp only [grouped,groupedData,subst_assemble,subst_inst2,subst_sumData,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_assemble,subst_inst2,subst_sumData]

theorem pieces_bound (X : PTm 2) (s K x i : PTm n) :
    Γ ⊢[PRAAx] rationalLE
      (hsNormSq (identityMat s) (identityMat s) (inst2 (pieceSum X) i (sumData s K x)) s s)
      (add (term (diagonalBody X) i (diagonalData s K x)) (term (mixedTerms X) i (mixedData s K x))) :=
  rationalLE_congr (.eqRefl _)
    (add_congr (diagonal_at X _ _ _ _ _).eqSymm (error_at _ _ _ _).eqSymm)
    (cross_bound (matEq_of_eq (pieceSum_at X _ _ _ _)) (cross_error_bounds _ _ _ _ _ _ _ _ _))

theorem grouped_term (X Y : PTm 2) (s K x y i : PTm n) :
    let D := pairT (diagonalData s K x) (diagonalData s K y)
    let E := pairT (mixedData s K x) (mixedData s K y)
    Γ ⊢[PRAAx] rationalLE (term (levelEnergy (grouped X Y)) i (pairT s (groupedData s K x y)))
      (term (addedBody (addedBody (diagonalBody X) (diagonalBody Y))
        (addedBody (mixedTerms X) (mixedTerms Y))) i (pairT D E)) := by
  intro D E
  have h := (levelEnergy_at (Γ := Γ) (grouped X Y) s (groupedData s K x y) i)
  ipra_rw [grouped_at] at h using [subst_total]
  refine rationalLE_congr ((h.eqTrans (energy_eq_total (assemble_parts _ _ _ _)).eqSymm).eqSymm)
    ?_ (add_monotone _ _ _ _ (pieces_bound X s K x i) (pieces_bound Y s K y i))
  exact (add_shuffle _ _ _ _).eqTrans
    ((add_congr (added_term _ _ _ _ _).eqSymm (added_term _ _ _ _ _).eqSymm).eqTrans
      (added_term _ _ _ _ _).eqSymm)

theorem grouped_moment (X Y : PTm 2) (N s K x y : PTm n) :
    Γ ⊢[PRAAx] rationalLE (secondMoment (grouped X Y) s N (groupedData s K x y))
      (add (diagonalTotal X Y N s K x y) (mixedTotal X Y N s K x y)) := by
  refine rationalLE_congr (.eqRefl _) ((sum_additive _ _ _ _ _).eqTrans
    (add_congr (sum_additive _ _ _ _ _) (sum_additive _ _ _ _ _))) ?_
  apply sum_monotone
  unfold termwiseLE
  ipra_enter [_hi] using [subst_rationalLE,subst_term,subst_groupedData,subst_diagonalData,subst_mixedData]
  exact grouped_term X Y _ _ _ _ _

#print axioms grouped_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
