import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianProductRadius

/-! # Compression estimates from an approximate intertwiner

For a Gaussian source W and a rational action P, write C(P) = W* P W.
Then V C(I) − C(P) = (V W* − W* P) W. This factorization requires
neither exact unitarity nor normalization of any input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalEnergyComparison (rescale_upper)
open RationalGaussianEmbedding (embed_congr embed_zero embed_one)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_diag identityMat_off)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open SpreadCodedMatrixAlgebra (matSub subst_matSub matId subst_matId matId_at matSub_congr
  rightMap_sub_left rightMap_id_left rightMap_id_right rightMap_canonical adjoint_canonical)
open SpreadMatrixTrace (same row chain pre post assoc flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W m s A B C D L : PTm n}

theorem embedded_identity (m : PTm n) :
    Γ ⊢[PRAAx] same (matrix (identityMat m) m m) (matId m) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matrix,subst_identityMat,subst_matId,subst_cell]
  ipra_scope [i,j] sh Δ
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm)
  ipra_rcases eq_or_ne i j as e | ne with [hi,hj]
  · exact (embed_congr (identityMat_diag _ _ _ hi hj e)).eqTrans
      (embed_one.eqTrans (delta_equal _ _ e).eqSymm)
  exact (embed_congr (identityMat_off _ _ _ hi hj ne)).eqTrans
    (embed_zero.eqTrans (delta_unequal _ _ ne).eqSymm)

theorem compressed_plain (W P m s : PTm n) :
    Γ ⊢[PRAAx] same (compressed (identityMat m) W P m s)
      (rightMap (rightMap (adjoint W m s) (matrix P m m) s m m) W s m s) s s :=
  chain (pre _ _ (chain (post _ _ (embedded_identity m))
    (rightMap_id_left _ _ _ (rightMap_canonical _ _ _ _ _)))) (flip (assoc _ _ _ _ _ _ _))

theorem compressed_identity (W m s : PTm n) :
    Γ ⊢[PRAAx] same (compressed (identityMat m) W (identityMat m) m s)
      (rightMap (adjoint W m s) W s m s) s s :=
  chain (compressed_plain _ _ _ _) (post _ _ (chain (pre _ _ (embedded_identity m))
    (rightMap_id_right _ _ _ (adjoint_canonical _ _ _))))

def rowError (V W P m s : PTm n) :=
  let L := adjoint W m s
  matSub (rightMap V L s s m) (rightMap L (matrix P m m) s m m) s m

ipra_subst rowError [subst_adjoint,subst_matSub,subst_rightMap,subst_matrix]

theorem compressedDifference_factor (U T : PTm 2) (W m s u t i : PTm n) :
    let R := rowError (inst2 T i t) W (inst2 U i u) m s
    Γ ⊢[PRAAx] same (compressedDifference U T W m s u t i) (rightMap R W s m s) s s :=
  chain (matSub_congr (chain (pre _ _ (compressed_identity _ _ _)) (flip (assoc _ _ _ _ _ _ _)))
    (compressed_plain _ _ _ _)) (flip (rightMap_sub_left _ _ _ _ _ _))

theorem compressedDifference_bound {T U : PTm 2} {i t u : PTm n}
    (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] radius W m s A B)
    (err : Γ ⊢[PRAAx] radius (rowError (inst2 T i t) W (inst2 U i u) m s) s m C D)
    (room : let R := m*(C*A)
      Γ ⊢[PRAAx] le (L*(s*(s*(R*R)))) ((D*B)*(D*B)*s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (total (compressedDifference U T W m s u t i) s s))
      (natCode s) := by
  have prod := radius_of_same (compressedDifference_factor U T W m s u t i)
    (radius_product hd hb err src)
  have h := Common.one_le_mul _ _ hd hb
  exact rescale_upper (Common.one_le_mul _ _ h h) room (total_of_radius h prod)

#print axioms compressed_identity
#print axioms compressedDifference_factor
#print axioms compressedDifference_bound

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
