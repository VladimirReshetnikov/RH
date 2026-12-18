import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages

/-! # Column mass under a basis extension

An accepted column has the same absolute sum as its source even
when the two rational encodings differ. Consequently a common
mass bound survives any step of independent column selection. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open GaussianRationalSyntheticBounds (qL1_congr)
open RationalArgmin (rationalEq_congr rationalLE subst_rationalLE rationalLE_congr)
open RationalBlockMatrices (subMat subst_subMat)
open RationalFiniteSum (sum_ext)
open RationalGaussianEmbedding (embed_equal)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch colVec colVec_at subst_colVec
  absorbBasis absorbRank absorbCols_kernel_complement)
open RationalSelectedColumns (selected_at)
open RationalSymmetricFactorization (symmetric positivePivots)
open private colVec_eq_subMat_colVec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {B V W m k u idx c a i j : PTm n}

theorem mass_eq (eq : Γ ⊢[PRAAx] matEq (colVec B m i) (colVec V m j) m one) :
    Γ ⊢[PRAAx] mass B m i ≐ mass V m j := by
  unfold mass
  apply sum_ext
  ipra_enter [hx] with [eq] using [subst_matEq,subst_colVec]
  ipra_scope x sh Δ shifting [B,V,m,i,j]
  have e := rationalEq_congr (colVec_at B' m' i' x hx) (colVec_at V' m' j' x hx)
    (matEq_at eq hx (le_refl one))
  exact rationalEq_congr ((body_at B' i' x).eqTrans
    ((qL1_congr (embed_equal _ _ e)).eqTrans (body_at V' j' x).eqSymm)).eqSymm
    (.eqRefl _) (.eqRefl _)

theorem mass_le (eq : Γ ⊢[PRAAx] matEq (colVec B m i) (colVec V m j) m one)
    (h : Γ ⊢[PRAAx] bounded V m k a) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalLE (mass B m i) a := by
  ipra_specialize h at j as b with [hj] using [bounded]
  exact rationalLE_congr (mass_eq eq).eqSymm (.eqRefl _) b

theorem extend (pre : Γ ⊢[PRAAx] matEq (subMat B zero zero m u) V m u)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c k)
    (old : Γ ⊢[PRAAx] bounded V m u a) (pool : Γ ⊢[PRAAx] bounded W m k a) :
    Γ ⊢[PRAAx] bounded B m (u+c) a := by
  unfold bounded
  ipra_enter [hj] with [pre,sel,old,pool] using
    [subst_matEq,subst_subMat,subst_absorbIdxMatch,subst_bounded,subst_rationalLE,subst_mass]
  ipra_scope j sh Δ shifting [u]
  ipra_rcases lt_or_le j u' as ltj | gej with *
  · exact mass_le (colVec_eq_subMat_colVec pre ltj) old ltj
  · have pick := selected_at sel (LeanProofs.IPRA.Foundations.FiniteSetCoproducts.monus_lt gej hj)
    have eq := pick.andE₂
    ipra_rw [(eq_add_of_le gej).eqSymm] at eq using [subst_matEq,subst_colVec]
    exact mass_le eq pool pick.andE₁

theorem absorb {G : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u)
    (old : Γ ⊢[PRAAx] bounded V m u a) (pool : Γ ⊢[PRAAx] bounded W m k a) :
    Γ ⊢[PRAAx] bounded (absorbBasis G V W m u k) m (absorbRank G V W m u k) a := by
  have h := absorbCols_kernel_complement G V W m u k sym piv pos
  dsimp only at h
  ipra_rcases h as ⟨_,_,size,pre,_,_,_,_,_,_,_,pick⟩
  ipra_rw [size] using [subst_bounded]
  exact extend pre pick old pool

#print axioms mass_eq
#print axioms extend
#print axioms absorb

end LeanProofs.IPRA.Analysis.RationalColumnMass
