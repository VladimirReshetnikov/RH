import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceCeiling
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative

/-! Convert a lower bound on the Gram determinant into a bound on the computed inverse height. The estimate does not involve the size of any sampled denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryBounds rowBounds subst_entryBounds)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalLowerBounds (lower norm_positive inverse_bound subst_lower)
open GaussianRationalSquareInverse (table subst_table inverse_bound_at right_identity)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries)
open GaussianScalarCramerBound (cost subst_cost)
open SpreadOrthogonalProjector (gram)
open TerminalRowWeightedGram (weighted_gram_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_entries (A m B U : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] le one U) (a : Γ ⊢[PRAAx] entryBounds A m B)
    (d : Γ ⊢[PRAAx] lower (scalarDet A m) one U)
    (id : Γ ⊢[PRAAx] identityEntries (matrixProduct A (table A m) m) m) :
    Γ ⊢[PRAAx] entryBounds (table A m) m (cost m B one U) := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hb,hu,a,d,id] using [subst_table,subst_entryBounds,subst_identityEntries,
    subst_matrixProduct,subst_lower,subst_scalarDet,subst_cost,one]
  ipra_scope [i,j] sh Δ shifting [A,m,B,U]
  exact inverse_bound_at A' (table A' m') m' B' U' i j hb a
    (.andI (norm_positive _ _ _ (le_refl _) hu d) (inverse_bound _ _ _ (le_refl _) hu d)) id hi hj

def inversePrice (m B U : PTm n) := succ (two*cost m B one U)

ipra_subst inversePrice [subst_cost]

theorem height_of_lower (Y b m B U : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hu : Γ ⊢[PRAAx] le one U) (a : Γ ⊢[PRAAx] entryBounds (gram Y b m) m B)
    (d : Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one U) :
    Γ ⊢[PRAAx] le (height Y b m) (inversePrice m B U) := by
  let A := gram Y b m
  have s := weighted_gram_shape (Γ := Γ) one Y b m zero
  have ne := GaussianRationalRootLogDerivative.nonzero_of_norm_positive (scalarDet A m)
    (norm_positive _ _ _ (le_refl _) hu d)
  have full := full_rank_of_nonzero A m s ne
  have id := right_identity A m (GaussianRationalTransposeRank.full A m s full)
  exact cap_le _ _ _ (inverse_entries A m B U hb hu a d id)

#print axioms inverse_entries
#print axioms height_of_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (inverse_entries inversePrice subst_inversePrice height_of_lower)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
