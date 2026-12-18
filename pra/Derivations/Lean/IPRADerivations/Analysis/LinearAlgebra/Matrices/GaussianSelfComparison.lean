import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianZeroCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentRadius
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledCuts

/-! # Comparing a compression with its own matrix family

Every entry of the difference vanishes, including after filtering.
This gives the sampled second moment bound at any price. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (subst_matSub)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalEnergyComparison (rescale_upper)
open RationalGaussianEmbedding (embed_zero scalar_recode_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem assembled_zero (s : PTm n) :
    Γ ⊢[PRAAx] zeroCells (assemble (zeroMat s s) (zeroMat s s) s s) s s := by
  unfold zeroCells
  ipra_enter [hi,hj] using [subst_cell,subst_assemble,subst_zeroMat,subst_qzero]
  have h := zeroMat_at _ _ _ _ hi hj
  exact (assemble_at _ _ hi hj).eqTrans
    ((Common.congrPairT (h.eqTrans scalar_recode_zero.eqSymm) h).eqTrans embed_zero)

theorem selected_zeroCells (tag T : PTm 2) (z : PTm n) {i s t : PTm n}
    (h : Γ ⊢[PRAAx] zeroCells (inst2 T i t) s s) :
    Γ ⊢[PRAAx] zeroCells (inst2 (selected tag T) i (selectionData s z t)) s s := by
  ipra_rcases eq_or_ne (inst2 tag i z) one as hit | miss with [h]
  · ipra_rw [selected_hit T _ _ hit] using [subst_zeroCells]
    exact h
  ipra_rw [selected_miss T _ _ miss] using [subst_zeroCells]
  exact assembled_zero _

def selfData (G W m s u : PTm n) :=
  let x := orbitData G W m s u
  errorData G W m s u x

ipra_subst selfData [subst_orbitData,subst_errorData]

theorem compression_zero (U : PTm 2) (G W m s u i : PTm n) :
    Γ ⊢[PRAAx] zeroCells (inst2 (errors U (compressions U)) i (selfData G W m s u)) s s := by
  unfold selfData
  ipra_rw [errors_at,compressions_at] using [subst_zeroCells,subst_matSub]
  exact sub_self_zeroCells _ _ _

theorem sampled_self (tag U : PTm 2) (N z G W m s u d K : PTm n) :
    let E := selected tag (errors U (compressions U))
    let e := selectionData s z (selfData G W m s u)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (secondMoment E s N e)) (natCode K) := by
  intro E e
  have h : Γ ⊢[PRAAx] levelRadius E s N e zero one := by
    unfold levelRadius E e
    ipra_enter [_hi] using [subst_radius,subst_inst2,subst_selectionData,subst_selfData]
    exact radius_zeroCells zero (le_refl one)
      (selected_zeroCells tag _ _ (compression_zero U _ _ _ _ _ _))
  exact rescale_upper (by ipra_le!) (by ipra_le!) (secondMoment_of_radius (le_refl one) h)

#print axioms assembled_zero
#print axioms selected_zeroCells
#print axioms compression_zero
#print axioms sampled_self

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
