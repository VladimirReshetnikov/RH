import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnBox
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGreedyMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyInducedMetric

/-! # One metric box for the whole orbit of a block

The inverse diagonal depends only on the ambient metric. The length
of each column is invariant, so a single test on the original block
also bounds the absolute sums in the selected basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15200

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (translateBlockBody inst2_translateBlockBody greedy199Param
  subst_greedy199Param greedyBasis greedyRank)
open RationalIndependentColumns (column_mul isometries subst_isometries isometry_at)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm subst_ratInv)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open private quadForm_isometry from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U : PTm 2} {G B T N m k y j a : PTm n}

def box (G B m k a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    fits (Syn.shift G) (Syn.shift B) (Syn.shift m) (var 0) (Syn.shift a))

ipra_subst box [Syn.shift_subst,Syn.subst_shift]

theorem fit_translate (iso : Γ ⊢[PRAAx] isMetricIsometry G T m)
    (h : Γ ⊢[PRAAx] box G B m k a) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] fits G (matMul T B m m k) m j a := by
  have e : Γ ⊢[PRAAx] rationalEq (quadForm G (colVec B m j) m)
      (quadForm G (colVec (matMul T B m m k) m j) m) :=
    rationalEq_trans (rationalEq_symm (quadForm_isometry iso))
      (quadForm_congr_vec (column_mul T B m m k j hj))
  ipra_specialize h at j as src with [hj] using [box,subst_fits]
  unfold fits
  ipra_enter [hi] with [e,src] using [subst_fits,subst_rationalLE,subst_rationalEq,
    subst_multiply,subst_quadForm,subst_colVec,subst_matMul,subst_cell,subst_ratInv]
  exact rationalLE_of_rationalEq_left (rationalEq_multiply_congr e (rationalEq_refl _))
    (fits_at src hi)

theorem translated (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G T m) (h : Γ ⊢[PRAAx] box G B m k a) :
    Γ ⊢[PRAAx] bounded (matMul T B m m k) m k (radius m a) := by
  unfold bounded
  ipra_enter [hj] with [sym,piv,iso,h] using [subst_box,subst_symmetric,subst_positivePivots,
    subst_isMetricIsometry,subst_rationalLE,subst_mass,subst_radius,subst_matMul]
  exact mass_box sym piv (fit_translate iso h hj)

theorem orbit (t : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (h : Γ ⊢[PRAAx] box G B m k a) :
    let W := translateBlockBody U
    let z := greedy199Param G zero B m k y
    Γ ⊢[PRAAx] bounded (greedyBasis W G N m k z t) m (greedyRank W G N m k z t) (radius m a) := by
  apply greedy t sym piv hN
  unfold blocks
  ipra_enter [hg] with [sym,piv,iso,h] using [subst_symmetric,subst_positivePivots,subst_isometries,
    subst_box,subst_bounded,subst_inst2,subst_greedy199Param,subst_radius]
  ipra_rw [inst2_translateBlockBody] using [subst_bounded]
  exact translated sym piv (isometry_at iso hg) h

#print axioms fit_translate
#print axioms translated
#print axioms orbit

end LeanProofs.IPRA.Analysis.RationalColumnMass
