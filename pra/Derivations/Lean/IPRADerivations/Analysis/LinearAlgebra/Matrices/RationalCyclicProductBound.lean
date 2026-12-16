import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicLength

/-! # Squared length after all the differences

Reorder one factor at a time, using only commutation with earlier
generators. The cost is a factor of four per difference. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalIndependentColumns (gram_product difference_length columnCap subst_columnCap column_cap_at column_mul)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm bilinearForm_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec subst_colVec colVec_congr_matEq rationalLE_of_rationalEq
  rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalArgmin (rationalEq rationalLE subst_rationalLE)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode multiply_one_right)
open RationalArithmetic (multiply add subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_add)
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

def invariantFamily (G U T N m f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ preserves (Syn.shift G) (Syn.shift U)
    (entry (Syn.shift T) (var 0)) (Syn.shift N) (Syn.shift m))

def bound (a f : PTm n) := multiply a (natCode (pw (two+two) f))

ipra_subst invariantFamily [Syn.shift_subst,Syn.subst_shift]
ipra_subst bound

theorem invariant_at {G U T N m f j : PTm n}
    (h : Γ ⊢[PRAAx] invariantFamily G U T N m f) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] preserves G U (entry T j) N m := by
  ipra_elim h at j with [hj] using [invariantFamily,subst_preserves,subst_entry]

theorem bound_zero (a : PTm n) : Γ ⊢[PRAAx] rationalEq (bound a zero) a := by
  unfold bound
  ipra_rw [pw_zero] using [RationalArgmin.subst_rationalEq,subst_multiply,subst_natCode]
  exact rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

theorem bound_succ (a j : PTm n) :
    Γ ⊢[PRAAx] multiply (bound a j) (natCode (two+two)) ≐ bound a (succ j) := by
  unfold bound
  ipra_rw [pw_succ] using [subst_multiply,subst_natCode]
  exact (RationalAlgebra.multiply_associative _ _ _).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (natCode_multiply _ _))

theorem product_step (G U T N m j x a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G N) (piv : Γ ⊢[PRAAx] positivePivots G N)
    (e : Γ ⊢[PRAAx] centralizes (entry T j) T m j)
    (iso : Γ ⊢[PRAAx] preserves G U (entry T j) N m)
    (ih : Γ ⊢[PRAAx] rationalLE
      (quadForm G (matMul U (matMul (product T m j) x m m one) N m one) N) (bound a j)) :
    Γ ⊢[PRAAx] rationalLE
      (quadForm G (matMul U (matMul (product T m (succ j)) x m m one) N m one) N)
      (bound a (succ j)) := by
  let P := product T m j
  let D := difference (entry T j) m
  have swap : Γ ⊢[PRAAx] commutes P D m := commute_difference (flip (commute_product e))
  have eq := matEq_trans (matMul_congr_left x m m one swap) (matMul_assoc D P x m m m one)
  ipra_rw [product_succ] using [subst_rationalLE,subst_quadForm,subst_matMul]
  exact rationalLE_of_rationalEq (quadForm_congr_vec (matMul_congr_right U N m one (matEq_symm eq)))
    (rationalEq_of_eq (bound_succ a j)) (difference_bound _ _ _ _ _ _ _ sym piv iso ih)

theorem product_length (G U T N m f x a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G N) (piv : Γ ⊢[PRAAx] positivePivots G N)
    (e : Γ ⊢[PRAAx] commuting T m f) (iso : Γ ⊢[PRAAx] invariantFamily G U T N m f)
    (h : Γ ⊢[PRAAx] rationalLE (quadForm G (matMul U x N m one) N) a) :
    Γ ⊢[PRAAx] rationalLE
      (quadForm G (matMul U (matMul (product T m f) x m m one) N m one) N) (bound a f) := by
  ipra_binduct_upto f using [subst_rationalLE,subst_quadForm,subst_matMul,subst_product,subst_bound]
  · ipra_rw [product_zero] using [subst_rationalLE,subst_quadForm,subst_matMul]
    exact rationalLE_of_rationalEq
      (quadForm_congr_vec (matMul_congr_right U N m one (matEq_symm (matMul_id_left x m one))))
      (rationalEq_symm (bound_zero a)) h
  · ipra_step [ih,hj] with [sym,piv,e,iso] using [subst_symmetric,subst_positivePivots,subst_commuting,
      subst_invariantFamily,subst_rationalLE,subst_quadForm,subst_matMul,subst_product,subst_bound]
    exact product_step _ _ _ _ _ _ _ _ sym piv (commuting_at e hj) (invariant_at iso hj) ih

#print axioms product_length

end LeanProofs.IPRA.Analysis.RationalCyclicAction
