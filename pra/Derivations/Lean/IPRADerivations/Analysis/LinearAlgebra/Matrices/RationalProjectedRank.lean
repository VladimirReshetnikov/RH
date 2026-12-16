import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedTrace

/-! # Rank retained by orthogonal projection

The projector Q returned by selecting columns of P X fixes P D,
where D projects onto X. Two contractions bound the squared
Hilbert–Schmidt norm of P D by the trace of Q. The complementary
energy costs at most the codimension of P. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add add_monotone)
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (add_associative add_congr)
open RationalArithmetic (add)
open RationalArgmin (rationalEq rationalLE rationalLE_congr reflexive transitive)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_refl
  rationalEq_add_congr rationalEq_recode)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
open RationalMetricTraceInequalities
open private le_of_natCode_le from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixes_projected_product {Q P X m k : PTm n} (B l : PTm n)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q (matMul P X m m k) m m k) (matMul P X m m k) m k) :
    let Y := matMul P (matMul X B m k l) m m l
    Γ ⊢[PRAAx] matEq (matMul Q Y m m l) Y m l := by
  have assoc := matMul_assoc (Γ := Γ) P X B m m k l
  exact matEq_trans (matMul_congr_right Q m m l (matEq_symm assoc))
    (matEq_trans (matEq_symm (matMul_assoc Q (matMul P X m m k) B m m k l))
      (matEq_trans (matMul_congr_left B m k l fix) assoc))

theorem fixes_projected_range {Q P X m k : PTm n} (G : PTm n)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q (matMul P X m m k) m m k) (matMul P X m m k) m k) :
    let Y := matMul P (metricProjector G X m k) m m m
    Γ ⊢[PRAAx] matEq (matMul Q Y m m m) Y m m :=
  fixes_projected_product G m (fixes_projected_product (transpose X m k) m
    (fixes_projected_product _ k fix))

theorem projector_energy {G P m : PTm n}
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] hsNormSq G G P m m ≐ matTrace P m :=
  (matTrace_selfAdjoint_sq_eq_hsNormSq G P m
    (symmetric_positive_nonzero _ _ sym piv) pr.andE₂).eqSymm.eqTrans (matTrace_congr_matEq pr.andE₁)

theorem projected_energy (G P D Q m : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (dr : Γ ⊢[PRAAx] orthProjector G D m)
    (qr : Γ ⊢[PRAAx] orthProjector G Q m)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q (matMul P D m m m) m m m) (matMul P D m m m) m m) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G G (matMul P D m m m) m m) (matTrace Q m) := by
  have eq := matEq_trans (matMul_assoc Q P D m m m m) fix
  exact rationalLE_congr (hsNormSq_congr_matEq eq) (projector_energy sym piv qr)
    (transitive (hsNormSq_right_projector_le G G D (matMul Q P m m m) m m sym piv sym piv dr)
      (hsNormSq_right_projector_le G G P Q m m sym piv sym piv pr))

theorem rank_loss_of_fix (G P D Q m r k q : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (dr : Γ ⊢[PRAAx] orthProjector G D m)
    (qr : Γ ⊢[PRAAx] orthProjector G Q m)
    (pt : Γ ⊢[PRAAx] matTrace P m ≐ natCode r)
    (dt : Γ ⊢[PRAAx] matTrace D m ≐ natCode k)
    (qt : Γ ⊢[PRAAx] matTrace Q m ≐ natCode q)
    (fix : Γ ⊢[PRAAx] matEq (matMul Q (matMul P D m m m) m m m) (matMul P D m m m) m m) :
    Γ ⊢[PRAAx] le (k+r) (q+m) := by
  let C := matSub (identityMat m) P m m
  have kept := rationalLE_congr (.eqRefl _) qt (projected_energy G P D Q m sym piv pr dr qr fix)
  have lost := rationalLE_congr (.eqRefl _) (projector_energy sym piv (orthProjector_complement pr))
    (hsNormSq_right_projector_le G G D C m m sym piv sym piv dr)
  have split := hsNormSq_left_pythagoras G G P D m m pr
  have cap := rationalLE_of_rationalEq
    (rationalEq_trans (rationalEq_symm split) (rationalEq_of_eq ((projector_energy sym piv dr).eqTrans dt)))
    (rationalEq_refl _) (add_monotone _ _ _ _ kept lost)
  have total : Γ ⊢[PRAAx] rationalEq (add (matTrace C m) (natCode r)) (natCode m) :=
    rationalEq_trans (rationalEq_of_eq ((add_congr
      ((matTrace_sub _ _ _).eqTrans (RationalDivision.subtract_congr (matTrace_id m) pt))
      (.eqRefl _)).eqTrans (RationalDivision.add_subtract_cancel _ _))) (rationalEq_recode _)
  have rhs := rationalEq_trans (rationalEq_of_eq (add_associative (natCode q) (matTrace C m) (natCode r)))
    (rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) total)
      (rationalEq_of_eq (natCode_add q m)))
  exact le_of_natCode_le (rationalLE_of_rationalEq (rationalEq_of_eq (natCode_add k r)) rhs
    (add_monotone _ _ _ _ cap (reflexive _)))

theorem projected_rank (G P X m r k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (pt : Γ ⊢[PRAAx] matTrace P m ≐ natCode r)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G X m k) k)) :
    Γ ⊢[PRAAx] le (k+r) (selectedRank G (matMul P X m m k) m k + m) := by
  have sel := selected_projector G (matMul P X m m k) m k sym piv
  exact rank_loss_of_fix G P _ _ m r k _ sym piv pr (orthProjector_metricProjector G X m k sym nz)
    sel.andE₁ pt (metricProjector_trace G X m k nz) sel.andE₂.andE₁
    (fixes_projected_range G sel.andE₂.andE₂)

#print axioms projected_energy
#print axioms projected_rank

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
