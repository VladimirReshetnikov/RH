import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarZero

/-! # Two normalizations of the determinant estimate

For consecutive minors δ and ε, a cofactor relation identifies
the difference of their squared lengths with the star product
needed for the pair estimate. A norm-one coordinate gives the
zero case without any division. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalAbsoluteProduct (abs_congr)
open RationalBorderScale (abs_natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockHermitian)
open RationalBlockTriangular (matNeg zeroMat)
open RationalDeterminantOrder (diagLe)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl rationalEq_multiply_congr)
open RationalAlgebra (multiply_associative)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSelectedTests
open RationalStarAlgebraTraceForm (algStar algMul algNorm algNorm_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N u δ ε D c d : PTm n}

def difference (s : TracePair n) (h N δ ε : PTm n) :=
  matSub (algMul s.E h δ (algStar s.C h δ))
    (scaleMat (natCode (pw N two)) (algMul s.E h ε (algStar s.C h ε)) h one) h one

theorem of_consecutive (s : TracePair n) {k b : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (size : Γ ⊢[PRAAx] k*b ≐ pw N h*c)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (cells : Γ ⊢[PRAAx] s.entries h N u)
    (cofactor : Γ ⊢[PRAAx] matEq (algMul s.E h u δ)
      (matNeg (scaleMat (natCode N) ε h one) h one) h one)
    (minor : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h δ)) (natCode (k*d)))
    (term : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h (s.difference h N δ ε)))
      (natCode (pw c two))) :
    Γ ⊢[PRAAx] s.sizes h N b d := by
  have eq := matEq_trans (star_difference reg.andE₂.andE₁ u δ)
    (matSub_congr_matEq (matEq_refl _ h one) (star_scale s.E s.C cofactor))
  exact s.of_entries hh reg herm cap cells eq hk size minor term

theorem of_unit (s : TracePair n) (d : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (cells : Γ ⊢[PRAAx] s.entries h N u)
    (unit : Γ ⊢[PRAAx] matEq (algMul s.E h (algStar s.C h u) u) s.a h one) :
    Γ ⊢[PRAAx] s.sizes h N zero d := by
  have hd := matEq_refl (Γ := Γ) (zeroMat h one) h one
  have minor := rationalEq_trans (abs_congr (algNorm_unit s.E s.a h reg.andE₁.andE₁.andE₁))
    (abs_natCode one)
  have size := rationalEq_trans minor (rationalEq_of_eq (natCode_congr (one_mul one).eqSymm))
  have base := s.of_entries (b := zero) hh reg herm cap cells (star_zero s.a unit hd)
    (le_refl one) (by ipra_ring) size (star_zero_norm _ hd hh)
  refine .andI base.andE₁ (.andI cap ?_)
  have scale (x : PTm n) (h : Γ ⊢[PRAAx] pw d two * pw x two ≐ pw x two) :=
    rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr h))
  have join := (natCode_multiply (Γ := Γ) (pw d two) (pw one two)).eqTrans
    (natCode_congr (show Γ ⊢[PRAAx] pw d two * pw one two ≐ pw d two by
      ipra_rw [Common.pw_two one]
      ipra_ring))
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq join.eqSymm)
    (rationalEq_refl _)) (rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _)) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) base.andE₂.andE₂)
    (scale zero (by ipra_rw [Common.pw_two zero]; ipra_ring))

#print axioms of_consecutive
#print axioms of_unit

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
