import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairDependence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairMotion

/-! # The size identity when the action preserves the tested summand

The two diagonal blocks still have the prescribed scale. Dependence
of the two families makes the field norm vanish, so the size identity
holds for every minor, independently of the clearing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode_congr)
open RationalAbsoluteProduct (abs_congr)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_matMul determinant_eq_algNorm_blockAlgDet)
open RationalBorderScale (abs_natCode)
open RationalDeterminantOrder (diagLe)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_multiply_congr rationalEq_refl
  rationalEq_of_eq rationalEq_zero_of_zabs_eq_zero multiply_zero_right)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests

variable {n : ℕ} {Γ : List (Fm PTm n)} {h H N F Z W L V : PTm n}

theorem motion_diagonal (s : TracePair n)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L) :
    Γ ⊢[PRAAx] blockDiagonal (s.pairing h) two h N := by
  unfold motion at move
  ipra_rcases move as ⟨columns,iso,image,row,unit⟩
  have cross := pair_cross H columns
  have vals := pair_isometry iso image row unit (matEq_refl _ _ _)
  have h₀ := Order.lt_succ_of_le (Γ := Γ) (zero_le one)
  have h₁ := Order.lt_succ_of_le (Γ := Γ) (le_refl one)
  exact diagonal_pair (s.pair_read reg h₀ h₀ (matEq_trans cross.andE₁ vals.andE₁))
    (s.pair_read reg h₁ h₁ (matEq_trans cross.andE₂.andE₂ vals.andE₂.andE₂))

theorem singular_norm (s : TracePair n) (d : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (zeroDet : Γ ⊢[PRAAx] magnitude (determinant (s.pairing h) (two*h)) ≐ zero) :
    Γ ⊢[PRAAx] normIdentity s.E s.a (s.trace h) s.G s.Y s.v h zero d := by
  unfold regular at reg
  ipra_rcases reg as ⟨field,star,nz,_,hg,hy,metric⟩
  have rows := dual_forms star nz hg hy metric
  have norm := determinant_eq_algNorm_blockAlgDet s.E s.a (s.pairing h) two h field hh
    (isBlockAlgMat_matMul star.andE₁.andE₁ rows.andE₁ hy)
  have vanish := rationalEq_trans (rationalEq_symm norm) (rationalEq_zero_of_zabs_eq_zero zeroDet)
  have size := rationalEq_trans (abs_congr vanish) (abs_natCode zero)
  have sq : Γ ⊢[PRAAx] pw zero two ≐ zero := (Common.pw_two zero).eqTrans (zero_mul _)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) size)
    (rationalEq_of_eq ((multiply_zero_right _).eqTrans (natCode_congr sq.eqSymm)))

theorem shared_sizes (s : TracePair n) (d : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (stable : Γ ⊢[PRAAx] matEq (matMul F Z (s.v*h) (s.v*h) h)
      (matMul Z V (s.v*h) h h) (s.v*h) h) :
    Γ ⊢[PRAAx] s.sizes h N zero d := by
  have dep := pair_dependence (isometry_nonzero nz move.andE₂.andE₁) move.andE₂.andE₂.andE₁ stable
  have det := dependent_det (dualRows (s.trace h) s.G s.Y s.v two h) hh move.andE₁ dep
  exact .andI (s.motion_diagonal reg move) (.andI cap (s.singular_norm d hh reg det))

#print axioms motion_diagonal
#print axioms singular_norm
#print axioms shared_sizes

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
