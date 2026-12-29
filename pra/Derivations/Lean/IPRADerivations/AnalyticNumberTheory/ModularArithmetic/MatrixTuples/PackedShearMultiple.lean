import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffineChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarLine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero

/-! # Enlarging the multiplier in a family of shear counts

At a fixed modulus, multiply one solution for each label by a
scalar on the right. Translation identifies every new fiber
with the same homogeneous kernel. No invertibility is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 18300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {p q m t W T Y Z H r s : PTm n}

theorem affine_scale (c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] add p m t (mul p m m t W Z) Y ≐ mul p m t t Z T) :
    let C := scalarMatrix p t c
    let X := mul p m t t Z C
    Γ ⊢[PRAAx] add p m t (mul p m m t W X) (mul p m t t Y C) ≐ mul p m t t X T := by
  let C := scalarMatrix p t c
  have u := le_trans Common.one_le_two hp
  exact ipra_chain [
    add_eq p m t (mul_assoc m m t t W Z C u).eqSymm (.eqRefl _),
    (add_mul m t t _ _ C u).eqSymm,
    mul_eq p m t t hz (.eqRefl C),
    mul_assoc m t t t Z T C u,
    mul_eq p m t t (.eqRefl Z) (scalarMatrix_slide_any c hp).eqSymm,
    (mul_assoc m t t t Z C T u).eqSymm]

theorem affine_count_multiple (c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (eq : Γ ⊢[PRAAx] affineHomCount p m t W T Y ≐ homCount p m t W T) :
    Γ ⊢[PRAAx] affineHomCount p m t W T (mul p m t t Y (scalarMatrix p t c)) ≐
      homCount p m t W T := by
  have u := le_trans Common.one_le_two hp
  have pos := le_congr (.eqRefl one) eq.eqSymm (homCount_positive _ _ _ _ u)
  exact affine_homCount u (affine_scale c hp (affineChoice_spec pos).andE₂)

theorem shearCounts_multiple (c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] constantShearCounts q p m t W T H) :
    Γ ⊢[PRAAx] constantShearCounts q p m t W T (H*c) := by
  unfold constantShearCounts
  ipra_enter [hi] with [hp] using [subst_size,subst_shearCount,subst_homCount]
  have eq := h.allOpen.wk.impE hi
  ipra_scope i sh Δ shifting [p,m,t,H,c]
  unfold shearCount shearTarget
  ipra_rw [scalarMatrix_mul H' c' hp,← mul_assoc m' t' t' t' _ _ _ (le_trans Common.one_le_two hp)]
    using [subst_affineHomCount,subst_mul]
  exact affine_count_multiple c' hp eq

theorem shearCounts_power (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] constantShearCounts q p m t W T (pw q r)) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] constantShearCounts q p m t W T (pw q s) := by
  have eq := (congrAp2 powF (eq_add_of_le hrs) (.eqRefl q)).eqTrans (pw_add q r (monus s r))
  ipra_rw [eq] using [subst_constantShearCounts]
  exact shearCounts_multiple _ hp h

#print axioms affine_scale
#print axioms affine_count_multiple
#print axioms shearCounts_multiple
#print axioms shearCounts_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
