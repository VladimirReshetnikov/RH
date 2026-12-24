import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderIdeal

/-! # A transported ideal is stable under the new lattice at scale C

Use the j-th basis action on B to supply integral coordinates
for multiplication by column j of G on the image G B. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalLatticeBox (integer_column)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat regRep_stdCol)
open RationalMatrixScaling (scaleMat_mul_right)
open RationalCosetCode (latticeMem subst_latticeMem subst_columnsIn transport_columns)
open RationalIntegralBlocks (integer_mul integer_regular)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U B m j k : PTm n}

theorem over_generator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one))
    (b : Γ ⊢[PRAAx] fullIdeal (overTable E (stage E A d C d) d C) B d)
    (hj : Γ ⊢[PRAAx] lt j d) :
    let G := stage E A d C d
    Γ ⊢[PRAAx] stabilizes E (matMul G B d d d) d (colOfMat G j d) C := by
  intro G
  have f := stage_full ord a hc (le_refl d)
  have g := over_ideal ord a hc unit b
  have p := dilation_full ord g hc
  have act := action_data (stabilizer_order ord a hc unit) b (integer_standard hj)
  have h := (over_action ord f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc unit) hj).andE₂
  have iy := integer_mul (integer_regular ord.andE₂.andE₁ (integer_column f.andE₁ hj)) g.andE₁
  exact transport_columns p.andE₁ p.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iy act.andE₁
    (scaleMat_mul_right (natCode C) G B d d d) h
    (matEq_trans act.andE₂ (matMul_congr_left B d d d (regRep_stdCol _ d j hj)))

#print axioms over_generator

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
