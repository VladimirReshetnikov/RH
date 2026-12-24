import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetWidth

/-! # Transferring a lattice factorization through the integral adjugate

If AR = G, multiplying G on the right by the signed adjugate of R
gives A scaled by the absolute determinant of R. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight adj integral)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A R G d B : PTm n}

theorem transfer_adjugate (ir : Γ ⊢[PRAAx] integerRect R d d)
    (nz : Γ ⊢[PRAAx] le one (weight R d))
    (eq : Γ ⊢[PRAAx] matEq (matMul A R d d d) G d d) :
    Γ ⊢[PRAAx] matEq (matMul G (adj R d) d d d)
      (scaleMat (natCode (weight R d)) A d d) d d :=
  ipra_chain matEq_trans [
    matMul_congr_left (adj R d) d d d (matEq_symm eq),
    matMul_replace_right A d (RationalIntegralAdjugate.right ir nz),
    scaleMat_mul_left (natCode (weight R d)) A (identityMat d) d d d,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right A d d)]

theorem adjugate_bound (ir : Γ ⊢[PRAAx] integerRect R d d)
    (nz : Γ ⊢[PRAAx] le one (weight R d)) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (weight R d) B) :
    Γ ⊢[PRAAx] integerRect (adj R d) d d ⋏ le one (weight (adj R d) d) ⋏
      le (weight (adj R d) d) (pw B (pred d)) := by
  have w := adj_width ir nz hd
  exact .andI (integral ir nz) (.andI
    (le_congr (.eqRefl _) w.eqSymm (pw_one_le nz (pred d)))
    (le_congr w.eqSymm (.eqRefl _) (pw_le_pw (pred d) cap)))

#print axioms transfer_adjugate
#print axioms adjugate_bound

end LeanProofs.IPRA.Analysis.RationalCosetCode
