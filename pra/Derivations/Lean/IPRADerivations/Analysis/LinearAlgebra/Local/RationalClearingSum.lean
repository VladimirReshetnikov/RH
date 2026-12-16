import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry

/-! # Combining local clearing allowances

Use separate column clearings on two lists with the same row count.
Their block diagonal matrix clears the concatenation. This bounds the
optimal cost even when the images overlap or have dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalBlockMatrices (hcatMat blockDiagMat integralRect_blockDiagMat
  determinant_blockDiag integralRect_hcatMat)
open RationalLocalLattice (matMul_hcat_blockDiag matMul_hcat_right)
open RationalPrimeValuation (value_multiply congr_value ratio)
open RationalLocalOptimalCarry (optCarryCost clearCost_congr_matEq)
open RationalLocalInversion (scaleMat_eq_mul_left scalarMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clearCost_hcat (p A B m u v : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (clearCost p (hcatMat A B m u v) m (u+v))
      (clearCost p A m u + clearCost p B m v) := by
  let U := colClearMat p A m u
  let V := colClearMat p B m v
  let D := blockDiagMat U V u v
  let W := hcatMat A B m u v
  have left := colClearMat_det_val p A m u hp
  have right := colClearMat_det_val p B m v hp
  have prod := value_multiply p _ _ hp left.andE₁ right.andE₁
  have det := congr_value p _ _ hp prod.andE₁ (determinant_blockDiag U V u v)
  have int := integralRect_blockDiagMat p U V u v hp
    (colClearMat_integral p A m u hp) (colClearMat_integral p B m v hp)
  have cleared := integralRect_congr_matEq p _ _ m (u+v) hp (wellFormedRect_matMul W D m (u+v) (u+v))
    (matMul_hcat_blockDiag A B U V m u v)
    (integralRect_hcatMat p _ _ m u v (colClearMat_clears p A m u hp) (colClearMat_clears p B m v hp))
  have opt := colClearMat_optimal p W D m (u+v) hp int det.andE₁ cleared
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p W m (u+v)))
      (ZT.ofNat (clearCost p A m u + clearCost p B m v)) := by
    ipra_zle zsl opt with -ZT.toZ_eq det.andE₂ - ZT.toZ_eq prod.andE₂ -
      ZT.toZ_eq left.andE₂ - ZT.toZ_eq right.andE₂
  exact le_congr (add_zero _) (add_zero _) bound

theorem image_clearCost_hcat (p T A B L m u v : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (clearCost p (matMul T (hcatMat A B m u v) L m (u+v)) L (u+v))
      (clearCost p (matMul T A L m u) L u + clearCost p (matMul T B L m v) L v) :=
  le_congr (clearCost_congr_matEq p _ _ L (u+v) hp (matMul_hcat_right T A B L m u v)).eqSymm
    (.eqRefl _) (clearCost_hcat p _ _ L u v hp)

theorem carryCost_hcat (p A B m u v : PTm n) (b : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (optCarryCost p (hcatMat A B m u v) m (u+v) b)
      (optCarryCost p A m u b + optCarryCost p B m v b) := by
  let s := ratio p b.neg b.pos
  have eq (X k : PTm n) := clearCost_congr_matEq p _ _ m k hp (scaleMat_eq_mul_left s X m k)
  exact le_congr (eq _ _).eqSymm (congrAdd (eq A u).eqSymm (eq B v).eqSymm)
    (image_clearCost_hcat p (scalarMat s m) A B m m u v hp)

#print axioms clearCost_hcat
#print axioms image_clearCost_hcat
#print axioms carryCost_hcat

end LeanProofs.IPRA.Analysis.RationalLocalClearing
