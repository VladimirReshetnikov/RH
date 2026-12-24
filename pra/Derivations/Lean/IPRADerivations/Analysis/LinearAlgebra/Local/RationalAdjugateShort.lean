import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetWidth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds

/-! # A short multiple of the adjugate

Given a nonsingular integral matrix X of absolute determinant h,
produce integral columns V and Z with Z nonzero, XV = h Z and
height(V)^d ≤ h^(d−1). -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight adj)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open RationalColumnHeight (height le_of_entries)
open RationalCosetCode (width adj_width)
open RationalLocalInversion (scaleMat_one)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq)
open RationalShortMultiple (vector coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d X Y Z V K m : PTm n}

theorem short_adjugate (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X d)) (hd : Γ ⊢[PRAAx] le one d) :
    let U := adj X d
    let w := width X d
    let V := vector U d w
    let Z := coefficient U d w
    Γ ⊢[PRAAx] integerRect V d one ⋏ integerRect Z d one ⋏ neg (vecZero Z d) ⋏
      le (pw (height V d) d) w ⋏
      matEq (matMul X V d d one) (scaleMat (natCode (weight X d)) Z d one) d one := by
  intro U w V Z
  have hw : Γ ⊢[PRAAx] le one w := pw_one_le nz (pred d)
  have sol := RationalShortMultiple.solution (RationalIntegralAdjugate.integral ix nz)
    hd hw (le_refl one) ((adj_width ix nz hd).eqTrans (Common.mul_one_right w).eqSymm)
    (coprime_one w)
  ipra_rcases sol as ⟨iv,live,small,root,iz,rel⟩
  have eq := matEq_trans rel (scaleMat_one V d one)
  have z : Γ ⊢[PRAAx] neg (vecZero Z d) :=
    .impI (.impE live.wk (vecZero_congr_matEq eq.wk (image_zero U d Prf.hyp0)))
  have cap := le_trans (pw_le_pw d (le_of_entries iv small)) root
  exact .andI iv (.andI iz (.andI z (.andI cap
    (matEq_trans (matMul_congr_right X d d one (matEq_symm eq)) (image_adjugate Z ix nz)))))

#print axioms short_adjugate

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
