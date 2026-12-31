import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFillUnitColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularProductColumns

/-! # Integral change of frame from prescribed columns

Only the local reference g needs to be invertible. The new regular
operator Y can be tested for local membership before proving it has
full rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_ratInv)
open RationalGrid (fillUnits subst_fillUnits fillUnits_regular fillUnits_column)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixAlgebra
open RationalMatrixValuation (integralUnitImages integral_product_of_unit_images)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol isRatAlg subst_isRatAlg isCommRatAlg
  basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
variable {p T E a C U h x g Y : PTm n}

def integralFillImages (F : PTm 2) (p T U h x : PTm n) :=
  let s := fun r : PTm n => Syn.shift r
  let m := s U * s h
  Fm.all (lt (var 0) (s U) ⟶ integralRect (s p)
    (matMul (s T) (inst2 F (var 0) (s x)) m m one) m one)

ipra_subst integralFillImages [subst_integralRect,subst_matMul,subst_inst2]

theorem fillUnits_integral_images (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (cols : Γ ⊢[PRAAx] integralFillImages F p T U h x) :
    Γ ⊢[PRAAx] integralUnitImages p T (fillUnits F E U h x) U U U h := by
  unfold integralUnitImages
  ipra_enter [hj] with [hp,alg,hh,unit] using [subst_prime,subst_isRatAlg,subst_matEq,
    subst_integralRect,subst_matMul,subst_stdCol,subst_fillUnits]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right _ _ _ _ (fillUnits_column F (Syn.shift x) alg hh unit hj))
    (cols.allOpen.wk.impE hj)

theorem integral_frame_of_unit_images (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (hg : Γ ⊢[PRAAx] regularGL E a U h g) (reg : Γ ⊢[PRAAx] isBlockAlgMat E a U U h Y)
    (cols : Γ ⊢[PRAAx] integralUnitImages p (ratInv g (U*h)) Y U U U h) :
    Γ ⊢[PRAAx] integralRect p (frame g Y (U*h)) (U*h) (U*h) :=
  integral_product_of_unit_images hp alg.andE₁ basis hh unit
    (isBlockAlgMat_ratInv alg hg.andE₁ hg.andE₂) reg cols

theorem localFrame_of_fillUnits (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (hg : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h g)
    (cols : Γ ⊢[PRAAx] integralFillImages F p (ratInv g (U*h)) U h x) :
    Γ ⊢[PRAAx] localFrame E a (basisTraceGram E C h) p g (fillUnits F E U h x) U h := by
  unfold traceBasis at b
  ipra_rcases b as ⟨hh,star,basis,_,unit,_⟩
  have alg := star.andE₁
  exact .andI hg (integral_frame_of_unit_images hp alg basis hh unit hg.andE₁
    (fillUnits_regular F U x alg.andE₁) (fillUnits_integral_images hp alg.andE₁ hh unit cols))

#print axioms subst_integralFillImages
#print axioms fillUnits_integral_images
#print axioms integral_frame_of_unit_images
#print axioms localFrame_of_fillUnits

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
