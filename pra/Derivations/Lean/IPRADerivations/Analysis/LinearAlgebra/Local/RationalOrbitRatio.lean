import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientInterchange

/-! # Clearing the ratio of integral elements with equal cyclic products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct
open RationalDivision (rationalEq_refl)
open RationalGaugeMinimum (image_adjugate)
open RationalIntegralAdjugate (integral)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul regRep_congr_matEq)
open RationalAlgebraQuotient (view)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e d K S n C D : PTm k}

def ratioNumerator (E e d C D : PTm k) :=
  algMul E d C (unitInverse E e d D)

ipra_subst ratioNumerator [subst_algMul,subst_unitInverse]

theorem ratio_clear (ord : Γ ⊢[PRAAx] orderData E e d K)
    (ic : Γ ⊢[PRAAx] integerRect C d one) (id : Γ ⊢[PRAAx] integerRect D d one)
    (pos : Γ ⊢[PRAAx] le one (norm E d D)) :
    let T := ratioNumerator E e d C D
    Γ ⊢[PRAAx] integerRect T d one ⋏
      matEq (algMul E d D T) (scaleMat (natCode (norm E d D)) C d one) d one := by
  have ir := integer_regular ord.andE₂.andE₁ id
  have iz := integer_mul (integral ir pos) ord.andE₂.andE₂.andE₁
  dsimp only [ratioNumerator]
  refine .andI (integer_product ord.andE₂.andE₁ ic iz) ?_
  have comm := ord.andE₁.andE₁
  have h : Γ ⊢[PRAAx] matEq (algMul E d D (unitInverse E e d D))
      (scaleMat (natCode (norm E d D)) e d one) d one := image_adjugate e ir pos
  ipra_alg_expr comm with [h]
  linear_combination view comm C * h

theorem orbit_ratio (ord : Γ ⊢[PRAAx] orderData E e d K)
    (act : Γ ⊢[PRAAx] respects E S d)
    (unit : Γ ⊢[PRAAx] matEq (matMul S e d d one) e d one)
    (id : Γ ⊢[PRAAx] integerRect D d one) (pos : Γ ⊢[PRAAx] le one (norm E d D))
    (eq : Γ ⊢[PRAAx] matEq (orbitProduct E e S d C n) (orbitProduct E e S d D n) d one) :
    Γ ⊢[PRAAx] matEq (orbitProduct E e S d (ratioNumerator E e d C D) n)
      (scaleMat (natCode (pw (norm E d D) n)) e d one) d one := by
  let W := unitInverse E e d D
  have comm := ord.andE₁.andE₁
  have h : Γ ⊢[PRAAx] matEq (algMul E d D W) (scaleMat (natCode (norm E d D)) e d one)
      d one := image_adjugate e (integer_regular ord.andE₂.andE₁ id) pos
  exact ipra_chain matEq_trans [
    matEq_symm (orbitProduct_mul n C W comm act),
    matMul_congr_left (orbitProduct E e S d W n) d d one (regRep_congr_matEq (E := E) eq),
    orbitProduct_link n comm act h,
    scaleMat_congr_matEq (rationalEq_refl _) (orbitProduct_unit n comm.andE₁ unit)]

#print axioms subst_ratioNumerator

#print axioms ratio_clear
#print axioms orbit_ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
