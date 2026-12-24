import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStoredIndex

/-! # Square congruences of adjusted and stored columns

Both digit rounding and interpolation move a column by a multiple
of the square of the accepted index. Adding the two corrections
gives a single integral witness, including when the index is one
and the intermediate digit column vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialPowerSelector (selector subst_selector square_dvd)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalDivision (rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integerBasis integer_add integer_neg)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (matEq subst_matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)
open RationalScaledKernel (scale_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m C t X : PTm n}

namespace RationalIntegralRepresentation

def adjustDelta (e m X t C : PTm n) :=
  scaleMat (natCode (quo (selector t C) (t*t))) (matSub e X m one) m one

ipra_subst adjustDelta [subst_scaleMat,subst_natCode,quo,subst_ap2,subst_selector,subst_matSub]

theorem adjust_shift (t : PTm n) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (hC : Γ ⊢[PRAAx] le two C) :
    let D := adjustDelta e m X t C
    Γ ⊢[PRAAx] integerRect D m one ⋏
      matEq (adjust e m X t C) (matAdd X (scaleMat (natCode (t*t)) D m one) m one) m one := by
  intro D
  refine .andI (integer_scale _ (integer_add ie (integer_neg ix))) ?_
  have split := factor_of_dvd (square_dvd t hC)
  exact matAdd_congr_matEq (matEq_refl X m one) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr split)) (matEq_refl (matSub e X m one) m one))
    (matEq_symm (scale_product (t*t) (quo (selector t C) (t*t)) (matSub e X m one) m one)))

#print axioms adjust_shift

end RationalIntegralRepresentation

namespace RationalBoundedInputs

open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good choose_of_one)
open LeanProofs.IPRA.Foundations.PositiveRadixPair (index_pack)
open RationalDigitColumns (column subst_column)
open RationalIntegralRepresentation (norm adjust subst_adjust adjustDelta subst_adjustDelta adjust_shift)
open RationalResidueColumn (code subst_code correction subst_correction)

def storeDelta (e m C t X : PTm n) :=
  matAdd (correction X m (t*t) (C*C))
    (adjustDelta e m (column m (C*C) (code X m (t*t) (C*C))) t C) m one

ipra_subst storeDelta [subst_matAdd,subst_correction,subst_adjustDelta,subst_column,subst_code]

private theorem element_read (e : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (cap : Γ ⊢[PRAAx] le t C) (acc : Γ ⊢[PRAAx] accepted E m C (store m C t X) ≐ t) :
    Γ ⊢[PRAAx] matEq (element E e m C (store m C t X))
      (adjust e m (column m (C*C) (code X m (t*t) (C*C))) t C) m one := by
  unfold element
  ipra_rw [acc,read_store m X ht cap] using [subst_adjust,subst_matEq]
  exact matEq_refl _ _ _

theorem store_shift (base : Γ ⊢[PRAAx] integerBasis E m)
    (ie : Γ ⊢[PRAAx] integerRect e m one) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (cap : Γ ⊢[PRAAx] le t C) (g : Γ ⊢[PRAAx] good t (norm E m X)) :
    let a := store m C t X
    let D := storeDelta e m C t X
    Γ ⊢[PRAAx] lt a (size m C) ⋏ (accepted E m C a ≐ t) ⋏ integerRect D m one ⋏
      matEq (element E e m C a) (matAdd X (scaleMat (natCode (t*t)) D m one) m one) m one := by
  intro a D
  have acc := accept_store base ix hm cap g
  have r := RationalResidueColumn.round ix (Common.one_le_mul t t g.andE₁ g.andE₁)
    (Common.mul_le_mul cap cap)
  have s := adjust_shift t ie (RationalDigitColumns.integer m (C*C) (code X m (t*t) (C*C))) hC
  refine .andI (store_lt m X g.andE₁ cap) (.andI acc (.andI (integer_add r.andE₂.andE₁ s.andE₁) ?_))
  exact ipra_chain matEq_trans [
    element_read e g.andE₁ cap acc, s.andE₂,
    matAdd_congr_matEq r.andE₂.andE₂ (matEq_refl _ m one),
    matAdd_assoc X _ _ m one,
    matAdd_congr_matEq (matEq_refl X m one) (matEq_symm (scaleMat_add (natCode (t*t)) _ _ m one))]

/-- Index one always decodes to the unit, regardless of the norm test. -/
theorem store_unit (E e m : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    let a := store m C one e
    Γ ⊢[PRAAx] lt a (size m C) ⋏ (accepted E m C a ≐ one) ⋏
      matEq (element E e m C a) e m one := by
  intro a
  have acc : Γ ⊢[PRAAx] accepted E m C a ≐ one :=
    choose_of_one _ (index_pack (code e m (one*one) (C*C)) (le_refl one) hC)
  refine .andI (store_lt m e (le_refl one) hC) (.andI acc ?_)
  let Y := input m C a
  have hit := (congrAp2 powF (.eqRefl (Products.fact C)) acc).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base _)
  have unscaled := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr hit))
    (matEq_refl (matSub e Y m one) m one)) (scaleMat_one _ _ _)
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_refl Y m one) unscaled, matAdd_comm _ _ m one,
    matAdd_sub_cancel e Y m one]

#print axioms store_shift
#print axioms store_unit

end RationalBoundedInputs
end LeanProofs.IPRA.Analysis
