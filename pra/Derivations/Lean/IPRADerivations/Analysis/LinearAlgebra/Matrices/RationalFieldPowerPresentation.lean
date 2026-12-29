import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPower
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Synthetic

/-! # A proper power presentation over a field of rational matrices

Read a monic polynomial in ascending coefficient order. At every field
element its e-th power agrees with the characteristic determinant.
In prime dimension its degree must be one. The constant coefficient
then determines a single translate for the entire determinant grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open RationalBivariateGridCoefficients (subst_gridPoint)
open RationalBlockAlgebraDeterminant (blockAlgDet subst_blockAlgDet)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matAdd_comm matMul_zero_left)
open RationalCyclicAction (power subst_power power_of_matEq)
open RationalMatrixAlgebra
open RationalMatrixHorner (point subst_point point_zero point_step)
open RationalMatrixScaling (scaleMat_eq_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_id inRegAlg_neg inRegAlg_scale inRegAlg_add inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u A m h C d e i Z T : PTm n}

def fieldCoefficients (E u h C d : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶ inRegAlg (Syn.shift E) (Syn.shift u) (Syn.shift h)
    (entry (Syn.shift C) (var 0)))

def fieldPowerValues (E u A m h C d e : PTm n) :=
  Fm.all (inRegAlg (Syn.shift E) (Syn.shift u) (Syn.shift h) (var 0) ⟶
    matEq (blockAlgDet (fieldPencil (Syn.shift A) (var 0) (Syn.shift m) (Syn.shift h))
      (Syn.shift m) (Syn.shift h))
      (power (point (Syn.shift h) (succ (Syn.shift d)) (Syn.shift C) (var 0)
        (succ (Syn.shift d))) (Syn.shift h) (Syn.shift e)) (Syn.shift h) (Syn.shift h))

def fieldPowerPresentation (E u A m h C d e : PTm n) :=
  m ≐ e*d ⋏ le two e ⋏ fieldCoefficients E u h C d ⋏ matEq (entry C d) (identityMat h) h h ⋏
    fieldPowerValues E u A m h C d e

ipra_subst fieldCoefficients [subst_inRegAlg,subst_entry]
ipra_subst fieldPowerValues [subst_inRegAlg,subst_matEq,subst_blockAlgDet,
  subst_fieldPencil,subst_power,subst_point]
ipra_subst fieldPowerPresentation [subst_fieldCoefficients,subst_matEq,subst_entry,
  subst_identityMat,subst_fieldPowerValues]

theorem fieldCoefficients_at (hc : Γ ⊢[PRAAx] fieldCoefficients E u h C d)
    (hi : Γ ⊢[PRAAx] le i d) : Γ ⊢[PRAAx] inRegAlg E u h (entry C i) := by
  ipra_elim hc at i with [hi] using [fieldCoefficients,subst_inRegAlg,subst_entry]

theorem fieldPowerValues_at (vals : Γ ⊢[PRAAx] fieldPowerValues E u A m h C d e)
    (ht : Γ ⊢[PRAAx] inRegAlg E u h T) :
    Γ ⊢[PRAAx] matEq (blockAlgDet (fieldPencil A T m h) m h)
      (power (point h (succ d) C T (succ d)) h e) h h := by
  ipra_elim vals at T with [ht] using [fieldPowerValues,subst_inRegAlg,subst_matEq,
    subst_blockAlgDet,subst_fieldPencil,subst_power,subst_point]

theorem fieldPowerPresentation_linear (hm : Γ ⊢[PRAAx] prime m)
    (pres : Γ ⊢[PRAAx] fieldPowerPresentation E u A m h C d e) :
    Γ ⊢[PRAAx] fieldPowerPresentation E u A m h C one m := by
  have he := pres.andE₂.andE₁
  have ee := prime_eq_of_dvd hm he (dvd_of_multiple pres.andE₁)
  have hd : Γ ⊢[PRAAx] d ≐ one := Common.mul_cancel_eq (Common.pos_of_two_le he)
    (ipra_chain [← pres.andE₁,← ee,Common.mul_one_right' e])
  ipra_rw [hd,ee] at pres using [subst_fieldPowerPresentation]
  exact pres

theorem point_monic_linear (T : PTm n) (lead : Γ ⊢[PRAAx] matEq (entry C one) (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (point h two C T two) (matAdd T (entry C zero) h h) h h := by
  have top := entry_congr (Γ := Γ) (.eqRefl C) ((congrPred (monus_zero two)).eqTrans (pred_succ one))
  have low := entry_congr (Γ := Γ) (.eqRefl C)
    ((congrPred ((succ_monus_succ one zero).eqTrans (monus_zero one))).eqTrans (pred_succ zero))
  have first : Γ ⊢[PRAAx] matEq (point h two C T one) (identityMat h) h h := by
    have z := matEq_trans (matMul_congr_left T h h h (point_zero (Γ := Γ) h C T Common.one_le_two))
      (matMul_zero_left h h h T)
    exact ipra_chain matEq_trans [matEq_of_eq (point_step h C T zero Common.one_le_two),
      matAdd_congr_matEq (matEq_trans (matEq_of_eq top) lead) z,matAdd_zero_right _ _ _]
  exact ipra_chain matEq_trans [matEq_of_eq (point_step h C T one Common.one_le_two),
    matAdd_congr_matEq (matEq_of_eq low)
      (matEq_trans (matMul_congr_left T h h h first) (matMul_id_left T h h)),matAdd_comm _ _ _ _]

theorem pencilAt_mem (t : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z) :
    Γ ⊢[PRAAx] inRegAlg E u h (pencilAt Z h t) :=
  inRegAlg_add
    (inRegAlg_congr_matEq (matEq_trans (scaleMat_eq_mul_left t (identityMat h) h h)
      (matMul_id_right _ _ _)) (inRegAlg_scale t (inRegAlg_id E u h alg.andE₁)))
    (inRegAlg_neg hz)

theorem fieldPowerAt_linear (pres : Γ ⊢[PRAAx] fieldPowerPresentation E u A m h C one m)
    (ht : Γ ⊢[PRAAx] inRegAlg E u h T) :
    Γ ⊢[PRAAx] fieldPowerAt A (entry C zero) m h T := by
  ipra_obtain ⟨_,_,_,lead,vals⟩ := pres
  exact matEq_trans (fieldPowerValues_at vals ht) (power_of_matEq m (point_monic_linear T lead))

theorem fieldPowerPresentation_grid (hm : Γ ⊢[PRAAx] prime m)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (pres : Γ ⊢[PRAAx] fieldPowerPresentation E u A m h C d e) :
    Γ ⊢[PRAAx] inRegAlg E u h (entry C zero) ⋏ fieldPowerGrid A (entry C zero) m h := by
  have lin := fieldPowerPresentation_linear hm pres
  have hz := fieldCoefficients_at lin.andE₂.andE₂.andE₁ (zero_le _)
  refine .andI hz ?_
  unfold fieldPowerGrid
  ipra_enter [_hi] with [alg,lin,hz] using [subst_isCommRatAlg,subst_fieldPowerPresentation,
    subst_inRegAlg,subst_entry,subst_fieldPowerAt,subst_pencilAt,subst_gridPoint]
  exact fieldPowerAt_linear lin (pencilAt_mem _ alg hz)

#print axioms fieldCoefficients_at
#print axioms fieldPowerValues_at
#print axioms fieldPowerPresentation_linear
#print axioms point_monic_linear
#print axioms pencilAt_mem
#print axioms fieldPowerAt_linear
#print axioms fieldPowerPresentation_grid

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
