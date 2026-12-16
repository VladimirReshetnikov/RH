import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorGram
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadGaussianFold
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! Clearing a common denominator in a Gaussian squared norm. The
integer numerator is the existing sum of the two channel energies. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul represents represents_congr represents_rescale qmul_represents)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianReciprocalHorner (numerator_unique)
open GaussianRootAlgebra (equal_of_values equal_re equal_refl re_scale re_one re_mul im_mul)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open SpreadProjectorGram (Projector parameter size)
open LeanProofs.IPRA.Analysis.SpreadRamifiedDifference (square square_at energy)
open LeanProofs.IPRA.Analysis.SpreadGaussianFold (sums)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (P : Projector) : ZB := ZB.ofNat (square P.re) + ZB.ofNat (square P.im)

theorem value (P : Projector) (i y : PTm n) :
    ZT.toZ Γ ((numerator P).val i y) =
      ZT.toZ Γ (P.re.val i y) * ZT.toZ Γ (P.re.val i y) +
      ZT.toZ Γ (P.im.val i y) * ZT.toZ Γ (P.im.val i y) := by
  change ZT.toZ Γ ((⟨addBody (square P.re) (square P.im),addBody zero zero⟩ : ZB).val i y) = _
  rw [ZB.toZ_val]
  simp only [inst2_addBody,square_at,Q.mk_add,map_add,
    show inst2 zero i y = zero by simp [inst2],Q.mk_zero,map_zero]
  simp only [zabs_sq]
  ring

theorem square_represents (P : Projector) (i y q D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] represents q (code (P.re.val i y) (P.im.val i y)) D) :
    Γ ⊢[PRAAx] represents (qmul q (point q))
      (code ((numerator P).val i y) ((0 : ZB).val i y)) (D*D) := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (qmul_represents _ _ _ _ _ _ hD hD h (point_represents _ _ _ hD h))
  have z : ZT.toZ Γ ((0 : ZB).val i y) = 0 := sub_self _
  apply equal_of_values <;>
    simp only [re_mul,im_mul,re_conjugate,im_conjugate,eval_re_code,eval_im_code,z,value] <;> ring

theorem read_size (P : Projector) (L N x D r : PTm n)
    (h : Γ ⊢[PRAAx] represents (naturalPoint r)
      (sums (numerator P) 0 (L*L) (parameter L N x) (parameter L N x)) (D*D)) :
    Γ ⊢[PRAAx] size P L N x ≐ D*D*r := by
  have e := equal_re (numerator_unique _ _ _ _ h
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul (D*D))
      (represents_rescale _ _ _ _ (natural_point_represents r))))
  simp only [sums,numerator,eval_re_code,ZB.toZ_sum_add,ZB.toZ_sum_ofNat,re_scale,re_one,mul_one] at e
  apply deriveNat
  simp only [size,energy,Q.mk_add,Q.mk_mul,map_add,map_mul]
  simpa only [Q.mk_mul,map_mul] using e

#print axioms square_represents
#print axioms read_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorEnergy
