import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPolynomialFibre
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalHorner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalScaling
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum

/-! # Constant shear counts for a polynomial fibre

On the invariant summand the polynomial acts by H, and on the quotient
it vanishes. Taking the divided difference with off-diagonal entry −X
therefore solves WZ + HX = ZT, without dividing by H. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 25700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat integralRect_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixHorner (scalarHorner coefficientsIntegral scalarHorner_integral
  scalarHorner_intertwinesAt integralRect_scalarMat)
open RationalMatrixScaling (scalarMat scaleMat_eq_mul_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalMatrixValuation
open RationalPrimeDivisibility (nat_integral)
open RationalSignedInteger (natCode)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p P a m b r B C D U W T H k d y K : PTm n}

/-- The left scalar case of the affine Sylvester count. -/
theorem scalar_affine_count_left (X : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P r r))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ scalarMatrix P b H)
    (hz : Γ ⊢[PRAAx] horner F P r T y k ≐ zero) :
    Γ ⊢[PRAAx] affineHomCount P b r W T (mul P b r r X (scalarMatrix P r H)) ≐
      homCount P b r W T := by
  have l := le_trans Common.one_le_two hp
  let Y := sub P b r zero X
  let Z := divided F P b r W Y T y k
  have hy := sub_lt b r zero X l
  have vanish := (mul_eq P b r r (.eqRefl Y) hz).eqTrans (mul_zero _ _ _ _ l)
  have slide := (mul_eq P b b r hw (.eqRefl Y)).eqTrans (scalarMatrix_slide H hp hy)
  have e : Γ ⊢[PRAAx] mul P b b r W Z ≐
      add P b r (mul P b r r Y (scalarMatrix P r H)) (mul P b r r Z T) :=
    ipra_chain [← add_zero l (mul_lt _ _ _ _ _ l),add_eq _ _ _ (.eqRefl _) vanish.eqSymm,
      divided_commute F W y k hp hy ht,add_eq _ _ _ slide (.eqRefl _)]
  have cancel := (add_mul b r r X Y (scalarMatrix P r H) l).eqSymm.eqTrans
    ((mul_eq P b r r (add_sub_left X l (zero_lt b r l)) (.eqRefl _)).eqTrans
      (zero_mul_matrix _ _ _ _ l))
  refine affine_homCount (Z := Z) l ?_
  exact ipra_chain [add_comm _ _ _ _ l,add_eq _ _ _ (.eqRefl _) e,← add_assoc _ _ _ _ _ l,
    add_eq _ _ _ cancel (.eqRefl _),add_comm _ _ _ _ l,add_zero l (mul_lt _ _ _ _ _ l)]

theorem constantShearCounts_of_horner_left (q : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (size P r r))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ scalarMatrix P b H)
    (hz : Γ ⊢[PRAAx] horner F P r T y k ≐ zero) :
    Γ ⊢[PRAAx] constantShearCounts q P b r W T H := by
  unfold constantShearCounts
  ipra_enter [_hr] with [hp,ht,hw,hz] using [subst_size,subst_shearCount,subst_homCount,
    subst_horner,subst_scalarMatrix]
  exact scalar_affine_count_left _ hp ht hw hz

theorem constantShearCounts_of_scalarHorner (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (iw : Γ ⊢[PRAAx] integralRect p W b b) (it : Γ ⊢[PRAAx] integralRect p T r r)
    (hw : Γ ⊢[PRAAx] modAt p k (scalarHorner F W b d y (succ d)) (scalarMat (natCode H) b) b b)
    (hz : Γ ⊢[PRAAx] bound p (scalarHorner F T r d y (succ d)) r r (ZT.ofNat k)) :
    Γ ⊢[PRAAx] constantShearCounts p (pw p k) b r (localPack p k b b W) (localPack p k r r T) H := by
  have hi := le_refl (Γ := Γ) (succ d)
  have w := localPack_eq_of_modAt hp (scalarHorner_integral F (succ d) hp iw hf)
    (integralRect_scalarMat b hp (nat_integral p H hp)) hw
  have z : Γ ⊢[PRAAx] modAt p k (scalarHorner F T r d y (succ d)) (zeroMat r r) r r :=
    of_equal hp (matSub_zero_right _ _ _) hz
  have t := localPack_eq_of_modAt hp (scalarHorner_integral F (succ d) hp it hf)
    (integralRect_zeroMat p r r hp) z
  exact constantShearCounts_of_horner_left p (le_trans hp.andE₁ (le_base_pw hk))
    (localPack_lt k r r T hp)
    ((localPack_horner F hp hk iw hf hi).eqSymm.eqTrans (w.eqTrans (localPack_natScalar b H hp hk)))
    ((localPack_horner F hp hk it hf hi).eqSymm.eqTrans (t.eqTrans (localPack_zero k r r hp)))

theorem polynomialFibre.counts (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U W T d y K) :
    Γ ⊢[PRAAx] constantShearCounts p (pw p (a+one)) b r W T (pw p a) := by
  ipra_obtain ⟨f,ik,low,w,t⟩ := h
  have frame := f.andE₁
  dsimp only [plane] at frame
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,_,_,part,ab,ua⟩ := frame
  have iw := compress_integral hp ic ib ik
  have it := compress_integral hp iu id ik
  have hk := le_add_left (Γ := Γ) (a+one) a
  have hn := le_trans hk (le_add_left _ a)
  have hi := le_refl (Γ := Γ) (succ d)
  have kb := lowerAt hk (stable_columns hp id part low)
  have uk := lowerAt hk (stable_rows hp ic part low)
  unfold packedBlock at w t
  ipra_rw [← w,← t] using [subst_constantShearCounts]
  refine constantShearCounts_of_scalarHorner hp (le_add_left one a) hf iw it ?_ ?_
  · have e := scalarHorner_intertwinesAt F hp ik iw hf hi kb
    have c := leftAt hp ic (transAt hp (symmAt hp e) (lowerAt hn ab))
    exact congrAt hp c (matEq_symm (matMul_inverse_pair_left _ b cb))
      (matEq_trans (matMul_congr_right _ _ _ _ (scaleMat_eq_mul_right _ _ _ _))
        (matMul_inverse_pair_left _ b cb))
  · have e := scalarHorner_intertwinesAt F hp it ik hf hi (symmAt hp uk)
    have z := from_difference hp e (bound_lower_nat hn ua)
    exact of_equal hp (matEq_symm (matMul_inverse_pair_right _ r ud)) (integral_right hp z id)

#print axioms scalar_affine_count_left
#print axioms constantShearCounts_of_horner_left
#print axioms constantShearCounts_of_scalarHorner
#print axioms polynomialFibre.counts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
