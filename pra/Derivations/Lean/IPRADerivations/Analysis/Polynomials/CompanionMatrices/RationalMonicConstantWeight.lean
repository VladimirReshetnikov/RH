import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicKernel
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalCoefficientValuation

/-! # Weights on constant elements of a monic quotient

The quotient of a constant by one may use a different list code from
the original constant. A valuation bound on the scalar still gives the
coefficient test on the computed quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.Analysis.RationalMonicConstant

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArithmetic (select_one select_zero)
open RationalGaussianEmbedding (embed_eq_iff embed_congr embed_zero scalarOne)
open RationalMatrixAlgebra (integral_zero integral_one integral_congr)
open RationalMonicKernel (zeroAt at_cell)
open RationalMonicQuotient (quotient weighted_unit)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_ratio value_power congr_value ratio)
open RationalPrimeValuationOrder (not_nonzero_of_rationalEq_zero value_one)
open RationalWeightedLocal (fits coefficients_iff_exponent weighted_iff_floor subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q m F b : PTm n} {z : ZT n}

theorem live (hm : Γ ⊢[PRAAx] le one m) (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] neg (zeroAt (constant q m) m) := by
  have hi := Common.pred_lt (Common.pos_of_one_le hm)
  have hit := (succ_eq_add_one _).eqSymm.eqTrans (Common.pos_of_one_le hm).eqSymm
  have e := (lookup q m (pred m) hi).eqTrans (select_one _ _ _ (eqb_of_eq hit))
  refine .impI (not_nonzero_of_rationalEq_zero ?_ hq.wk)
  exact (embed_eq_iff _ _).iffMp ((embed_congr e.wk.eqSymm).eqTrans
    ((at_cell _ _ _ Prf.hyp0 hi.wk).eqTrans embed_zero.eqSymm))

theorem weighted (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] RationalWeightedLocal.weighted p b q) :
    Γ ⊢[PRAAx] RationalWeightedCompanion.rows p b (constant q m) m := by
  unfold RationalWeightedCompanion.rows
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_constant,subst_weighted,subst_cell]
  ipra_scope i sh Δ shifting [q,m,p,b]
  have e := lookup q' m' i hi
  ipra_by_cases hit : i+one ≐ m' with *
  · exact RationalWeightedLocal.congr _ (.eqRefl _) (e.eqTrans (select_one _ _ _ (eqb_of_eq hit))) h
  · exact RationalWeightedLocal.congr _ (.eqRefl _) (e.eqTrans (select_zero _ _ _ (eqb_of_ne hit)))
      (RationalWeightedLocal.empty _ _ hp)

theorem unit_integral (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] RationalIntegralCompanion.rows p (constant scalarOne m) m := by
  unfold RationalIntegralCompanion.rows
  ipra_enter [hi] with [hp] using [subst_prime,subst_constant,subst_cell,
    RationalDeterminantPrimeIntegral.subst_integral]
  ipra_scope i sh Δ shifting [m,p]
  have e := lookup scalarOne m' i hi
  ipra_by_cases hit : i+one ≐ m' with *
  · exact integral_congr (.eqRefl _) (e.eqTrans (select_one _ _ _ (eqb_of_eq hit))).eqSymm (integral_one _ hp)
  · exact integral_congr (.eqRefl _) (e.eqTrans (select_zero _ _ _ (eqb_of_ne hit))).eqSymm (integral_zero _ hp)

theorem unit_norm (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] nonzero (norm F (constant scalarOne m) m) ⋏
      ZT.eq (value p (norm F (constant scalarOne m) m)) (ZT.ofNat zero) := by
  have base := value_one p hp
  have pow := value_power p scalarOne m hp base.andE₁
  have h := congr_value p _ _ hp pow.andE₁ (scalar F m scalarOne hm hf)
  refine .andI h.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq h.andE₂,ZT.toZ_eq pow.andE₂,ZT.toZ_mul,ZT.toZ_eq base.andE₂]
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

theorem fits_quotient (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (f : Γ ⊢[PRAAx] RationalIntegralCompanion.rows p F m)
    (price : Γ ⊢[PRAAx] zle (-value p q) z) :
    Γ ⊢[PRAAx] fits p (quotient F (constant q m) (constant scalarOne m) m) m z := by
  have h := unit_norm hp hm hf
  have hb : Γ ⊢[PRAAx] nonzero (ratio p z.pos z.neg) ⋏ ZT.eq (value p (ratio p z.pos z.neg)) z :=
    value_ratio _ _ _ hp
  apply (coefficients_iff_exponent _ _ hp hb).iffMp
  refine weighted_unit hp hm hf (shape q m) (shape scalarOne m) f (unit_integral m hp)
    h.andE₁ h.andE₂ (weighted m hp ?_)
  apply (weighted_iff_floor q hp hb.andE₁).iffMpr
  ipra_enter [nz] with [price,hb]
  refine RationalPrimeValuationOrder.zle_congr (ZT.derive ?_) (ZT.derive ?_)
    (RationalPrimeValuationOrder.zle_neg price)
  · rw [ZT.toZ_neg,ZT.toZ_neg,ZT.toZ_eq hb.andE₂]
  · rw [ZT.toZ_neg,ZT.toZ_neg]
    exact neg_neg _

#print axioms live
#print axioms weighted
#print axioms unit_integral
#print axioms unit_norm
#print axioms fits_quotient

end LeanProofs.IPRA.Analysis.RationalMonicConstant
