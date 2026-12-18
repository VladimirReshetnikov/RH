import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueUnit
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedNormProducts

/-! # Cleared valuations in a common monic extension

A modular inverse for the final comparison supplies the local unit
condition. The intermediate factors do not have to be integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMonicConstant (constant)
open RationalMonicResidueUnit (modularInverseCertificate modular_inverse_certificate_sound)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (product_remainder_shape)
open RationalPrimeValuation (nonzero value subst_value congr_value)
open RationalProductValues (clearedValues product_unit)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A G H m N x y p d P h e : PTm n} {f : PTm 2} {b : ZB}

def valuations (f : PTm 2) (b : ZB) (p d P F m N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (ZT.ofNat (Syn.shift d)*b.val (var 0) (Syn.shift y))
      (ZT.ofNat (Syn.shift P)*value (Syn.shift p)
        (norm (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift m))))

ipra_subst valuations [Syn.shift_subst,Syn.subst_shift,ZT.subst_mul,ZT.subst_ofNat,
  ZB.subst_val,subst_value,subst_inst2,subst_norm]

theorem cleared (t : Γ ⊢[PRAAx] valuations f b p d P F m N x y) :
    Γ ⊢[PRAAx] clearedValues (norms f) b p d P N (arg F m x) y := by
  unfold clearedValues
  ipra_enter [hi] using [subst_arg]
  ipra_rw [norms_at] using [subst_value,ZT.subst_ofNat,ZT.subst_mul]
  exact t.allOpen.wk.impE hi

theorem of_comparison_unit (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (rows : Γ ⊢[PRAAx] shapes f m N x)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) (power G (d*h)))
    (unit : Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m N x e) m) ⋏
      ZT.eq (value p (norm F (comparison f F A m N x e) m)) (ZT.ofNat zero))
    (obs : Γ ⊢[PRAAx] valuations f b p d P F m N x y) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) := by
  have eq := rationalEq_trans (norm_comparison e hm len hf ha rows)
    (rationalEq_multiply_congr base (rationalEq_of_eq (.eqRefl _)))
  have r := congr_value _ _ _ hp unit.andE₁ (rationalEq_symm eq)
  exact product_unit hp hd hh he r.andE₁ (by ipra_lc ZT.toZ_eq r.andE₂ + ZT.toZ_eq unit.andE₂)
    (cleared obs)

theorem of_inverse (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (rows : Γ ⊢[PRAAx] shapes f m N x)
    (base : Γ ⊢[PRAAx] rationalEq (norm F A m) (power G (d*h)))
    (hi : Γ ⊢[PRAAx] rowShape H m zero)
    (check : Γ ⊢[PRAAx] modularInverseCertificate p F (comparison f F A m N x e) H m)
    (obs : Γ ⊢[PRAAx] valuations f b p d P F m N x y) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) :=
  of_comparison_unit hp hd hh he hm len hf ha rows base
    (modular_inverse_certificate_sound _ _ _ _ _ hp hm len hf (product_remainder_shape _ _ _ _) hi check) obs

theorem constant_of_inverse (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (he : Γ ⊢[PRAAx] le one e)
    (len : Γ ⊢[PRAAx] length F ≐ d*h)
    (hf : Γ ⊢[PRAAx] rowShape F (d*h) zero) (rows : Γ ⊢[PRAAx] shapes f (d*h) N x)
    (hi : Γ ⊢[PRAAx] rowShape H (d*h) zero)
    (check : Γ ⊢[PRAAx] modularInverseCertificate p F
      (comparison f F (constant G (d*h)) (d*h) N x e) H (d*h))
    (obs : Γ ⊢[PRAAx] valuations f b p d P F (d*h) N x y) :
    Γ ⊢[PRAAx] ZT.eq (-(ZT.ofNat (h*P)*value p G)) (ZT.ofNat e*b.sum N y) := by
  have hm := Common.one_le_mul _ _ hd hh
  exact of_inverse hp hd hh he hm len hf (RationalMonicConstant.shape _ _) rows
    (RationalMonicConstant.scalar _ _ _ hm hf) hi check obs

#print axioms of_comparison_unit
#print axioms of_inverse
#print axioms constant_of_inverse

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
