import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerProduct
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Norm of a finite product in a monic quotient

Multiply the coded polynomial factors, reducing modulo the monic
polynomial after each step. Its determinant norm is the product of
the individual norms. No irreducibility or inverse data are needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_multiply_congr rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne embed_eq_iff embed_one embed_equal)
open RationalArithmetic (multiply)
open RationalMonicIteration (iterate subst_iterate)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalMonicConstant (constant subst_constant)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder product_remainder_shape subst_productRemainder)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m N x : PTm n} {f : PTm 2}

def arg (F m x : PTm n) := pairT F (pairT m x)
ipra_subst arg

def norms (f : PTm 2) : PTm 2 :=
  norm (fstT (var 1)) (inst2 f (var 0) (sndT (sndT (var 1)))) (fstT (sndT (var 1)))

theorem norms_at (f : PTm 2) (i F m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (norms f) i (arg F m x) ≐ norm F (inst2 f i x) m := by
  have h := snd_pair (Γ := Γ) F (pairT m x)
  have e := (congrSnd h).eqTrans (snd_pair m x)
  have t := (congrFst h).eqTrans (fst_pair m x)
  change Γ ⊢[PRAAx] Syn.subst ![i,arg F m x] (norms f) ≐ _
  ipra_congr (norm (var 0) (inst2 f (var 1) (var 2)) (var 3) : PTm 4)
    with [fst_pair F (pairT m x),.eqRefl i,e,t] using [subst_inst2,norms,arg,subst_norm]

private def first : PTm 1 := constant scalarOne (fstT (sndT (var 0)))

private def step (f : PTm 2) : PTm 3 :=
  productRemainder (fstT (var 2)) (var 1) (inst2 f (var 0) (sndT (sndT (var 2))))
    (fstT (sndT (var 2)))

def fold (f : PTm 2) (F m N x : PTm n) := ap2 (rec2 first (step f)) N (arg F m x)
ipra_subst fold

theorem start (f : PTm 2) (F m x : PTm n) :
    Γ ⊢[PRAAx] fold f F m zero x ≐ constant scalarOne m := by
  refine (rec2_zero first (step f) (arg F m x)).eqTrans ?_
  have t := (congrFst (snd_pair (Γ := Γ) F (pairT m x))).eqTrans (fst_pair m x)
  ipra_congr (constant scalarOne (var 0) : PTm 1)
    with [t] using [first,arg,subst_scalarOne,subst_constant]

theorem advance (f : PTm 2) (F m N x : PTm n) :
    Γ ⊢[PRAAx] fold f F m (succ N) x ≐ productRemainder F (fold f F m N x) (inst2 f N x) m := by
  refine (rec2_succ first (step f) N (arg F m x)).eqTrans ?_
  have h := snd_pair (Γ := Γ) F (pairT m x)
  have e := (congrSnd h).eqTrans (snd_pair m x)
  have t := (congrFst h).eqTrans (fst_pair m x)
  ipra_congr (productRemainder (var 0) (var 1) (inst2 f (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair F (pairT m x),.eqRefl (fold f F m N x),.eqRefl N,e,t]
    using [step,arg,fold,subst_productRemainder,subst_inst2]

theorem shape (f : PTm 2) (F m N x : PTm n) : Γ ⊢[PRAAx] rowShape (fold f F m N x) m zero := by
  ipra_cases (zero_or_succ N) as [hz,hs]
  · ipra_rw [hz,start f F m x] using [subst_rowShape,subst_fold]
    exact RationalMonicConstant.shape _ _
  · ipra_rw [hs,advance f F m (pred N) x] using [subst_rowShape,subst_fold]
    exact product_remainder_shape _ _ _ _

def shapes (f : PTm 2) (m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rowShape (inst2 f (var 0) (Syn.shift x)) (Syn.shift m) zero)
ipra_subst shapes [Syn.shift_subst,Syn.subst_shift,subst_rowShape,subst_inst2]

private theorem norm_start (f : PTm 2) (F m x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] rationalEq (norm F (fold f F m zero x) m) scalarOne := by
  ipra_rw [start f F m x] using [subst_norm,subst_rationalEq]
  refine rationalEq_trans (RationalMonicConstant.scalar _ _ _ hm hf) ?_
  apply (embed_eq_iff _ _).iffMp
  exact (RationalScalarPowerGaussianEmbedding.power_embedding _ _).eqTrans
    ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl m) embed_one).eqTrans
      ((GaussianRationalRoundedPower.qone_power m).eqTrans embed_one.eqSymm))

theorem norm_fold (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (rows : Γ ⊢[PRAAx] shapes f m N x) :
    Γ ⊢[PRAAx] rationalEq (norm F (fold f F m N x) m) (product (norms f) N (arg F m x)) := by
  ipra_induct_upto N (by trivial) using [subst_rationalEq,subst_norm,subst_fold,subst_product,subst_arg]
  · exact rationalEq_trans (norm_start _ _ _ _ hm hf) (rationalEq_of_eq (product_zero _ _).eqSymm)
  · ipra_step [ih,hi] with [hm,len,hf] using [subst_rationalEq,subst_norm,subst_fold,subst_product,
      subst_arg,subst_length,subst_rowShape]
    ipra_scope i sh Ξ
    have v := rows.allOpen.wk.wk.impE hi
    ipra_rw [advance f (sh F) (sh m) i (sh x),product_succ] using [subst_norm,subst_rationalEq]
    exact rationalEq_trans (norm_multiply_remainder _ _ _ _ hm len hf (shape _ _ _ _ _) v)
      (rationalEq_multiply_congr ih (rationalEq_of_eq (norms_at _ _ _ _ _).eqSymm))

def comparison (f : PTm 2) (F A m N x e : PTm n) :=
  productRemainder F A (iterate F (fold f F m N x) m scalarOne e) m

ipra_subst comparison [subst_productRemainder,subst_iterate,subst_fold,subst_scalarOne]

theorem norm_comparison {A : PTm n} (e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero) (rows : Γ ⊢[PRAAx] shapes f m N x) :
    Γ ⊢[PRAAx] rationalEq (norm F (comparison f F A m N x e) m)
      (multiply (norm F A m) (power (product (norms f) N (arg F m x)) e)) := by
  unfold comparison
  refine rationalEq_trans
    (norm_multiply_remainder _ _ _ _ hm len hf ha (RationalMonicIteration.shape _ _ _ _ _))
    (rationalEq_multiply_congr (rationalEq_of_eq (.eqRefl _)) ?_)
  have v := norm_fold hm len hf rows
  have r := RationalMonicPowerProduct.norm_power F (fold f F m N x) m e hm len hf (shape _ _ _ _ _)
  apply (embed_eq_iff _ _).iffMp
  exact r.eqTrans ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (embed_equal _ _ v)).eqTrans
    (power_embedding _ _).eqSymm)

#print axioms norms_at
#print axioms shape
#print axioms norm_fold
#print axioms norm_comparison

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
