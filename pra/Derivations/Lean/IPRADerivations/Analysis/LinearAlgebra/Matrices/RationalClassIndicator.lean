import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficientBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # A coefficient sum over one label

A column of the label incidence matrix selects the summands of a
regular kernel with that label. The order of the group is a common
factor and can be applied to the rational sum before embedding it. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open GaussianRationalHorner (qzero subst_qzero)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply select subst_select select_one select_zero)
open RationalDivision (multiply_one_right multiply_recode_right multiply_zero_right)
open RationalGaussianEmbedding (embed embed_congr embed_zero scalarZero scalarOne
  subst_embed subst_scalarZero subst_scalarOne)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalPermutationSum (atIndex atIndex_at)
open RationalSignedInteger (natCode subst_natCode)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classIndicator : PTm 3 :=
  select (eqb (var 0) (var 1)) scalarZero scalarOne

theorem classIndicator_at (i a y : PTm n) : Γ ⊢[PRAAx]
    inst3 classIndicator i a y ≐ select (eqb i a) scalarZero scalarOne := by
  ipra_eval! [classIndicator,subst_select,subst_eqb,subst_scalarZero,subst_scalarOne]

theorem label_indicator_at (F : PTm 2) (u : PTm n) {i a N d : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (ha : Γ ⊢[PRAAx] lt a d) :
    Γ ⊢[PRAAx] cell (labelTable F classIndicator N d u zero) i a ≐
      select (eqb (inst2 F i u) a) scalarZero scalarOne :=
  (label_table_at F classIndicator u zero hi ha).eqTrans (classIndicator_at _ _ _)

def coefficientMask (c F : PTm 2) (N w a : PTm 1) : PTm 2 :=
  select (eqb F (inst1 a (var 1))) qzero
    (embed (scaledCoefficient c (inst1 N (var 1)) (var 0) (inst1 w (var 1))))

private theorem indicator_product (i a A b : PTm n) :
    Γ ⊢[PRAAx] select (eqb i a) qzero (embed (multiply A b)) ≐
      embed (multiply A (multiply b (inst3 classIndicator i a zero))) := by
  ipra_cases eq_or_ne i a as [hit,miss]
  · have atOne := (classIndicator_at i a zero).eqTrans (select_one _ _ _ (eqb_of_eq hit))
    have e := (multiply_congr (.eqRefl b) atOne).eqTrans (multiply_one_right b)
    exact (select_one _ _ _ (eqb_of_eq hit)).eqTrans
      (embed_congr ((multiply_congr (.eqRefl A) e).eqTrans (multiply_recode_right A b))).eqSymm
  · have atZero := (classIndicator_at i a zero).eqTrans (select_zero _ _ _ (eqb_of_ne miss))
    have e := (multiply_congr (.eqRefl b) atZero).eqTrans (multiply_zero_right b)
    exact (select_zero _ _ _ (eqb_of_ne miss)).eqTrans
      ((embed_congr ((multiply_congr (.eqRefl A) e).eqTrans (multiply_zero_right A))).eqTrans
        embed_zero).eqSymm

private theorem coefficientMask_at (c F : PTm 2) (N w a : PTm 1) (t u : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientMask c F N w a) t u ≐
      inst2 (embedBody (scaledBody (atIndex (kernelWeight c classIndicator) F))) t
        (pairT (natCode (inst1 N u)) (pairT u (pairT (inst1 w u) (pairT (inst1 a u) zero)))) := by
  let R := atIndex (kernelWeight c classIndicator) F
  let v := pairT u (pairT (inst1 w u) (pairT (inst1 a u) zero))
  let A := natCode (inst1 N u)
  have mask : inst2 (coefficientMask c F N w a) t u =
      select (eqb (inst2 F t u) (inst1 a u)) qzero
        (embed (multiply A (inst2 c t (inst1 w u)))) := by
    simp only [coefficientMask,inst2,subst_select,subst_eqb,subst_inst1,subst_qzero,
      subst_embed,subst_scaledCoefficient,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  have scalar : inst2 (embedBody (scaledBody R)) t (pairT A v) =
      embed (inst2 (scaledBody R) t (pairT A v)) := by
    simp only [embedBody,inst2,subst_embed]
  have term := (atIndex_at (Γ := Γ) (kernelWeight c classIndicator) F t u
    (pairT (inst1 w u) (pairT (inst1 a u) zero))).eqTrans
      (kernel_weight_at c classIndicator t (inst2 F t u) (inst1 w u) (inst1 a u) zero)
  rw [mask,scalar]
  exact (indicator_product _ _ _ _).eqTrans
    (embed_congr ((scaled_term R t A v).eqTrans (multiply_congr (.eqRefl A) term))).eqSymm

theorem coefficientMask_sum (c F : PTm 2) (N w a : PTm 1) (u : PTm n) :
    Γ ⊢[PRAAx] sum (coefficientMask c F N w a) (inst1 N u) u ≐
      embed (multiply (natCode (inst1 N u))
        (RationalFiniteSum.sum (atIndex (kernelWeight c classIndicator) F) (inst1 N u)
          (pairT u (pairT (inst1 w u) (pairT (inst1 a u) zero))))) := by
  let R := atIndex (kernelWeight c classIndicator) F
  let v := pairT u (pairT (inst1 w u) (pairT (inst1 a u) zero))
  let A := natCode (inst1 N u)
  refine Prf.eqTrans ?_ (embed_congr (sum_homogeneous R (inst1 N u) A v))
  refine Prf.eqTrans ?_ (embed_sum (scaledBody R) (inst1 N u) (pairT A v)).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded (coefficientMask c F N w a)
    (embedBody (scaledBody R)) (inst1 N u) u (pairT A v) ?_
  unfold termsEqual
  ipra_enter [_ht] using [A,v,subst_inst1,subst_inst2,subst_pairT,subst_natCode]
  exact coefficientMask_at c F N w a _ _

#print axioms classIndicator_at
#print axioms label_indicator_at
#print axioms coefficientMask_sum

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
