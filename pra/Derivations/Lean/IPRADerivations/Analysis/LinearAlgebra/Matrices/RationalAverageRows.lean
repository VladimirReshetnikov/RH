import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalApproximateConvolution

/-! # Aggregating rowwise errors in a sampled norm inequality

A separate rational allowance can be assigned to each row. Only
their sum occurs in the resulting averaged inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open RationalAlgebra (multiply_congr multiply_commutative add_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive reflexive)
open RationalArithmetic (add multiply multiply_monotone subst_add subst_multiply)
open RationalFiniteSum (sum term sum_monotone termwiseLE subst_term)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matTrace_well_formed)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalSignedPairing (moved)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumConstants (constantBody term_constant sum_constant)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y R X F : PTm 2}
variable {G H M A s N J y r x α k ε : PTm n}

def rowLower (Y R : PTm 2) (G H A s J y r k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    rationalLE (hsNormSq (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift s) (Syn.shift s))
      (multiply (natCode (Syn.shift k)) (add
        (hsNormSq (Syn.shift G) (Syn.shift H) (inst2 Y (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s))
        (inst2 R (var 0) (Syn.shift r)))))

ipra_subst rowLower [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_hsNormSq,subst_multiply,
  subst_add,subst_natCode,subst_inst2]

theorem row_average (h : Γ ⊢[PRAAx] rowLower Y R G H A s J y r k) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode J) (hsNormSq G H A s s))
      (multiply (natCode k) (add (mass Y G H s J y) (sum R J r))) := by
  let X := cross Y Y G H s J y y
  let a := hsNormSq G H A s s
  have left := (sum_constant (Γ := Γ) J a (matTrace_well_formed _ _)).eqTrans (multiply_commutative _ _)
  have right := (sum_homogeneous (Γ := Γ) (addedBody diagSumBody R) J (natCode k) (pairT X r)).eqTrans
    (multiply_congr (.eqRefl _) (sum_additive _ _ _ _ _))
  refine rationalLE_congr left right (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE X a
  ipra_enter [hi] using [subst_term,subst_rationalLE,subst_hsNormSq,subst_natCode,subst_cross]
  rw [term_constant]
  refine rationalLE_congr (.eqRefl _) (Prf.eqSymm ((scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (added_term _ _ _ _ _)))) ?_
  simp only [term,inst2_diagSumBody]
  refine rationalLE_congr (.eqRefl _)
    (multiply_congr (.eqRefl _) (add_congr (cross_at _ _ _ _ _ _ _ hi hi).eqSymm (.eqRefl _))) ?_
  exact h.allOpen.wk.impE hi

theorem averageLower_of_rows
    (h : Γ ⊢[PRAAx] rowLower (moved F (output X)) R G H A s J
      (pairT α (parameters M N s x)) r k) :
    Γ ⊢[PRAAx] averageLower X F G H M A s N J x α k (sum R J r) :=
  row_average h

theorem enlarge_average {η : PTm n}
    (h : Γ ⊢[PRAAx] averageLower X F G H M A s N J x α k ε)
    (cap : Γ ⊢[PRAAx] rationalLE ε η) :
    Γ ⊢[PRAAx] averageLower X F G H M A s N J x α k η :=
  transitive h (multiply_monotone _ _ _ (natCode_nonnegative k)
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (reflexive _) cap))

#print axioms row_average
#print axioms averageLower_of_rows
#print axioms enlarge_average

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
