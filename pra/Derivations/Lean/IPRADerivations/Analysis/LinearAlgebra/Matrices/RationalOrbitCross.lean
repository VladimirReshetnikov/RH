import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity

/-! # A one-sided bound for the squared norm of a matrix sum

Reserve index zero for terms with no diagonal contribution. Every
other index contributes its squared norm and its pairing with the
rest of the sum. The error bounds may be signed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_left)
open RationalGreedySubspaceSelection (matSum)
open GaussianRationalFubini (row_entry)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive transitive eq_le)
open RationalArithmetic (add multiply subst_multiply)
open RationalDivision (multiply_zero_left multiply_one_left add_zero_left add_recode_left
  rationalEq_recode rationalEq_symm)
open RationalAlgebra (multiply_congr add_congr add_commutative)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr add_monotone)
open RationalFiniteSum (sum subst_sum termwiseLE subst_term sum_monotone)
open RationalSumAdditivity (sum_additive added_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def eligibleSquare (G H A s i : PTm n) :=
  multiply (natCode (monus one (eqb i zero))) (hsNormSq G H A s s)

ipra_subst eligibleSquare [subst_multiply,subst_natCode,subst_hsNormSq]

def eligibleRow (X : PTm 2) : PTm 2 :=
  let gh := fstT (var 1)
  let sx := sndT (var 1)
  eligibleSquare (fstT gh) (sndT gh) (inst2 X (var 0) (sndT sx)) (fstT sx) (var 0)

def eligibleMass (X : PTm 2) (G H s N x : PTm n) :=
  sum (eligibleRow X) N (pairT (pairT G H) (pairT s x))

ipra_subst eligibleMass [subst_sum]

theorem eligibleRow_at (X : PTm 2) (G H s x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (eligibleRow X) i (pairT (pairT G H) (pairT s x)) ≐
      eligibleSquare G H (inst2 X i x) s i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT G H) (pairT s x)] (eligibleRow X) ≐ _
  simp only [eligibleRow,subst_eligibleSquare,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_eligibleSquare,subst_inst2]

def crossAt (G H B A s i e : PTm n) :=
  ((i ≐ zero) ⟶ rationalLE (hsInner G H B A s s) e) ⋏
  (neg (i ≐ zero) ⟶ rationalLE (hsInner G H (matSub B A s s) A s s) e)

def crossBounds (X E : PTm 2) (G H B s N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ crossAt (Syn.shift G) (Syn.shift H) (Syn.shift B)
    (inst2 X (var 0) (Syn.shift x)) (Syn.shift s) (var 0) (inst2 E (var 0) (Syn.shift y)))

ipra_subst crossAt [subst_rationalLE,subst_hsInner,RationalMatrixTraceAndProjectors.subst_matSub]
ipra_subst crossBounds [Syn.shift_subst,Syn.subst_shift]

theorem cross_row {G H B A s i e : PTm n} (h : Γ ⊢[PRAAx] crossAt G H B A s i e) :
    Γ ⊢[PRAAx] rationalLE (hsInner G H B A s s) (add (eligibleSquare G H A s i) e) := by
  unfold eligibleSquare
  ipra_rcases eq_or_ne i zero as hi | hi with [h]
  · have z := natCode_congr (monus_eq_zero_of_eq (eqb_of_eq hi))
    have eq := (multiply_congr z (.eqRefl (hsNormSq G H A s s))).eqTrans (multiply_zero_left _)
    refine rationalLE_congr (.eqRefl _) ((add_congr eq (.eqRefl e)).eqTrans (add_zero_left _)).eqSymm ?_
    exact transitive (h.andE₁.impE hi) (eq_le (rationalEq_symm (rationalEq_recode _)))
  · have o := natCode_congr (Common.monus_one_of_zero (eqb_of_ne hi))
    have eq := (multiply_congr o (.eqRefl (hsNormSq G H A s s))).eqTrans (multiply_one_left _)
    have d := (hsInner_add_left (Γ := neg (i ≐ zero) :: Γ) G H (matSub B A s s) A A s s).eqSymm.eqTrans
      (hsInner_congr_matEq (matAdd_sub_cancel B A s s) (matEq_refl A s s))
    refine rationalLE_congr d ((add_congr eq (.eqRefl e)).eqTrans
      ((add_recode_left _ _).eqTrans (add_commutative _ _))).eqSymm ?_
    exact add_monotone _ _ _ _ (h.andE₂.impE hi) (reflexive _)

theorem cross_bound {X E : PTm 2} {G H B s N x y : PTm n}
    (split : Γ ⊢[PRAAx] matEq B (matSum X N x s) s s)
    (h : Γ ⊢[PRAAx] crossBounds X E G H B s N x y) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H B s s)
      (add (eligibleMass X G H s N x) (sum E N y)) := by
  have lhs := (hsInner_congr_matEq (G₁ := G) (G₂ := H) (matEq_refl B s s) split).eqTrans
    (inner_row (var 1) X G H s zero N B x)
  refine rationalLE_congr lhs.eqSymm (sum_additive (eligibleRow X) E N (pairT (pairT G H) (pairT s x)) y) ?_
  apply sum_monotone
  unfold termwiseLE
  ipra_enter [hi] using [subst_rationalLE,subst_term,subst_pairT,subst_crossData]
  refine rationalLE_congr ((row_entry _ _ _ _).eqTrans (cross_body_at _ _ _ _ _ _ _ _ _)).eqSymm
    (added_term _ _ _ _ _).eqSymm ?_
  refine rationalLE_congr (.eqRefl _) (add_congr (eligibleRow_at _ _ _ _ _ _).eqSymm (.eqRefl _)) ?_
  exact cross_row (h.allOpen.wk.impE hi)

#print axioms cross_bound

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
