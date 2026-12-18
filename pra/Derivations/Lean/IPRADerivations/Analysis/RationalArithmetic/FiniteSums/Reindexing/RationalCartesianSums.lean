import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Core.EvalTactics

/-! # Products of rational sums in row-major order

A product of two rational folds can be summed on any permutation
of the rectangular index set. The input terms need not be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalCartesianSums

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative add_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum term sum_ext subst_sum termwiseEq)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalSumSegments (sum_congr split)
open RationalPermutationSum (permutes byValue sum_by_value)
open GaussianRationalFiniteProduct (offset_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (B x y : PTm n) := pairT B (pairT x y)

ipra_subst data

def tensor (F G : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  let x := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  multiply (inst2 F (quo (var 0) B) x) (inst2 G (rem (var 0) B) y)

theorem tensor_at (F G : PTm 2) (t B x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (tensor F G) t (data B x y) ≐
      multiply (inst2 F (quo t B) x) (inst2 G (rem t B) y) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,data B x y] (tensor F G) ≐ _
  simp only [tensor,subst_multiply,subst_inst2,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,subst_inst2,subst_multiply,subst_ap2]

theorem tensor_read (F G : PTm 2) (x y : PTm n) {t i j B : PTm n}
    (row : Γ ⊢[PRAAx] t ≐ i*B+j) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] inst2 (tensor F G) t (data B x y) ≐ multiply (inst2 F i x) (inst2 G j y) := by
  have qr := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj))
    (row.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) hj
  exact (tensor_at _ _ _ _ _ _).eqTrans (multiply_congr
    (congrInst2 _ qr.andE₁ (.eqRefl _)) (congrInst2 _ qr.andE₂ (.eqRefl _)))

theorem tensor_row (F G : PTm 2) (i B x y : PTm n) :
    Γ ⊢[PRAAx] sum (offB (tensor F G)) B (pairT (i*B) (data B x y)) ≐
      multiply (inst2 F i x) (sum G B y) := by
  refine Prf.eqTrans (sum_ext _ _ _ _ _ ?_) (sum_homogeneous G B _ y)
  unfold termwiseEq term
  ipra_enter [hj] using [subst_inst2,subst_rationalEq,subst_data]
  exact rationalEq_of_eq ((offset_at _ _ _ _).eqTrans
    ((tensor_read _ _ _ _ (.eqRefl _) hj).eqTrans (scaled_term _ _ _ _).eqSymm))

private theorem scaled_tensor (F G : PTm 2) (A B x y : PTm n) :
    Γ ⊢[PRAAx] sum (tensor F G) (A*B) (data B x y) ≐
      sum (scaledBody F) A (pairT (sum G B y) x) := by
  ipra_binduct A using [subst_sum,subst_data]
  · exact (sum_congr _ (zero_mul _) (.eqRefl _)).eqTrans
      ((RationalFiniteSum.sum_zero _ _).eqTrans (RationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih] using [subst_sum,subst_data]
    refine (sum_congr _ (succ_mul _ _) (.eqRefl _)).eqTrans
      ((split _ _ _ _).eqTrans (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm))
    exact add_congr ih ((tensor_row _ _ _ _ _ _).eqTrans
      ((multiply_commutative _ _).eqTrans (scaled_term _ _ _ _).eqSymm))

theorem sum_tensor (F G : PTm 2) (A B x y : PTm n) :
    Γ ⊢[PRAAx] sum (tensor F G) (A*B) (data B x y) ≐ multiply (sum F A x) (sum G B y) :=
  (scaled_tensor _ _ _ _ _ _).eqTrans
    ((sum_homogeneous _ _ _ _).eqTrans (multiply_commutative _ _))

theorem sum_product {F G H P Q : PTm 2} {A B N x y u z : PTm n}
    (size : Γ ⊢[PRAAx] N ≐ A*B) (perm : Γ ⊢[PRAAx] permutes P Q N z)
    (read : Γ ⊢[PRAAx] byValue (tensor F G) H P N (data B x y) u z) :
    Γ ⊢[PRAAx] sum H N u ≐ multiply (sum F A x) (sum G B y) :=
  (sum_by_value perm read).eqSymm.eqTrans
    ((sum_congr _ size (.eqRefl _)).eqTrans (sum_tensor _ _ _ _ _ _))

#print axioms sum_tensor
#print axioms sum_product

end LeanProofs.IPRA.Analysis.RationalCartesianSums
