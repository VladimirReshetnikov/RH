import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSlot

/-! A row-major sum can be transposed without assuming that either dimension is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (count subst_count product subst_product product_count product_term product_exponent
  product_vector term subst_term vector subst_vector exponent subst_exponent)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reshape (f : PTm 2) : PTm 3 :=
  inst2 f (var 0 * fstT (var 2) + var 1) (sndT (var 2))

theorem reshape_at (f : PTm 2) (i j N x : PTm n) :
    Γ ⊢[PRAAx] inst3 (reshape f) i j (pairT N x) ≐ inst2 f (i*N+j) x := by
  simp only [reshape,inst3,subst_inst2,PTm.subst_add,PTm.subst_mul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact congrInst2 f (congrAdd (congrMul (.eqRefl _) (fst_pair _ _)) (.eqRefl _)) (snd_pair _ _)

theorem sum_reshape (f : PTm 2) (M N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (M*N) x ≐ ap2 (sumF (oB (reshape f))) M (pairT N (pairT N x)) := by
  refine (block_sum f M N x).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hi]
  refine (blk_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj]
  exact (inst2_offB_pair _ _ _ _).eqTrans
    ((reshape_at _ _ _ _ _).eqSymm.eqTrans (VectorGrid.read_row _ _ _ _).eqSymm)

def rowMatches (f g : PTm 2) (M N x y j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    inst2 f (var 0 * Syn.shift N + Syn.shift j) (Syn.shift x) ≐
      inst2 g (Syn.shift j * Syn.shift M + var 0) (Syn.shift y))
ipra_subst rowMatches [subst_inst2,Syn.subst_shift,Syn.shift_subst]

def transposes (f g : PTm 2) (M N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rowMatches f g (Syn.shift M) (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))
ipra_subst transposes [subst_rowMatches,Syn.subst_shift,Syn.shift_subst]

theorem transpose_row (f g : PTm 2) (M N x y j : PTm n)
    (row : Γ ⊢[PRAAx] rowMatches f g M N x y j) :
    Γ ⊢[PRAAx] inst2 (pB (reshape f)) j (pairT M (pairT N x)) ≐ inst2 (blkB g) j (pairT M y) := by
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (blk_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  refine (VectorGrid.read_column _ _ _ _).eqTrans ((reshape_at _ _ _ _ _).eqTrans ?_)
  exact (row.allOpen.wk.impE hi).eqTrans (inst2_offB_pair _ _ _ _).eqSymm

theorem transpose_sum (f g : PTm 2) (M N x y : PTm n) (h : Γ ⊢[PRAAx] transposes f g M N x y) :
    Γ ⊢[PRAAx] ap2 (sumF f) (M*N) x ≐ ap2 (sumF g) (N*M) y := by
  refine (sum_reshape f M N x).eqTrans ((fubini _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (block_sum g N M y).eqSymm
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj]
  exact transpose_row f g _ _ _ _ _ (h.allOpen.wk.impE hj)

#print axioms reshape_at
#print axioms sum_reshape
#print axioms transpose_row
#print axioms transpose_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
