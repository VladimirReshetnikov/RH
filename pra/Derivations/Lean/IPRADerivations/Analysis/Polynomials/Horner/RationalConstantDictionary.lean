import IPRADerivations.Analysis.Polynomials.Horner.RationalConstantEvaluation
import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Constant polynomial dictionary for selected matrix columns

Address zero always stores the zero polynomial. Each index in P
selects a column of Y and contributes N consecutive row values,
starting at address 1 + j·N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def dictionaryBody : PTm 2 :=
  let Y := fstT (fstT (var 1))
  let P := sndT (fstT (var 1))
  let N := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  let t := pred (var 0)
  constantRow (below (var 0) one scalarZero (cell Y (rem t N) (entry P (quo t N)))) m

def dictionary (Y P k N m : PTm n) :=
  sequence dictionaryBody (succ (k*N)) (pairT (pairT Y P) (pairT N m))

ipra_subst dictionary [subst_sequence]

theorem dictionary_length (Y P k N m : PTm n) :
    Γ ⊢[PRAAx] length (dictionary Y P k N m) ≐ succ (k*N) :=
  sequence_length _ _ _

theorem dictionary_index (Y P k N m j l : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] lt (succ (j*N+l)) (length (dictionary Y P k N m)) :=
  lt_congr (.eqRefl _) (dictionary_length _ _ _ _ _).eqSymm
    (Order.succ_le_succ (Order.mul_add_lt_mul hj hl))

private theorem dictionary_read (Y P k N m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (succ (k*N))) :
    Γ ⊢[PRAAx] entry (dictionary Y P k N m) t ≐
      constantRow (below t one scalarZero (cell Y (rem (pred t) N) (entry P (quo (pred t) N)))) m := by
  ipra_seq ht [dictionaryBody,subst_constantRow,subst_below,subst_scalarZero,subst_cell,subst_entry,
    rem,quo,subst_ap2]

theorem dictionary_zero (Y P k N m : PTm n) :
    Γ ⊢[PRAAx] entry (dictionary Y P k N m) zero ≐ constantRow scalarZero m := by
  refine (dictionary_read Y P k N m zero (Common.one_le_succ _)).eqTrans ?_
  ipra_rw [of_lt _ _ (le_refl one)] using [subst_constantRow]

theorem dictionary_at (Y P k N m j l : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (dictionary Y P k N m) (succ (j*N+l)) ≐
      constantRow (cell Y l (entry P j)) m := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hl)
  have split := div_mod_unique_at pos (congrAdd (mul_comm j N) (.eqRefl l)) hl
  refine (dictionary_read Y P k N m _ (Order.succ_le_succ (Order.mul_add_lt_mul hj hl))).eqTrans ?_
  ipra_rw [of_le _ _ (Common.one_le_succ _),pred_succ,split.andE₁,split.andE₂] using
    [subst_constantRow,subst_cell,subst_entry,rem,quo]

#print axioms subst_dictionary
#print axioms dictionary_length
#print axioms dictionary_index
#print axioms dictionary_read
#print axioms dictionary_zero
#print axioms dictionary_at

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
