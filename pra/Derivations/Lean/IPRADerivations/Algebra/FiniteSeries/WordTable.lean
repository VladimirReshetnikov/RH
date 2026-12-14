import IPRADerivations.Algebra.FiniteSeries.WordOrder

/-! # Placing coefficients indexed by exponent words in a series table -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordTableData (d U q F W : PTm n) :=
  pairT (pairT d U) (pairT (pairT q F) W)
omit [Coefficients] in
ipra_subst wordTableData

def wordTableBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  select (eqb (inst2 wordMask (var 0) a) zero) (coeffZero (fstT c) (sndT c))
    (entry (sndT b) (rem (var 0) (wordBlock (fstT a) (sndT a))))

/-- A raw table W is indexed by the exponent word alone.
Store each coefficient in its degree block and fill the gaps with zero. -/
def wordTable (d U q F W : PTm n) :=
  sequence wordTableBody (wordLength d U) (wordTableData d U q F W)
omit [Coefficients] in
ipra_subst wordTable [subst_sequence,subst_wordLength,subst_wordTableData]

theorem word_table_at (d U q F W i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] entry (wordTable d U q F W) i ≐
      select (eqb (inst2 wordMask i (pairT d U)) zero) (coeffZero q F) (entry W (rem i (wordBlock d U))) := by
  refine (sequence_decode wordTableBody hi).eqTrans ?_
  ipra_rw [word_mask_at d U i] using [subst_select,subst_eqb]
  ipra_eval [wordTableBody,wordTableData,subst_select,subst_eqb,subst_inst2,
    subst_coeffZero,subst_entry,rem,subst_wordBlock]

theorem word_table_hit (d U q F W i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d U))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero) :
    Γ ⊢[PRAAx] entry (wordTable d U q F W) i ≐ entry W (rem i (wordBlock d U)) :=
  (word_table_at _ _ _ _ _ _ hi).eqTrans (select_one _ _ _ (eqb_of_eq w))

theorem word_table_read (d U q F W e k : PTm n) (w : Γ ⊢[PRAAx] word d U e k)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] entry (wordTable d U q F W) (wordIndex d U e k) ≐ entry W e :=
  (word_table_hit _ _ _ _ _ _ (word_index_lt _ _ _ _ w hk)
    (word_mask_of_index _ _ _ _ w hk)).eqTrans
      (entry_congr (.eqRefl _) (word_index_read _ _ _ _ w hk).andE₂)

theorem word_table_support (d U q F W : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) (wordTable d U q F W) := by
  unfold jetSupport
  ipra_enter [hi,miss] using [subst_wordLength,subst_inst2,subst_wordTable]
  exact (word_table_at _ _ _ _ _ _ hi).eqTrans (select_zero _ _ _ (eqb_of_ne miss))

#print axioms word_table_at
#print axioms word_table_hit
#print axioms word_table_read
#print axioms word_table_support

end LeanProofs.IPRA.Algebra.FiniteSeries
