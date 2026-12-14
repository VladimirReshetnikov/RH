import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRadix

/-! Collect the chosen coefficient vectors in occurrence order. Their block lengths are the powers in the schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr flatten_lookup
  flattenedPrefix flattenedLengthBody flatMap subst_fold)

def vectorDigit : PTm 2 :=
  let u := fstT (var 1)
  let y := sndT (var 1)
  vector (fstT u) (digit (fstT y) (sndT y) (sndT u + var 0))

def vectorRow : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let p := fstT x
  let J := sndT x
  sequence vectorDigit (pw p (entry J (var 0)))
    (pairT (pairT (entry (fstT y) (var 0)) (repeatedCount p J (var 0))) (sndT y))

def vectorBlocks (p J L V W t : PTm n) :=
  sequence vectorRow L (pairT (pairT p J) (pairT V (pairT W t)))
ipra_subst vectorBlocks

def flatVectors (p J L V W t : PTm n) :=
  LeanProofs.IPRA.Foundations.SequenceComposition.flatten (vectorBlocks p J L V W t)
ipra_subst flatVectors [LeanProofs.IPRA.Foundations.SequenceComposition.flatten,flatMap,
  subst_fold,subst_length,subst_vectorBlocks]

theorem vector_block_at (p J L V W t i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (vectorBlocks p J L V W t) i ≐
      sequence vectorDigit (pw p (entry J i))
        (pairT (pairT (entry V i) (repeatedCount p J i)) (pairT W t)) := by
  refine (sequence_decode vectorRow hi).eqTrans ?_
  ipra_eval [vectorRow,subst_sequence,subst_entry,subst_repeatedCount]

theorem vector_block_length (p J L V W t i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] length (entry (vectorBlocks p J L V W t) i) ≐ pw p (entry J i) :=
  (congrFst (vector_block_at p J L V W t i hi)).eqTrans (sequence_length _ _ _)

theorem vector_blocks_prefix (p J L V W t i : PTm n) (hi : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] flattenedPrefix (vectorBlocks p J L V W t) i ≐ repeatedCount p J i := by
  refine sum_congr_bounded flattenedLengthBody repeatedBody _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_vectorBlocks]
  ipra_scope j sh Δ shifting [p,J,L,V,W,t]
  refine Prf.eqTrans ?_ (repeated_body_at p' J' j).eqSymm
  simp only [inst2,flattenedLengthBody,subst_length,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact vector_block_length p' J' L' V' W' t' j (lt_of_lt_of_le hj hi)

theorem flat_vectors_at (p J L V W t i v : PTm n) (hi : Γ ⊢[PRAAx] lt i L)
    (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] entry (flatVectors p J L V W t) (repeatedCount p J i + v) ≐
      vector (entry V i) (digit W t (repeatedCount p J i + v)) := by
  have pre := vector_blocks_prefix p J L V W t i (le_of_lt hi)
  refine (entry_congr (.eqRefl _) (congrAdd pre.eqSymm (.eqRefl v))).eqTrans ?_
  refine (flatten_lookup (vectorBlocks p J L V W t) i v
    (lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm hi)
    (lt_congr (.eqRefl _) (vector_block_length _ _ _ _ _ _ _ hi).eqSymm hv)).eqTrans ?_
  refine (entry_congr (vector_block_at _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans
    ((sequence_decode vectorDigit hv).eqTrans ?_)
  ipra_eval [vectorDigit,subst_vector,subst_digit]

#print axioms vector_block_at
#print axioms vector_block_length
#print axioms vector_blocks_prefix
#print axioms flat_vectors_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
