import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleBase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDigitOrder

/-! A site-indexed array of local row numbers gives a valid tuple word
at the computed common base. Decoding followed by re-encoding recovers
every word below the horizon, including words on which the weight is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digitBody digit_body_at
  data subst_data)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code cB evT code_lt cB_at ev_curry_of_lt curry_ev rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleIndexBody : PTm 2 := entry (var 1) (var 0)

def tuplePack (X Q I : PTm n) :=
  code tupleIndexBody Q (tupleBase X Q) I
ipra_subst tuplePack [Foundations.FiniteSetExponential.code,subst_tupleBase]

def tupleUnpack (X Q w : PTm n) :=
  sequence digitBody Q (data (tupleBase X Q) w)
ipra_subst tupleUnpack [subst_data,subst_tupleBase]

def tupleIndices (X Q I : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    lt (entry (Syn.shift I) (var 0)) (tupleLocalSize (Syn.shift X) (var 0)))
ipra_subst tupleIndices [Syn.subst_shift,Syn.shift_subst,subst_tupleLocalSize,subst_entry]

theorem tuple_indices_at (X Q I s : PTm n) (valid : Γ ⊢[PRAAx] tupleIndices X Q I)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (entry I s) (tupleFamily X s).size := by
  change Γ ⊢[PRAAx] lt (entry I s) (tupleLocalSize X s)
  ipra_elim valid at s with [hs] using [tupleIndices,subst_tupleLocalSize,subst_entry]

theorem tuple_index_body (I s : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleIndexBody s I ≐ entry I s := by
  ipra_eval [tupleIndexBody,subst_entry]

theorem tuple_pack_bound (X Q I : PTm n) :
    Γ ⊢[PRAAx] lt (tuplePack X Q I) (pw (tupleBase X Q) Q) :=
  code_lt tupleIndexBody (Common.pos_of_one_le (tuple_base_pos X Q)) Q I

theorem tuple_pack_at (X Q I s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hi : Γ ⊢[PRAAx] lt (entry I s) (tupleFamily X s).size) :
    Γ ⊢[PRAAx] digit (tupleBase X Q) (tuplePack X Q I) s ≐ entry I s := by
  have eq := tuple_index_body (Γ := Γ) I s
  have bound := lt_of_lt_of_le hi (le_of_lt (tuple_base_at X Q s hs))
  exact (ev_curry_of_lt tupleIndexBody (Common.pos_of_one_le (tuple_base_pos X Q)) hs
    (lt_congr eq.eqSymm (.eqRefl _) bound)).eqTrans eq

theorem tuple_pack_fits (X Q I : PTm n) (valid : Γ ⊢[PRAAx] tupleIndices X Q I) :
    Γ ⊢[PRAAx] tupleFits Q (tupleBase X Q) X (tuplePack X Q I) := by
  unfold tupleFits
  ipra_enter [hs] with [valid] using [subst_tupleIndices,subst_tuplePack,subst_tupleBase]
  have hi := tuple_indices_at _ _ _ _ valid hs
  exact lt_congr (tuple_pack_at _ _ _ _ hs hi).eqSymm (.eqRefl _) hi

theorem tuple_unpack_length (X Q w : PTm n) :
    Γ ⊢[PRAAx] length (tupleUnpack X Q w) ≐ Q := sequence_length _ _ _

theorem tuple_unpack_at (X Q w s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (tupleUnpack X Q w) s ≐ digit (tupleBase X Q) w s :=
  (sequence_decode digitBody hs).eqTrans (digit_body_at _ _ _)

theorem tuple_unpack_fits (X Q w : PTm n)
    (fits : Γ ⊢[PRAAx] tupleFits Q (tupleBase X Q) X w) :
    Γ ⊢[PRAAx] tupleIndices X Q (tupleUnpack X Q w) := by
  unfold tupleIndices
  ipra_enter [hs] with [fits] using [subst_tupleUnpack,subst_tupleFits,subst_tupleBase]
  exact lt_congr (tuple_unpack_at _ _ _ _ hs).eqSymm (.eqRefl _) (tuple_fits_at _ _ _ _ _ fits hs)

theorem tuple_unpack_pack (X Q I s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hi : Γ ⊢[PRAAx] lt (entry I s) (tupleFamily X s).size) :
    Γ ⊢[PRAAx] entry (tupleUnpack X Q (tuplePack X Q I)) s ≐ entry I s :=
  (tuple_unpack_at _ _ _ _ hs).eqTrans (tuple_pack_at X Q I s hs hi)

private theorem tuple_unpacked_weight (X Q w s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let D := tupleBase X Q
    Γ ⊢[PRAAx] inst2 (cB tupleIndexBody) s (pairT D (tupleUnpack X Q w)) ≐
      inst2 (cB evT) s (pairT D (pairT D w)) := by
  intro D
  have hD := tuple_base_pos (Γ := Γ) X Q
  have eq := (tuple_index_body (Γ := Γ) _ _).eqTrans (tuple_unpack_at X Q w s hs)
  have small := rem_of_lt (Common.pos_of_one_le hD) (tuple_digit_bound D w s hD)
  exact (cB_at tupleIndexBody s D (tupleUnpack X Q w)).eqTrans
    ((congrMul ((congrAp2 remF eq (.eqRefl _)).eqTrans small) (.eqRefl _)).eqTrans
      (tuple_digit_weight D w s hD).eqSymm)

theorem tuple_pack_unpack (X Q w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw (tupleBase X Q) Q)) :
    Γ ⊢[PRAAx] tuplePack X Q (tupleUnpack X Q w) ≐ w := by
  refine Prf.eqTrans ?_ (curry_ev (Common.pos_of_one_le (tuple_base_pos X Q)) hw)
  apply sum_congr_bounded
  ipra_enter [hs] using [subst_pairT,subst_tupleBase,subst_tupleUnpack]
  exact tuple_unpacked_weight _ _ _ _ hs

#print axioms tuple_indices_at
#print axioms tuple_index_body
#print axioms tuple_pack_bound
#print axioms tuple_pack_at
#print axioms tuple_pack_fits
#print axioms tuple_unpack_length
#print axioms tuple_unpack_at
#print axioms tuple_unpack_fits
#print axioms tuple_unpack_pack
#print axioms tuple_pack_unpack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
