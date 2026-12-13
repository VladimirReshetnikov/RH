import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCodePivots
import IPRADerivations.Core.Search

/-! Test every digit against the actual size of the family at its site.
The bounded search returns the word length exactly when all digits fit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalSourceFamilyRowBounds (subst_familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleLocalSize (X s : PTm n) := (tupleFamily X s).size
ipra_subst tupleLocalSize [tupleFamily,Family.size,Family.members,subst_length,subst_familyAt,subst_entry]

def tupleFits (Q D X w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    lt (digit (Syn.shift D) (Syn.shift w) (var 0)) (tupleLocalSize (Syn.shift X) (var 0)))
ipra_subst tupleFits [Syn.subst_shift,Syn.shift_subst,subst_tupleLocalSize,subst_digit]

theorem tuple_fits_at (Q D X w s : PTm n) (fits : Γ ⊢[PRAAx] tupleFits Q D X w)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] lt (digit D w s) (tupleFamily X s).size := by
  change Γ ⊢[PRAAx] lt (digit D w s) (tupleLocalSize X s)
  ipra_elim fits at s with [hs] using [tupleFits,subst_tupleLocalSize,subst_digit]

def tupleGap (D X w s : PTm n) :=
  monus (tupleLocalSize X s) (digit D w s)
ipra_subst tupleGap [subst_tupleLocalSize,subst_digit]

def tupleGapBody : PTm 2 :=
  tupleGap (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def firstBadSite (Q D X w : PTm n) :=
  Search.mu tupleGapBody Q (pairT D (pairT X w))
ipra_subst firstBadSite [Search.mu]

theorem tuple_gap_body (D X w s : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleGapBody s (pairT D (pairT X w)) ≐ tupleGap D X w s := by
  ipra_eval [tupleGapBody,subst_tupleGap]

theorem first_bad_site_found (Q D X w s : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (bad : Γ ⊢[PRAAx] le (tupleFamily X s).size (digit D w s)) :
    Γ ⊢[PRAAx] lt (firstBadSite Q D X w) Q :=
  (Search.search_found (f := tupleGapBody) ((tuple_gap_body D X w s).eqTrans bad) hs).andE₁

theorem first_bad_site_end (Q D X w : PTm n) (fits : Γ ⊢[PRAAx] tupleFits Q D X w) :
    Γ ⊢[PRAAx] firstBadSite Q D X w ≐ Q := by
  have spec := Search.search_spec (Γ := Γ) (f := tupleGapBody) Q zero (pairT D (pairT X w))
  ipra_cases (lt_or_eq_of_le spec.andE₁) as [hi,eq] with [spec,fits]
  · have hit := spec.andE₂.andE₁.impE hi
    have bad := (tuple_gap_body D X w _).eqSymm.eqTrans hit
    exact le_lt_absurd _ bad (tuple_fits_at Q D X w _ fits hi)
  · exact eq

#print axioms tuple_fits_at
#print axioms tuple_gap_body
#print axioms first_bad_site_found
#print axioms first_bad_site_end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
