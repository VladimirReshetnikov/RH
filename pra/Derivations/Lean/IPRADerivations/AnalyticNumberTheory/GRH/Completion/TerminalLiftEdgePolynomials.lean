import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeRestriction
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Restricting the square polynomial matrices along each path

Use the same profile and initial column for every path. The restriction
preserves the address of each record and its first component, and indexes
the inclusion by the edge within the path. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def edgeBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  restrictEdge (var 0) (entry (fstT a) (var 0)) (sndT a) (fstT b) (sndT b)

def restrictList (A N y U m : PTm n) :=
  sequence edgeBody N (pairT (pairT A y) (pairT U m))

ipra_subst restrictList [subst_sequence]

theorem restrictList_length (A N y U m : PTm n) :
    Γ ⊢[PRAAx] length (restrictList A N y U m) ≐ N :=
  sequence_length _ _ _

theorem restrictList_at (A N y U m e : PTm n) (he : Γ ⊢[PRAAx] lt e N) :
    Γ ⊢[PRAAx] entry (restrictList A N y U m) e ≐ restrictEdge e (entry A e) y U m := by
  ipra_seq he [edgeBody,subst_restrictEdge,subst_entry]

private def pathBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  restrictList (entry (fstT a) (var 0)) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b))

def restrictRecord (B P N y U m : PTm n) :=
  pairT (fstT B) (sequence pathBody P (pairT (pairT (sndT B) N) (pairT y (pairT U m))))

ipra_subst restrictRecord [subst_sequence]

theorem restrictRecord_at (B P N y U m p : PTm n) (hp : Γ ⊢[PRAAx] lt p P) :
    Γ ⊢[PRAAx] entry (sndT (restrictRecord B P N y U m)) p ≐
      restrictList (entry (sndT B) p) N y U m := by
  unfold restrictRecord
  refine (entry_congr (snd_pair _ _) (.eqRefl p)).eqTrans ?_
  ipra_seq hp [pathBody,subst_restrictList,subst_entry]

private def recordBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  restrictRecord (entry (fstT a) (var 0)) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)

def restrictLibrary (L P N y U m : PTm n) :=
  sequence recordBody (length L) (pairT (pairT L P) (pairT (pairT N y) (pairT U m)))

ipra_subst restrictLibrary [subst_sequence,subst_length]

theorem restrictLibrary_length (L P N y U m : PTm n) :
    Γ ⊢[PRAAx] length (restrictLibrary L P N y U m) ≐ length L :=
  sequence_length _ _ _

theorem restrictLibrary_record (L P N y U m k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length L)) :
    Γ ⊢[PRAAx] entry (restrictLibrary L P N y U m) k ≐ restrictRecord (entry L k) P N y U m := by
  ipra_seq hk [recordBody,subst_restrictRecord,subst_entry]

theorem restrictLibrary_fst (L P N y U m k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length L)) :
    Γ ⊢[PRAAx] fstT (entry (restrictLibrary L P N y U m) k) ≐ fstT (entry L k) :=
  (congrFst (restrictLibrary_record L P N y U m k hk)).eqTrans (fst_pair _ _)

theorem restrictLibrary_at (L P N y U m k p e : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (length L)) (hp : Γ ⊢[PRAAx] lt p P) (he : Γ ⊢[PRAAx] lt e N) :
    Γ ⊢[PRAAx] entry (entry (sndT (entry (restrictLibrary L P N y U m) k)) p) e ≐
      restrictEdge e (entry (entry (sndT (entry L k)) p) e) y U m := by
  have a := congrSnd (restrictLibrary_record L P N y U m k hk)
  have b := (entry_congr a (.eqRefl p)).eqTrans (restrictRecord_at _ _ _ _ _ _ _ hp)
  exact (entry_congr b (.eqRefl e)).eqTrans (restrictList_at _ _ _ _ _ _ he)

#print axioms subst_restrictList
#print axioms restrictList_length
#print axioms restrictList_at
#print axioms subst_restrictRecord
#print axioms restrictRecord_at
#print axioms subst_restrictLibrary
#print axioms restrictLibrary_length
#print axioms restrictLibrary_record
#print axioms restrictLibrary_fst
#print axioms restrictLibrary_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
