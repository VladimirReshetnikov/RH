import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Foundations.SequenceComposition

/-! # Entrywise maps of blocks of power length -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceBlockMap

open_ipra
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open SequenceComposition (entry_congr)
open SequenceEvaluation (applyEntry map_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def occurrence (T i v : PTm n) := entry (entry T i) v
ipra_subst occurrence

def applied (f : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let J := sndT (fstT (var 1))
  let T := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  sequence (applyEntry f) (pw p (entry J (var 0))) (pairT (entry T (var 0)) x)

def mapBlocks (f : PTm 2) (p J T m x : PTm n) :=
  sequence (applied f) m (pairT (pairT p J) (pairT T x))
ipra_subst mapBlocks

theorem map_row (f : PTm 2) (p J T m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (mapBlocks f p J T m x) i ≐
      sequence (applyEntry f) (pw p (entry J i)) (pairT (entry T i) x) := by
  refine (sequence_decode (applied f) hi).eqTrans ?_
  ipra_eval [applied,subst_sequence,subst_entry]

theorem map_occurrence (f : PTm 2) (p J T m x i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (mapBlocks f p J T m x) i v ≐ inst2 f (occurrence T i v) x := by
  exact (entry_congr (map_row f p J T m x i hi) (.eqRefl v)).eqTrans
    (map_at f (entry T i) x v _ hv)

#print axioms map_row
#print axioms map_occurrence

end LeanProofs.IPRA.Foundations.SequenceBlockMap
