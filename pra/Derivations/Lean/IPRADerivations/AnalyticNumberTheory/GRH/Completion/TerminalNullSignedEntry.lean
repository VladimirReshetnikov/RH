import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClearedEstimate

/-! Signed dot product for a coordinate of a list of vectors. Use the
stored numerators of the supplied row, allowing unreduced rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedEntry (f : PTm 2) (R x l i : PTm n) : ZT n :=
  let a := numeratorOf (entry R i)
  let v := entry (inst2 f i x) l
  ⟨a.pos*v,a.neg*v⟩
ipra_subst signedEntry [numeratorOf,ZT.subst,subst_entry,subst_inst2]

def signedBody (f : PTm 2) : ZB :=
  let a := signedEntry f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
  ⟨a.pos,a.neg⟩

def exactCoordinate (f : PTm 2) (R x l N : PTm n) :=
  (signedBody f).sum N (pairT R (pairT x l))

theorem signed_entry_value (f : PTm 2) (R x l i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (signedEntry f R x l i)
      (numeratorOf (entry R i) * ZT.ofNat (entry (inst2 f i x) l)) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [signedEntry,ZT.toZ,Q.mk_mul,map_mul]
  ring

theorem signed_parts_at (f : PTm 2) (R x l i : PTm n) :
    let a := (signedBody f).val i (pairT R (pairT x l))
    let b := signedEntry f R x l i
    Γ ⊢[PRAAx] (a.pos ≐ b.pos) ⋏ (a.neg ≐ b.neg) := by
  intro a b
  simp only [a,b,ZB.val]
  unfold inst2
  simp only [signedBody,signedEntry,numeratorOf,PTm.subst_mul,subst_fstT,subst_sndT,
    subst_entry,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine .andI ?_ ?_ <;> ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_entry,subst_inst2]

theorem signed_term_weight (f : PTm 2) (q c R x l i : PTm n) :
    Γ ⊢[PRAAx] signedWeight q c (numeratorOf (entry R i)) * entry (inst2 f i x) l ≐
      signedWeight q c ((signedBody f).val i (pairT R (pairT x l))) := by
  have h := signed_parts_at (Γ := Γ) f R x l i
  unfold signedWeight
  ipra_rw [h.andE₁,h.andE₂]
  unfold signedEntry
  ipra_ring

#print axioms signed_entry_value
#print axioms signed_parts_at
#print axioms signed_term_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
