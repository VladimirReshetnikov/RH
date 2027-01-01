import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianScaledProximity

/-! # Packing a family of Gaussian columns with a common denominator

For label i and column a the program f returns a column with N rows.
The packed table stores all m labels together at each position (a,l).
The denominator can be chosen before packing to meet further arithmetic
constraints on the scaled entries. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianPackedColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table)
open GaussianRationalHorner (canonical qmul)
open GaussianScaledProximity (scaled subst_scaled factor subst_factor cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D m N X a l i : PTm n}

private def labelBody (f : PTm 2) : PTm 2 :=
  let t := sndT (var 1)
  scaled (fstT (var 1)) (cell (inst2 f (var 0) (sndT t)) (fstT t) zero)

def packet (f : PTm 2) (z D m a l : PTm n) :=
  pairT D (sequence (labelBody f) m (pairT D (pairT l (pairT a z))))

private def body (f : PTm 2) : PTm 3 :=
  let t := sndT (var 2)
  packet f (sndT t) (fstT (var 2)) (fstT t) (var 0) (var 1)

def pack (f : PTm 2) (z D m N X : PTm n) :=
  table (body f) X N (pairT D (pairT m z))

ipra_subst packet [subst_sequence]
ipra_subst pack [subst_table]

theorem pack_at (f : PTm 2) (z D m : PTm n)
    (ha : Γ ⊢[PRAAx] lt a X) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] cell (pack f z D m N X) a l ≐ packet f z D m a l := by
  ipra_table ha hl [body,subst_packet]

theorem packet_entry (f : PTm 2) (z D a l : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (sndT (packet f z D m a l)) i ≐
      scaled D (cell (inst2 f i (pairT a z)) l zero) := by
  unfold packet
  ipra_rw [snd_pair] using [subst_entry]
  refine (sequence_decode (labelBody f) hi).eqTrans ?_
  ipra_eval! [labelBody,subst_scaled,subst_cell,subst_inst2]

theorem recover (f : PTm 2) (z a l : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m)
    (hc : Γ ⊢[PRAAx] canonical (cell (inst2 f i (pairT a z)) l zero)) :
    let U := packet f z D m a l
    Γ ⊢[PRAAx] qmul (factor (fstT U)) (entry (sndT U) i) ≐
      cell (inst2 f i (pairT a z)) l zero := by
  intro U
  have den : Γ ⊢[PRAAx] fstT U ≐ D := fst_pair _ _
  ipra_rw [den,packet_entry f z D a l hi] using [subst_factor]
  exact cancel _ _ hd hc

#print axioms subst_packet
#print axioms subst_pack
#print axioms pack_at
#print axioms packet_entry
#print axioms recover

end LeanProofs.IPRA.Analysis.GaussianPackedColumns
