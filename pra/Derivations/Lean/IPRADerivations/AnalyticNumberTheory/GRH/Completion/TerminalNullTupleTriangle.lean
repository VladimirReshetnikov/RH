import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSum

/-! It suffices to read the pivot on tuples with nonzero weight. This permits padding a product of row sets by words that do not index valid rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p F S H Q A T L l : PTm n)

def tupleAt (w : PTm n) :=
  let t := lastResidue (pw p (succ H)) A L
  neg (rem (entry A w) (pw p (succ H)) ≐ zero) ⟶ le w t ⟶
    entry (bandProduct p F S H (entry T w) Q) l ≐ eqb w t
ipra_subst tupleAt

def tupleTriangle :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    tupleAt (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift Q)
      (Syn.shift A) (Syn.shift T) (Syn.shift L) (Syn.shift l) (var 0))
ipra_subst tupleTriangle [Syn.subst_shift,Syn.shift_subst]

variable (tri : Γ ⊢[PRAAx] tupleTriangle p F S H Q A T L l)
include tri

theorem tuple_triangle_at (w : PTm n) (hw : Γ ⊢[PRAAx] lt w L)
    (nz : Γ ⊢[PRAAx] neg (rem (entry A w) (pw p (succ H)) ≐ zero))
    (early : Γ ⊢[PRAAx] le w (lastResidue (pw p (succ H)) A L)) :
    Γ ⊢[PRAAx] entry (bandProduct p F S H (entry T w) Q) l ≐
      eqb w (lastResidue (pw p (succ H)) A L) := by
  ipra_elim tri at w with [hw,nz,early] using [tupleTriangle,tupleAt,subst_tupleAt,subst_bandProduct,subst_entry,subst_eqb]

theorem tuple_off (w : PTm n) (hw : Γ ⊢[PRAAx] lt w L)
    (ne : Γ ⊢[PRAAx] neg (w ≐ lastResidue (pw p (succ H)) A L)) :
    Γ ⊢[PRAAx] inst2 (coordinateBody tupleWeight tupleBody) w (pairT (tupleData p F S H Q A T) l) ≐ zero := by
  refine (tuple_summand p F S H Q A T l w).eqTrans ?_
  ipra_cases (eq_or_ne (rem (entry A w) (pw p (succ H))) zero) as [z,nz] with [hw,tri,ne]
  · exact mul_eq_zero_of_left z
  have early := (last_residue _ _ _ w hw nz).andE₂.andE₂
  exact mul_eq_zero_of_right ((tuple_triangle_at _ _ _ _ _ _ _ _ _ tri w hw nz early).eqTrans (eqb_of_ne ne))

theorem tuple_pivot (v : PTm n) (hv : Γ ⊢[PRAAx] lt v L)
    (live : Γ ⊢[PRAAx] neg (rem (entry A v) (pw p (succ H)) ≐ zero)) :
    let t := lastResidue (pw p (succ H)) A L
    Γ ⊢[PRAAx] inst2 (coordinateBody tupleWeight tupleBody) t (pairT (tupleData p F S H Q A T) l) ≐
      rem (entry A t) (pw p (succ H)) := by
  intro t
  have h := last_residue _ _ _ _ hv live
  have eq := (tuple_triangle_at _ _ _ _ _ _ _ _ _ tri t h.andE₁ h.andE₂.andE₁ (le_refl _)).eqTrans
    (eqb_of_eq (.eqRefl _))
  exact (tuple_summand _ _ _ _ _ _ _ _ _).eqTrans
    ((congrMul (.eqRefl _) eq).eqTrans (Common.mul_one_right _))

#print axioms tuple_triangle_at
#print axioms tuple_off
#print axioms tuple_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
