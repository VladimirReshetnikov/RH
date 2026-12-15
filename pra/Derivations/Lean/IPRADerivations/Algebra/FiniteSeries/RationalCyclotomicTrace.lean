import IPRADerivations.Algebra.FiniteSeries.RationalTraceTranslation

/-! # Trace on cyclic coordinates modulo the all-ones vector

For prime m this is reduction modulo the cyclotomic polynomial Φₘ.
The invariance under a phase shift holds for every positive length.
Computing the common difference at index zero avoids a witness table. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalDivision (subtract subst_subtract add_subtract_cancel_left add_recode_left)
open RationalArithmetic (add subst_add add_guard)
open RationalAlgebra (add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryDifference (A B j : PTm n) := subtract (entry A j) (entry B j)
ipra_subst entryDifference [subst_subtract,subst_entry]

def constantDifference (m A B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    entryDifference (Syn.shift A) (Syn.shift B) (var 0) ≐ entryDifference (Syn.shift A) (Syn.shift B) zero)
ipra_subst constantDifference [subst_entryDifference,Syn.subst_shift,Syn.shift_subst]

theorem difference_under_phase (m A B k i : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] constantDifference m A B) :
    Γ ⊢[PRAAx] entry (phaseVector m k A) i ≐
      add (entry (phaseVector m k B) i) (entryDifference A B zero) := by
  let j := rem (monus m k + i) m
  have hj := rotation_index m (monus m k) i hi
  have idx := rotation_preimage m k i hk hi
  have rot := fun Z => (entry_congr (.eqRefl _) idx.eqSymm).eqTrans
    (cyclic_basis_rotation m k Z j hk hj)
  ipra_specialize h at j as same with [hj] using [constantDifference,subst_entryDifference]
  refine (rot A).eqTrans ((add_subtract_cancel_left (entry B j) (entry A j)).eqSymm.eqTrans ?_)
  exact (add_recode_left _ _).eqSymm.eqTrans (add_congr (rot B).eqSymm same)

theorem phase_trace_of_constant_difference (s A B k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (succ s)) (h : Γ ⊢[PRAAx] constantDifference (succ s) A B) :
    Γ ⊢[PRAAx] rationalTrace (phaseVector (succ s) k A) s ≐
      rationalTrace (phaseVector (succ s) k B) s := by
  refine translated_trace _ _ _ (entryDifference A B zero) (add_guard _ _) ?_
  unfold translatedEntries
  ipra_enter [hi] with [hk,h] using [subst_constantDifference,subst_entry,subst_phaseVector,
    subst_add,subst_entryDifference]
  exact difference_under_phase _ _ _ _ _ hk hi h

#print axioms difference_under_phase
#print axioms phase_trace_of_constant_difference

end LeanProofs.IPRA.Algebra.FiniteSeries
