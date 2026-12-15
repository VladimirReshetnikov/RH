import IPRADerivations.Algebra.FiniteSeries.RationalPhaseOrbit
import IPRADerivations.Foundations.SequenceEntries

/-! # A common phase shift of a sum of coordinate vectors

It suffices for the phase-shifted coordinates to agree termwise.
The original and shifted summands may be different programs. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (column_entry columnBody)
open RationalNormalForm (normalize_fixed_point)
open RationalArithmetic (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2)

def rotatedColumn (T m k j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
    entry (inst2 g (var 0) (Syn.shift y)) (rem (Syn.shift k + Syn.shift j) (Syn.shift m)) ≐
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift j))
ipra_subst rotatedColumn [subst_entry,subst_inst2,Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

def rotatedSamples (T m k x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rotatedColumn f g (Syn.shift T) (Syn.shift m) (Syn.shift k) (var 0) (Syn.shift x) (Syn.shift y))
ipra_subst rotatedSamples [subst_rotatedColumn,Syn.subst_shift,Syn.shift_subst]

theorem sample_column_at (j x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (traceMatrix f)) i (pairT j x) ≐ entry (inst2 f i x) j :=
  (column_entry _ _ _ _).eqTrans (trace_matrix_at _ _ _ _)

theorem coordinate_sum_normal (T m x j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] recode (entry (coordinateSum f T m x) j) ≐ entry (coordinateSum f T m x) j := by
  refine normalize_fixed_point _ ?_
  ipra_rw [coordinate_sum_at _ _ _ _ _ hj] using [RationalNormalForm.subst_wellFormed]
  exact RationalFiniteSum.sum_well_formed _ _ _

theorem rotated_column_sum (T m k j x y : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] rotatedColumn f g T m k j x y) :
    Γ ⊢[PRAAx] entry (phaseVector m k (coordinateSum f T m x)) (rem (k+j) m) ≐
      entry (coordinateSum g T m y) (rem (k+j) m) := by
  refine (cyclic_basis_rotation _ _ _ _ hk hj).eqTrans ((coordinate_sum_normal _ _ _ _ _ hj).eqTrans
    ((coordinate_sum_at _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_
      (coordinate_sum_at _ _ _ _ _ (rotation_index m k j hj)).eqSymm)))
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,rem,subst_ap2]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  have cell := h.allOpen.wk.impE hi
  simp only [Syn.shift,rem] at cell
  exact (sample_column_at _ _ _ _).eqTrans (cell.eqSymm.eqTrans (sample_column_at _ _ _ _).eqSymm)

private theorem rotated_sum_at (T m k l x y : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hl : Γ ⊢[PRAAx] lt l m) (h : Γ ⊢[PRAAx] rotatedSamples f g T m k x y) :
    Γ ⊢[PRAAx] entry (phaseVector m k (coordinateSum f T m x)) l ≐
      entry (coordinateSum g T m y) l := by
  have hj := rotation_index m (monus m k) l hl
  have e := rotation_preimage m k l hk hl
  ipra_specialize h at (rem (monus m k + l) m) as col with [hj] using [rotatedSamples,subst_rotatedColumn]
  exact (entry_congr (.eqRefl _) e.eqSymm).eqTrans
    ((rotated_column_sum _ _ _ _ _ _ _ _ hk hj col).eqTrans (entry_congr (.eqRefl _) e))

theorem rotate_sum (T m k x y : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (h : Γ ⊢[PRAAx] rotatedSamples f g T m k x y) :
    Γ ⊢[PRAAx] phaseVector m k (coordinateSum f T m x) ≐ coordinateSum g T m y := by
  refine packed_vectors_eq_of_entries m _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hk,h] using [subst_rotatedSamples,subst_entry,subst_coordinateSum,subst_phaseVector]
  exact rotated_sum_at _ _ _ _ _ _ _ _ hk hl h

#print axioms rotate_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
