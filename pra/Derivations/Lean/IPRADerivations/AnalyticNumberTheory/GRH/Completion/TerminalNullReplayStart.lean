import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDirections

/-! Compare square matrices by the residue of every live cell. The two identity matrices have the same reduction even though their unit vectors are computed at different precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open HeckeColengthResidueMatrixIdentity (residue_identity_cell_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (subst_zeroCoordinates)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameFrame (p F g G h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    sameRow (Syn.shift p) (Syn.shift F) (Syn.shift g) (Syn.shift G) (var 0) (Syn.shift h))
ipra_subst sameFrame [Syn.subst_shift,Syn.shift_subst]

theorem same_frame_row (p F g G h i : PTm n)
    (same : Γ ⊢[PRAAx] sameFrame p F g G h) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] sameRow p F g G i h := by
  ipra_elim same at i with [hi] using [sameFrame,subst_sameRow]

theorem replay_identity_cell (p F S H h i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] fieldCell p F (residueIdentity (liftPacket p F S H) h) i j ≐ eqb i j := by
  let P := liftPacket p F S H
  unfold fieldCell
  ipra_rw [residue_identity_cell_at P h i j hi hj] using [subst_packResidueVector]
  ipra_cases (eq_or_ne i j) as [diag,away] with [hp,hF]
  · ipra_rw [sel_one (eqb_of_eq diag),eqb_of_eq diag] using [subst_packResidueVector]
    exact pack_unit_lift p F S H hp hF
  · ipra_rw [sel_zero (eqb_of_ne away),eqb_of_ne away] using [subst_packResidueVector]
    apply pack_zero_of_coordinates _ _ _ (le_trans Common.one_le_two hp.andE₁)
    ipra_rw [← (lift_fields p F S H).andE₂] using [subst_zeroCoordinates]
    exact packed_zero_coordinates _ _

theorem replay_start (p F S H h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sameFrame p F (residueIdentity (liftPacket p F S H) h)
      (residueIdentity (packet p F S) h) h := by
  unfold sameFrame sameRow
  ipra_enter [hi,hj] with [hp,hF] using [Fermat.subst_prime,subst_fieldCell,
    subst_residueIdentity,subst_liftPacket,subst_packet]
  exact (replay_identity_cell _ _ _ _ _ _ _ hp hF hi hj).eqTrans
    (replay_identity_cell _ _ _ zero _ _ _ hp hF hi hj).eqSymm

#print axioms same_frame_row
#print axioms replay_identity_cell
#print axioms replay_start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
