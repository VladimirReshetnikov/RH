import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseLinear

/-! Recover every residue vector as the weighted sum of its coordinate
vectors without assuming canonical codes for the input. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateWeight : PTm 2 := entry (sndT (var 1)) (var 0)
def coordinateBasis : PTm 2 := coordinateVector (fstT (var 1)) (var 0)

def coordinateExpansion (q F X : PTm n) :=
  weightedVector coordinateWeight coordinateBasis q F F (pairT F X)
ipra_subst coordinateExpansion

theorem coordinate_weight_at (F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 coordinateWeight i (pairT F X) ≐ entry X i := by
  ipra_eval [coordinateWeight,subst_entry]

theorem coordinate_basis_at (F X i : PTm n) :
    Γ ⊢[PRAAx] inst2 coordinateBasis i (pairT F X) ≐ coordinateVector F i := by
  ipra_eval [coordinateBasis,subst_coordinateVector]

theorem coordinate_expansion_at (q F X l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (coordinateExpansion q F X) l ≐ rem (entry X l) q := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans
    ((weighted_coordinate_single _ _ _ _ _ _ l hl ?_).eqTrans ?_)
  · ipra_enter [_hi,ne] with [hl] using [subst_pairT]
    exact (entry_congr (coordinate_basis_at _ _ _) (.eqRefl _)).eqTrans
      ((coordinate_vector_at _ _ _ hl).eqTrans (eqb_of_ne (Order.ne_symm ne)))
  · have v := (entry_congr (coordinate_basis_at F X l) (.eqRefl l)).eqTrans
      ((coordinate_vector_at _ _ _ hl).eqTrans (eqb_of_eq (.eqRefl _)))
    exact congrAp2 remF ((congrMul (coordinate_weight_at _ _ _) v).eqTrans
      (Common.mul_one_right _)) (.eqRefl _)

theorem coordinate_residues (q F X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] equalResidues q F X (coordinateExpansion q F X) := by
  unfold equalResidues
  ipra_enter [hl] with [hq] using [subst_coordinateExpansion]
  exact ((congrAp2 remF (coordinate_expansion_at _ _ _ _ hl) (.eqRefl _)).eqTrans
    (rem_rem' _ (Common.pos_of_one_le hq))).eqSymm

#print axioms coordinate_weight_at
#print axioms coordinate_basis_at
#print axioms coordinate_expansion_at
#print axioms coordinate_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
