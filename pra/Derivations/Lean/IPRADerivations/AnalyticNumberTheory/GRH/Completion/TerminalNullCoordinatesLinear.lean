import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesBasis

/-! Resolve multiplication by an arbitrary vector into the weighted
sum of the products with the individual basis vectors. -/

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

theorem lift_expand_right (p F S H A X : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] liftMul p F S H A X ≐
      liftMul p F S H A (coordinateExpansion (pw p (succ H)) F X) := by
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have h := lift_fields (Γ := Γ) p F S H
  refine product_vector_congr_residues _ _ _ _ _ _ _
    (le_congr (.eqRefl _) h.andE₁.eqSymm hq) (.allI (.impI (.eqRefl _))) ?_
  ipra_rw [h.andE₁,h.andE₂] using [subst_equalResidues]
  exact coordinate_residues _ _ _ hq

theorem lift_coordinates (w f : PTm 2) (p F S H A X x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift X) (var 0) ≐ inst2 w (var 0) (Syn.shift x) ⋏
      liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift A)
        (coordinateVector (Syn.shift F) (var 0)) ≐ inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] liftMul p F S H A X ≐ weightedVector w f (pw p (succ H)) F F x := by
  refine (lift_expand_right _ _ _ _ _ _ hp).eqTrans
    (lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_)
  ipra_enter [hi] using [subst_pairT]
  have e := h.allOpen.wk.impE hi
  refine .andI ((coordinate_weight_at _ _ _).eqTrans e.andE₁) ?_
  exact (product_congr _ _ _ (.eqRefl _) (coordinate_basis_at _ _ _)).eqTrans e.andE₂

#print axioms lift_expand_right
#print axioms lift_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
