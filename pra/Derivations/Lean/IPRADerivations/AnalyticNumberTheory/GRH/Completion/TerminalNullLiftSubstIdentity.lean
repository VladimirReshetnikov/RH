import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstProjection

/-! Polynomial evaluation of a projected matrix row, at any natural point. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_matrix {Δ : List (Fm PTm 1)} (p F S H M d U N i J l z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hF : Δ ⊢[PRAAx] le one F)
    (hl : Δ ⊢[PRAAx] lt l F) (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    let q := pw p (succ H)
    let B := matrix p F S H M d U N
    let X := assignment q F M d U z N
    Δ ⊢[PRAAx] rem (VectorGrid.value (rowB (VectorGrid.projection B l)) J (pairT i (var 0)) z) q ≐
      entry (monomial p F S H X (degreeCounts (succ d) i N) N) l := by
  intro q B X
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have r := projected_row (Δ := Δ) p F S H M d U N l i J
  have e := collect (rowB (VectorGrid.projection B l)) q F (expanded p F S H M d U N i)
    l z J _ (pairT i (var 0)) hq hl (uniform p F S H M d U i N) hJ r
  exact e.eqTrans (entry_congr (eval_expansion p F S H M d U (degreeCounts (succ d) i N)
    N z N (le_refl N) hp hF) (.eqRefl l))

theorem eval_images {Δ : List (Fm PTm 1)} (p F S H M d U N i J l z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (hl : Δ ⊢[PRAAx] lt l F)
    (hJ : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    let q := pw p (succ H)
    let B := matrix p F S H M d U N
    let X := images p F S H (assignment q F M d U z N) (succ d) N
    Δ ⊢[PRAAx] rem (VectorGrid.value (rowB (VectorGrid.projection B l)) J (pairT i (var 0)) z) q ≐
      rem (entry (inst2 X i (var 0)) l) q := by
  intro q B X
  simp only [X,images_at,slot_inst]
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have hF := le_trans (Common.one_le_succ l) hl
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq)
    (eval_matrix p F S H M d U N i J l z hp hF hl hJ).eqSymm).eqSymm

#print axioms eval_matrix
#print axioms eval_images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
