import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstAction

/-! A width covering the expansion also supplies ample precision for the factorial charge. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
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
open Valuation (val)
open Products (fact)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_le_width (d N U i J : PTm n)
    (e : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (hJ : Γ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    Γ ⊢[PRAAx] le d J := by
  have total := digit_total_bound d N _ (degree_digit_range (Γ := Γ) _ _ i (Common.one_le_succ d))
  have scale := mul_le_mul_right (d*N) (pw_one_le (Common.one_le_succ d) U (Γ := Γ))
  exact le_trans (le_congr e (.eqRefl _) total)
    (le_trans (le_congr (one_mul _) (mul_assoc _ _ _).eqSymm scale) (le_of_lt hJ))

theorem guard_room (D H J : PTm n) :
    Γ ⊢[PRAAx] le (D + pw (succ J) J)
      (H + VectorGrid.depth (succ H + D) J zero) := by
  let W := pw (succ J) J
  have hW := pw_one_le (Common.one_le_succ J) J (Γ := Γ)
  have x := mul_le_mul_left D hW
  have y := mul_le_mul_right W (Common.one_le_succ H) (Γ := Γ)
  have e := Common.add_le_add x y
  have u : Γ ⊢[PRAAx] (succ H + D)*W ≐ VectorGrid.depth (succ H + D) J zero :=
    congrMul (.eqRefl _) (congrAp2 powF (monus_zero _).eqSymm (.eqRefl _))
  have eq : Γ ⊢[PRAAx] D * W + succ H * W ≐ (succ H + D) * W := by ipra_ring
  have h : Γ ⊢[PRAAx] le (D + W) (VectorGrid.depth (succ H + D) J zero) :=
    le_congr (by ipra_ring) (eq.eqTrans u) e
  exact le_trans h (le_add_left _ _)

theorem factorial_room (p d D H J : PTm n) (hd : Γ ⊢[PRAAx] le d J) :
    Γ ⊢[PRAAx] le (D + val p (fact d))
      (succ (H + VectorGrid.depth (succ H + D) J zero)) := by
  have h := (Search.search_spec (Γ := Γ) (f := Valuation.vB) (succ (fact d)) zero
    (pairT p (fact d))).andE₁
  have top := le_trans (HarmonicLambda.fact_le_pow (Γ := Γ) d)
    (le_trans (pw_le_pw d (le_trans hd (le_succ_self J)))
      (pw_le_pw_exp (Common.one_le_succ J) hd))
  refine le_trans (add_le_add_left D (le_trans h (Order.succ_le_succ top))) ?_
  exact le_congr (add_succ _ _).eqSymm (.eqRefl _) (Order.succ_le_succ (guard_room D H J))

#print axioms degree_le_width
#print axioms guard_room
#print axioms factorial_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
