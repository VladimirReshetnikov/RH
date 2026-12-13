import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstDegree

/-! Collect coefficients by testing each exponent in a sparse list. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selector : PTm 2 := eqb (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

def coeff (q F P j : PTm n) := weightedVector selector vectors q F (count P) (pairT P j)
ipra_subst coeff [subst_count,subst_weightedVector]

def partialSum (P l m j : PTm n) :=
  ap2 (sumF (coordinateBody selector vectors)) m (pairT (pairT P j) l)
ipra_subst partialSum

theorem selector_at (P j i : PTm n) :
    Γ ⊢[PRAAx] inst2 selector i (pairT P j) ≐ eqb (exponent P i) j := by
  ipra_eval [selector,subst_eqb,subst_exponent]

theorem coeff_at (q F P j l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (coeff q F P j) l ≐ rem (partialSum P l (count P) j) q :=
  weighted_vector_at _ _ _ _ _ _ _ hl

theorem partial_zero (P l j : PTm n) :
    Γ ⊢[PRAAx] partialSum P l zero j ≐ zero := sum_zero _ _

theorem partial_succ (P l i j : PTm n) :
    Γ ⊢[PRAAx] partialSum P l (succ i) j ≐ partialSum P l i j + eqb (exponent P i) j * entry (vector P i) l :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _)
    ((coordinate_body_at _ _ _ _ _).eqTrans
      (congrMul (selector_at _ _ _) (entry_congr (vector_at _ _ _) (.eqRefl _)))))

#print axioms selector_at
#print axioms coeff_at
#print axioms partial_zero
#print axioms partial_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
