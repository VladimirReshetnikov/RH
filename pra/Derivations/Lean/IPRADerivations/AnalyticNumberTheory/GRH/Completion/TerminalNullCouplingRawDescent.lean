import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorSplit

/-! Cancel the common factor in any coordinate of the uncorrected vector sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_as_residue_sum
  scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

theorem raw_descent {Δ : List (Fm PTm 1)} (b D d j F l y : PTm 1) (Z : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (hD : Δ ⊢[PRAAx] le one D) (hl : Δ ⊢[PRAAx] lt l F)
    (ok : Δ ⊢[PRAAx] s.natural.fits a b d)
    (v : Δ ⊢[PRAAx] s.vectorSplits a.p D d F Z)
    (e : Δ ⊢[PRAAx] agreesAt a.p (d+d) (multiply (natCode (pw a.p d)) y)
      (natCode (entry (s.rawVector a b d j F Z) l))) :
    Δ ⊢[PRAAx] agreesAt a.p d y (natCode ((s.atCoordinate l).rowSum a b D d j)) := by
  have h := (s.atCoordinate l).raw_row a b D d j (component Z l) hp hD (s.at_fits a b d l hp ok)
    (s.at_split a D d F l Z hp hl v)
  refine drop_scale _ _ _ _ _ hp (agree_chain hp e ?_) h
  exact agree_congr (natCode_congr (s.raw_coordinate a b d j F l Z hl).eqSymm) (.eqRefl _)
    (agree_remainder _ _ _ hp)

end SourcePlan

#print axioms SourcePlan.raw_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
