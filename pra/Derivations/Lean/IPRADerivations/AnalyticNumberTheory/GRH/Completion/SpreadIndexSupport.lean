import IPRADerivations.Analysis.Polynomials.Products.RationalConstantChange
import IPRADerivations.Analysis.Polynomials.Products.RationalConstantSegment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCoefficients

/-! # Reading a varying support matrix from a common polynomial list

Use one constant buffer for each support entry. Addresses are independent
of the matrix values and remain valid when other lists are appended. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length append stores subst_stores stores_self stores_right stores_append)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (recode)
open RationalConstantMatrix (segment subst_segment stored_buffer buffer normalized_buffer
  constantTable constantRow subst_constantEntry of_recode)
open TableAddress (addresses subst_addresses)
open TerminalLatticeCyclic (subst_normalized)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X r L o m i j : PTm n}

theorem support_cell (hm : Γ ⊢[PRAAx] le one m)
    (s : Γ ⊢[PRAAx] stores L o (segment B X r (pred m)))
    (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (coefficients L m (addresses o X r) X r) i j ≐
      buffer (recode (cell B i j)) (pred m) := by
  have read := stored_buffer s hi hj
  have value := (for_index _ _ read.andE₁).eqTrans read.andE₂
  refine (raw_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold raw
  ipra_rw [value] using [subst_normalized]
  refine Prf.eqTrans ?_ (normalized_buffer _ _)
  ipra_congr (TerminalLatticeCyclic.normalized (var 0) (var 1) : PTm 2)
    with [.eqRefl _,Common.pos_of_one_le hm] using [subst_normalized]

theorem support_table (hm : Γ ⊢[PRAAx] le one m)
    (s : Γ ⊢[PRAAx] stores L o (segment B X r (pred m))) :
    Γ ⊢[PRAAx] constantTable (coefficients L m (addresses o X r) X r) B X r (pred m) := by
  unfold constantTable constantRow
  ipra_enter [hi,hj] with [hm,s] using [subst_constantEntry,subst_coefficients,subst_addresses,
    subst_cell,subst_stores,subst_segment]
  exact of_recode (support_cell hm s hi hj)

theorem support_alone (B X r : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] constantTable
      (coefficients (segment B X r (pred m)) m (addresses zero X r) X r) B X r (pred m) :=
  support_table hm (stores_self _)

theorem support_append (P B X r Q : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] constantTable (coefficients (append (append P (segment B X r (pred m))) Q)
      m (addresses (length P) X r) X r) B X r (pred m) :=
  support_table hm (stores_append Q (stores_right P _))

#print axioms support_cell
#print axioms support_table
#print axioms support_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
