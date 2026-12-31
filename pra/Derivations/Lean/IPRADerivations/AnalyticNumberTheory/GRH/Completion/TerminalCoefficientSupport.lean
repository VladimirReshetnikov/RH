import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMass

/-! # A common support bound for all selected packets

The total mass is the sum of the two absolute rational coordinates
of each support value. Compute this directly from the support column.
One estimate suffices for all class rows and all selected columns
using the same list of translations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalL1 (qL1 subst_qL1)
open GaussianRationalSyntheticBounds (qL1_congr)
open RationalArgmin (rationalEq_congr)
open RationalFiniteSum (sum term sum_ext)
open TerminalGeneratorProjection (target subst_target)
open TerminalRestrictedMass (size)
open TerminalRestrictedPaths (weights subst_weights weight_at)
open TerminalThetaPolynomial (support subst_support)
open TerminalWeightedRow (mass mass_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U S h j u k r : PTm n}

def supportBody : PTm 2 :=
  let a := var 1
  qL1 (target (cell (fstT a) (var 0) zero) (fstT (sndT a)) (sndT (sndT a)))

def supportMass (S m i X : PTm n) := sum supportBody X (pairT S (pairT m i))

theorem support_term (S m i x : PTm n) :
    Γ ⊢[PRAAx] term supportBody x (pairT S (pairT m i)) ≐ qL1 (target (cell S x zero) m i) := by
  ipra_eval! [term,supportBody,subst_qL1,subst_target,subst_cell]

theorem mass_of_support (m i X : PTm n) (e : Γ ⊢[PRAAx] support U ≐ S) :
    Γ ⊢[PRAAx] size U m i X ≐ supportMass S m i X := by
  unfold size mass supportMass
  apply sum_ext
  ipra_enter [hx] with [e] using [subst_weights,subst_support]
  ipra_scope x sh Δ shifting [U,S,m,i,X]
  have value := weight_at U' m' i' X' x hx
  ipra_rw [e] at value using [subst_target,subst_cell]
  have a := (mass_at (weights U' m' i' X') x).eqTrans
    ((qL1_congr value).eqTrans (support_term S' m' i' x).eqSymm)
  exact rationalEq_congr a.eqSymm (.eqRefl _) (.eqRefl _)

theorem selected_support (c : PTm 2) (R S m N w : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] support (cell (packets c R S m N w u k r) h j) ≐ cell S h j := by
  ipra_rw [selected_packet c R S m N w hh hr hj] using [subst_support]
  exact (snd_pair (cell R h j) (pairT (cell S h j) (column c m N w))).fstE

theorem shared_mass (c : PTm 2) (R S m i N w X : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    let A := packets c R (table (var 2) u k S) m N w u k r
    Γ ⊢[PRAAx] size (cell A h j) m i X ≐ supportMass S m i X := by
  apply mass_of_support
  exact (selected_support c R _ m N w hh hr hj).eqTrans
    (table_lookup (var 2) u k S h j hh (le_trans hj hr))

#print axioms support_term
#print axioms mass_of_support
#print axioms selected_support
#print axioms shared_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
