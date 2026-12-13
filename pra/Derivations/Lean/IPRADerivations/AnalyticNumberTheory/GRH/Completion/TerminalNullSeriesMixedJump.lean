import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedFlip

/-! Two successive degree jumps depend only on the sum of the
increments. This includes both cases of crossing the left boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at contribution_inside contribution_outside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalArithmetic (select_zero select_one)
open Totatives (sg_lt sg_le)
open RationalPolynomialProductGaussianEmbedding (product product_lookup subst_product)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteFubini (row column row_sum_at column_sum_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jump_twice (P L k i j : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] jumpValue P L (i+j) k ≐ jumpValue P L j (monus k i) := by
  have h := (eq_add_of_le hi).eqTrans (add_comm _ _)
  unfold jumpValue
  have e : Γ ⊢[PRAAx] monus (i+j) k ≐ monus j (monus k i) :=
    (congrMonus (add_comm _ _) h).eqTrans (monus_add_add _ _ _)
  have d : Γ ⊢[PRAAx] monus k (i+j) ≐ monus (monus k i) j :=
    (congrMonus h (add_comm _ _)).eqTrans (monus_add_add _ _ _)
  ipra_rw [e,d] using [RationalArithmetic.subst_select,subst_padded]

def twoData (P A B L k : PTm n) := pairT (pairT P L) (pairT (pairT A B) k)
ipra_subst twoData

def twoCell (P A B L k i j : PTm n) :=
  multiply (entry A i) (multiply (entry B j) (jumpValue P L (i+j) k))
ipra_subst twoCell

def twoMatrix : PTm 3 :=
  let x := fstT (var 2)
  let y := fstT (sndT (var 2))
  twoCell (fstT x) (fstT y) (sndT y) (sndT x) (sndT (sndT (var 2))) (var 0) (var 1)

theorem two_cell_at (P A B L k i j : PTm n) :
    Γ ⊢[PRAAx] inst3 twoMatrix i j (twoData P A B L k) ≐ twoCell P A B L k i j := by
  ipra_eval [twoMatrix,twoData,subst_twoCell]

theorem two_cell_swap (P A B L k i j : PTm n) :
    Γ ⊢[PRAAx] twoCell P A B L k i j ≐ twoCell P B A L k j i := by
  unfold twoCell
  ipra_rw [add_comm i j] using [subst_multiply,subst_jumpValue]
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

#print axioms jump_twice
#print axioms two_cell_at
#print axioms two_cell_swap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
