import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesUnit

/-! For unit coordinates the charge and multiplier tables can be
computed from the input coefficients and the coordinate table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalRepresentations (represents_multiply)
open RationalDeterminantPrimeIntegral (integral_normalize)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def unitBody : PTm 2 :=
  unitWeight (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

def unitRow (A Z N : PTm n) := sequence unitBody (succ N) (pairT A Z)
ipra_subst unitRow

private def unitRows : PTm 2 :=
  unitRow (entry (fstT (var 1)) (var 0)) (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

def unitTable (A Z N m : PTm n) := sequence unitRows m (pairT A (pairT Z N))
ipra_subst unitTable

def zeroCharges (N m : PTm n) := sequence (var 1) m (sequence zero (succ N) zero)
ipra_subst zeroCharges

theorem zero_charges_at (N m b z : PTm n)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N)) :
    Γ ⊢[PRAAx] tableItem (zeroCharges N m) b z ≐ zero := by
  have a : Γ ⊢[PRAAx] entry (zeroCharges N m) b ≐ sequence zero (succ N) zero := by
    refine (sequence_decode _ hb).eqTrans ?_
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
    exact .eqRefl _
  refine (entry_congr a (.eqRefl _)).eqTrans ((sequence_decode _ hz).eqTrans ?_)
  simp only [inst2,PTm.subst_zero]
  exact .eqRefl _

theorem unit_table_at (A Z N m b z : PTm n)
    (hb : Γ ⊢[PRAAx] lt b m) (hz : Γ ⊢[PRAAx] lt z (succ N)) :
    Γ ⊢[PRAAx] tableItem (unitTable A Z N m) b z ≐ unitWeight (tableItem A b z) (tableItem Z b z) := by
  have a : Γ ⊢[PRAAx] entry (unitTable A Z N m) b ≐ unitRow (entry A b) (entry Z b) N := by
    refine (sequence_decode _ hb).eqTrans ?_
    ipra_eval [unitRows,subst_unitRow,subst_entry]
  refine (entry_congr a (.eqRefl _)).eqTrans ((sequence_decode _ hz).eqTrans ?_)
  unfold tableItem
  ipra_eval [unitBody,subst_unitWeight,subst_entry]

#print axioms zero_charges_at
#print axioms unit_table_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
