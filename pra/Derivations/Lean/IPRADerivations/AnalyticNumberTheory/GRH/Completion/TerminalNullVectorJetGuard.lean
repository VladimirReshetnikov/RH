import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetDenominator

/-! The extra digits allowed for the functional are exactly the order
of the product used to clear the row. Compute that product on prefixes
of the fixed, fully tabulated row. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open GaussianRationalFubini (columnBody column_entry rowBody row_entry)
open RationalFiniteFubini (column row)
open TerminalJetChain (first first_at second second_at)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator rowDenominator_positive inner_quotient_clears
  subst_rowDenominator subst_denominatorOf)
open RationalNormalForm (denominator_positive normalize_well_formed)
open RationalSignedCommonDenominator (represented_normalize)
open RationalRepresentations (represents_self)
open RationalArithmetic (multiply_guard)
open TerminalJetChain (value_eq)
open RationalIntegerNormalization (normalize_integer)
open Valuation (val)
open RationalSupMetric (denominatorBody denominatorBody_positive denominatorBody_at)
open ValuationMul (val_one val_mul val_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem denominator_term (p : PTm 1) (F : PTm 2) (j x : PTm n) :
    inst2 (denominatorOrders p F) j x = val (inst1 p x) (denominatorOf (inst2 F j x)) := by
  simp only [denominatorOrders,inst2,FactorVector.subst_val,subst_inst1,subst_denominatorOf,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem prefix_order (p : PTm 1) (F : PTm 2) (J i x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hi : Γ ⊢[PRAAx] le i J) :
    Γ ⊢[PRAAx] val (inst1 p x) (rowDenominator (sequence F J x) i) ≐
      ap2 (sumF (denominatorOrders p F)) i x := by
  ipra_induct_upto i using [FactorVector.subst_val,subst_rowDenominator,subst_sequence,subst_inst1,subst_ap2]
  · exact (val_congr _ (prod_zero denominatorBody _)).eqTrans
      ((val_one hp.andE₁).eqTrans (sum_zero _ _).eqSymm)
  · ipra_step [ih,hj] with [hp,hi] using [FactorVector.subst_val,subst_rowDenominator,subst_sequence,
      subst_inst1,subst_ap2,subst_prime]
    ipra_scope j sh Δ shifting [J,x]
    have hd := denominatorBody_positive (Γ := Δ) (sequence F J' x') j
    refine (val_congr _ (prod_succ denominatorBody _ _)).eqTrans ?_
    refine (val_mul hp (rowDenominator_positive _ _) hd).eqTrans ?_
    refine Prf.eqTrans ?_ (sum_succ _ _ _).eqSymm
    refine congrAdd ih ?_
    change Δ ⊢[PRAAx] _ ≐ inst2 (denominatorOrders p F) j x'
    rw [denominator_term,denominatorBody_at]
    exact val_congr _ (congrSucc (congrSnd (sequence_decode F (lt_of_lt_of_le hj hi))))

theorem guard_order {Δ : List (Fm PTm 1)} (p : PTm 1) (F : PTm 2) (J : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) :
    Δ ⊢[PRAAx] val p (common F J (var 0)) ≐ guardDigits p F J := by
  have h := prefix_order (Γ := Δ) p F J J (var 0) (by rw [slot_inst]; exact hp) (le_refl _)
  rw [slot_inst] at h
  exact h

#print axioms denominator_term
#print axioms prefix_order
#print axioms guard_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
