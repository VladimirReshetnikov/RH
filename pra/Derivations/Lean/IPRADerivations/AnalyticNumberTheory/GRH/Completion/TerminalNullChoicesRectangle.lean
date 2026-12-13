import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesStep

/-! Flatten a rational matrix sum with the first index as quotient
and the second as remainder. The zero-width case is allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : PTm 3)

def rectangleBody : PTm 2 :=
  let M := fstT (var 1)
  inst3 f (quo (var 0) M) (rem (var 0) M) (sndT (var 1))

def rectangle (L M x : PTm n) :=
  RationalFiniteSum.sum (rectangleBody f) (L*M) (pairT M x)
ipra_subst rectangle

theorem rectangle_body_at (t M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rectangleBody f) t (pairT M x) ≐ inst3 f (quo t M) (rem t M) x := by
  unfold rectangleBody
  rw [inst2]
  simp only [subst_inst3,quo,rem,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]

theorem rectangle_offset (L M x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (offB (rectangleBody f)) M (pairT (L*M) (pairT M x)) ≐
      RationalFiniteFubini.row f L M x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT]
  ipra_scope j sh Δ shifting [L,M,x]
  have h := divide_unique M' (L'*M'+j) L' j (le_trans (Common.one_le_succ _) hj) (by ipra_ring) hj
  rw [← row_body_at]
  refine (offset_at _ _ _ _).eqTrans ((rectangle_body_at _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm))
  exact congrInst3 _ h.andE₁ h.andE₂ (.eqRefl _)

theorem rectangle_sum (L M x : PTm n) :
    Γ ⊢[PRAAx] rectangle f L M x ≐ rowFirst f L M x := by
  unfold rectangle rowFirst
  ipra_induct_upto L using [subst_sum,subst_pairT]
  · exact (RationalSumSegments.sum_congr _ (zero_mul _) (.eqRefl _)).eqTrans
      ((rational_sum_zero _ _).eqTrans (rational_sum_zero _ _).eqSymm)
  · ipra_step [ih,_hi] using [subst_sum,subst_pairT]
    refine (RationalSumSegments.sum_congr _ (succ_mul _ _) (.eqRefl _)).eqTrans
      ((RationalSumSegments.split _ _ _ _).eqTrans
        (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm))
    exact RationalAlgebra.add_congr ih
      ((rectangle_offset _ _ _ _).eqTrans (row_sum_at _ _ _ _).eqSymm)

#print axioms rectangle_body_at
#print axioms rectangle_offset
#print axioms rectangle_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
