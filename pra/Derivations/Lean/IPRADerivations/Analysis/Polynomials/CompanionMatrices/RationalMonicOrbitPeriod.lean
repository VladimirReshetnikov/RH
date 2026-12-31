import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceColumns
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationResidualBound
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialValue
import IPRADerivations.Foundations.SequenceEntries

/-! # Period of a monic companion action

If F divides X^N − 1, the literal N-step companion orbit of G has
the same coefficients as G. The two quotient lists come from the
leading coefficients discarded during the N steps and from the
known cofactor of F multiplied by G. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length sequence_eq_of_entries)
open CyclotomicBinomialValue (binomial_value)
open CyclotomicRowsConstantBridge (monicList monic_list_length monic_list_lead
  rowList row_list_length row_list_canonical subst_monicList subst_rowList)
open CyclotomicRowsProductDecomposition (embedded_rows_evaluation)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationResidual (stage_evaluation_with_residual)
open GaussianPolynomialMultiplicationResidualBound
  (leadingRows leading_rows_length correction_horner_prefix)
open GaussianPowerFactorMonicQuotient
  (cofactor cofactor_length zeroRemainder subst_zeroRemainder power_product_evaluation)
open GaussianRationalHorner (evaluate qmul qadd hornerF)
open GaussianRationalLinearProduct (qadd_commutative)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicAction (action actions)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalSquareComposition (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitQuotient (F G m j : PTm n) :=
  leadingRows (GaussianPolynomialMultiplicationMatrix.data
    (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) j

def periodQuotient (F G m k : PTm n) :=
  product (cofactor (monicList F m) m k) (rowList G m) (succ (succ k)) (pred m)

ipra_subst orbitQuotient
ipra_subst periodQuotient

theorem orbit_decomposition (F G m j z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F m) z) (evaluate (orbitQuotient F G m j) z))
      (evaluate (rowList (orbitRows F G m j) m) z) ≐ qmul (evaluate (rowList G m) z) (power z j) := by
  let A := coefficientRows F m
  let B := coefficientRows G m
  let d := GaussianPolynomialMultiplicationMatrix.data A B m zero zero
  let x := embed (scalarZero : PTm n)
  have h := stage_pair F G m j hm hF hG
  have e := embedded_rows_evaluation _ _ _ _ scalarZero z h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  have q := (correction_horner_prefix (Γ := Γ) d x z j j (le_refl j)).eqTrans
    (congrAp3 hornerF (leading_rows_length d x j).eqSymm (.eqRefl _) (.eqRefl _))
  refine (qadd_commutative _ _).eqTrans ?_
  exact (qadd_congr e (qmul_congr (.eqRefl _) q.eqSymm)).eqTrans
    (stage_evaluation_with_residual A B m zero zero x z j hm
      (embedded_row_shape F m zero) (embedded_row_shape G m zero))

private theorem period_decomposition (F G m k z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F m) m k) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F m) z) (evaluate (periodQuotient F G m k) z))
      (evaluate (rowList G m) z) ≐ qmul (evaluate (rowList G m) z) (power z (succ k)) := by
  let L := monicList F m
  let C := cofactor L m k
  have hf := monic_list_length (Γ := Γ) F m
  have hc := cofactor_length (Γ := Γ) L m k
  have eq := (product_evaluation L C m _ z hf hc).eqSymm.eqTrans
    ((power_product_evaluation L m k z hm hf (monic_list_lead F m) divides).eqTrans
      (binomial_value _ z))
  have g := (row_list_length (Γ := Γ) G m).eqTrans (Common.pos_of_one_le hm)
  have e := product_evaluation C (rowList G m) _ _ z hc g
  refine (qadd_congr (qmul_congr (.eqRefl _) e) (.eqRefl _)).eqTrans ?_
  refine (qadd_congr ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    (qmul_congr eq (.eqRefl _))) (.eqRefl _)).eqTrans ?_
  ipra_gauss_eq

theorem period_rows (F G m k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F m) m k) :
    Γ ⊢[PRAAx] rowList (orbitRows F G m (succ k)) m ≐ rowList G m := by
  apply sequence_eq_of_entries
  refine remainder_coefficients_unique_lengths (monicList F m) (orbitQuotient F G m (succ k))
    (periodQuotient F G m k) _ _ m k (succ (succ k)+pred m)
    (monic_list_length F m) (monic_list_lead F m)
    (leading_rows_length _ _ _) (product_length _ _ _ _) (row_list_length _ _) (row_list_length _ _)
    (row_list_canonical _ _) (row_list_canonical _ _) ?_
  unfold sameDecomposition
  ipra_enter with [hm,hF,hG,divides] using [subst_rowShape,subst_zeroRemainder,subst_monicList,
    subst_orbitQuotient,subst_periodQuotient,subst_rowList,subst_orbitRows]
  exact (orbit_decomposition _ _ _ _ (var 0) hm hF hG).eqTrans
    (period_decomposition _ (Syn.shift G) _ _ (var 0) hm divides).eqSymm

theorem period_action (F G m k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F m) m k) :
    Γ ⊢[PRAAx] same (atPower F G m (succ k)) (action F G m) m :=
  actions F m _ _ hm (period_rows F G m k hm hF hG divides)

#print axioms orbit_decomposition
#print axioms period_rows
#print axioms period_action

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
