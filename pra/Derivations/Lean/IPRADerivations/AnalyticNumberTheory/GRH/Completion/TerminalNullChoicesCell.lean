import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesDegree

/-! Decode a nonzero series cell before applying the bounds and
the multiplier extraction for the chosen power. -/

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

open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_inside contribution_outside subst_contribution
    contribution_body_at)
open GaussianRationalPolynomialProduct (subst_data)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody scaledSum)
open TerminalJetExponential (residue subst_residue subst_scalar summand series)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rectangle_bounds (a b t : PTm n) (ht : Γ ⊢[PRAAx] lt t (a*b)) :
    Γ ⊢[PRAAx] lt (quo t b) a ⋏ lt (rem t b) b := by
  have pos := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) ht)
  exact .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le pos)
    (lt_congr (.eqRefl _) (mul_comm _ _) ht)) (rem_lt _ _ pos)

theorem series_cell_code (p D I M x W N R k r i t : PTm n) :
    let w := mixWidth M R i
    Γ ⊢[PRAAx] seriesCell p D I M x W N R k r i t ≐
      keepPath t (succ N*w) (multiply (seriesScale p D I r i)
        (mixPiece M x W N R i k (quo t w) (rem t w))) := by
  intro w
  dsimp only [seriesCell,w]
  ipra_rw [rectangle_body_at,mix_matrix_at] using [subst_keepPath,subst_multiply]

theorem series_cell_live (p D I M x W N R k r i t : PTm n)
    (h : Γ ⊢[PRAAx] neg (seriesCell p D I M x W N R k r i t ≐ scalarZero)) :
    let w := mixWidth M R i
    let y := mixPiece M x W N R i k (quo t w) (rem t w)
    Γ ⊢[PRAAx] lt (quo t w) (succ N) ⋏ lt (rem t w) w ⋏ residue p D I i ≐ r ⋏
      seriesCell p D I M x W N R k r i t ≐ multiply (TerminalJetExponential.scalar p D I i) y ⋏
      neg (y ≐ scalarZero) := by
  intro w y
  have a := series_cell_code (Γ := Γ) p D I M x W N R k r i t
  ipra_cases (lt_or_le t (succ N*w)) as [low,high] with [a,h]
  · have e := a.eqTrans (select_one _ _ _ (Totatives.sg_lt low))
    have b := rectangle_bounds _ _ _ low
    refine .andI b.andE₁ (.andI b.andE₂ ?_)
    ipra_cases (eq_or_ne (residue p D I i) r) as [ok,bad] with [e,h]
    · have f := e.eqTrans (multiply_congr (select_one _ _ _ (eqb_of_eq ok)) (.eqRefl _))
      exact .andI ok (.andI f (.impI (h.wk.impE (f.wk.eqTrans
        ((multiply_congr (.eqRefl _) Prf.hyp0).eqTrans (multiply_zero_right _))))))
    exact .botE _ (h.impE (e.eqTrans ((multiply_congr (select_zero _ _ _ (eqb_of_ne bad))
      (.eqRefl _)).eqTrans (multiply_zero_left _))))
  exact .botE _ (h.impE (a.eqTrans (select_zero _ _ _ (Totatives.sg_le high))))

theorem mixed_live (p N A J B m W R i k d t : PTm n)
    (h : Γ ⊢[PRAAx] neg
      (mixPiece (xiChoices p N J m) (xiRowsData p N A J B m) W N R i k d t ≐ scalarZero)) :
    let z := xiOuterTerm p N A J B m R i (monus k d) t
    Γ ⊢[PRAAx] le d k ⋏
      mixPiece (xiChoices p N J m) (xiRowsData p N A J B m) W N R i k d t ≐
        multiply (entry W d) z ⋏ neg (z ≐ scalarZero) := by
  intro z
  ipra_cases (lt_or_le k d) as [high,low] with [h]
  · exact .botE _ (h.impE ((multiply_congr (select_zero _ _ _
      (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 high.wk)))) (.eqRefl _)).eqTrans (multiply_zero_left _)))
  exact .andI low (.andI (multiply_congr (select_one _ _ _ (eqb_of_eq low)) (.eqRefl _))
    (.impI (h.wk.impE ((multiply_congr (.eqRefl _) Prf.hyp0).eqTrans (multiply_zero_right _)))))

#print axioms rectangle_bounds
#print axioms series_cell_code
#print axioms series_cell_live
#print axioms mixed_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
