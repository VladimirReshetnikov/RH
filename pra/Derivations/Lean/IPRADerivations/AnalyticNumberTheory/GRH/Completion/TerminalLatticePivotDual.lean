import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotDigits

/-! An integral observation matrix with nonzero determinant admits a
left inverse after multiplication by a single prime power. Use the
numerator valuation so the loss is a natural term. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed embed_multiply embed_congr embed_zero embed_canonical)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul symm trans compose refl lift_product subst_lift subst_same)
open TerminalIndexedRatio (clock subst_clock)
open TerminalLatticeSpan (generated subst_generated all_agree)
open TerminalLocalDiagonal (diagonal subst_diagonal)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry subst_multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalMatrixProductDeterminant (product_cell)
open TerminalLocalRemainder (iterate shape subst_iterate)
open TerminalLocalCompanion (rows subst_rows)
open TerminalLatticeChart (cost left divide covered cancel integral_left left_eq divide_integral)
open TerminalIndexSplit (dilate dilate_lift integral_dilate)
open TerminalIndexedMatrix (assoc)
open TerminalIndexedColumn (first restrict join)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPrimeValuation (value_ratio)
open private scalar from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotScalar
variable {n : ℕ} {Γ : List (Fm PTm n)}

def loss (p C m : PTm n) := (value p (cost C m)).pos
def multiplier (p C m : PTm n) := divide (ratio p (loss p C m) zero) (cost C m)
def back (p C m : PTm n) := dilate (multiplier p C m) (left C m) m

ipra_subst loss [TerminalLatticeChart.subst_cost]

private theorem enough (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] covered p d (ratio p (value p d).pos zero) := by
  have h := value_ratio p (value p d).pos zero hp
  have b : Γ ⊢[PRAAx] zle (value p d) (ZT.ofNat (value p d).pos) := by
    change Γ ⊢[PRAAx] le ((value p d).pos + zero) ((value p d).pos + (value p d).neg)
    ipra_le sl (zero_le (value p d).neg)
  have t : Γ ⊢[PRAAx] zle (value p d) (value p (ratio p (value p d).pos zero)) := by
    exact PolynomialBisection.zle_congr rfl (ZT.toZ_eq h.andE₂).symm b
  exact .impI t.wk

private theorem canonical (p v : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] wellFormed (ratio p v zero) :=
  normalize_well_formed _ _ (pw_one_le (le_trans (le_succ_self one) hp.andE₁) _)

theorem dual (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hc : Γ ⊢[PRAAx] integralMatrix p C m) :
    Γ ⊢[PRAAx] integralMatrix p (back p C m) m ⋏
      same (mul (lift (back p C m) m) (lift C m) m)
        (lift (clearing p (loss p C m) m) m) m := by
  let d := cost C m
  let u := multiplier p C m
  let z := ratio p (loss p C m) zero
  have hz : Γ ⊢[PRAAx] wellFormed z := canonical _ _ hp
  have hu : Γ ⊢[PRAAx] integral p u := divide_integral p d z hp hn hz (enough p d hp)
  refine .andI (integral_dilate _ _ _ _ hp hu (integral_left _ _ _ hp hn hc)) ?_
  have e : Γ ⊢[PRAAx] same (mul (lift (left C m) m) (lift C m) m) (scaleMatrix d m) m :=
    left_eq _ _ _ hp hn
  have a := compose (dilate_lift u (left C m) m) (refl (Γ := Γ) (lift C m) m)
  have b := trans a (assoc (scaleMatrix u m) (lift (left C m) m) (lift C m) m)
  have t := trans b (compose (refl _ _) e)
  have w := (GaussianRationalPowerAlgebra.qmul_commutative (Γ := Γ) (embed u) (embed d)).eqTrans
    ((embed_multiply d u).eqSymm.eqTrans (embed_congr (cancel z d hn hz)))
  exact trans t (trans (TerminalIndexedScale.combine _ _ _ m w) (symm (scalar z m)))

#print axioms dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
