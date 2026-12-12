import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotMoments

/-! A single scalar denominator can be spent once, outside every
power. Read the resulting observations in the monic quotient. -/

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
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearing (p v m : PTm n) := diagonal (ratio p v zero) m
ipra_subst clearing

private theorem scalar (x m : PTm n) :
    Γ ⊢[PRAAx] same (lift (diagonal x m) m) (scaleMatrix x m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_lift,subst_diagonal,subst_scaleMatrix]
  ipra_scope [i,j] sh Δ shifting [x,m]
  refine (TerminalLocalDiagonal.lookup x' m' i j hi hj).eqTrans
    (Prf.eqTrans ?_ (TerminalIndexedScale.entry _ _ _ _ hi hj).eqSymm)
  ipra_by_cases e : i ≐ j with *
  · exact (embed_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans
      ((qmul_congr (delta_equal _ _ e) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))).eqSymm
  · exact ((embed_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans embed_zero).eqTrans
      ((qmul_congr (delta_unequal _ _ e) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

theorem scalar_read (p F G X m a b v j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated p F G X m a b) :
    Γ ⊢[PRAAx] same (lift (product (clearing p v m) (walk X (unit m) m j) m) m)
      (TerminalIndexedAction.power F G m (clock p a b v j) j) m := by
  have u := all_agree _ _ _ _ _ _ _ j hp hm len hf hx
  unfold TerminalLatticeSpan.agrees TerminalIndexedRelation.term at u
  have k : Γ ⊢[PRAAx] j*one ≐ j := by ipra_ring
  ipra_rw [k] at u using [subst_same,TerminalIndexedAction.subst_power]
  have t := compose (scalar (ratio p v zero) m) u
  have e := TerminalIndexedScale.commute (Γ := Γ) (embed (ratio p v zero))
    (TerminalIndexedAction.power F G m (clock p a b zero j) j) m
  have w := TerminalIndexedPowers.scaled F G m (clock p a b zero j) (ratio p v zero)
    (clock p a b v j) j hm len hf (TerminalIndexedClearing.ratio_step p a b v j hp)
  unfold TerminalIndexedPowers.scale at w
  have y := trans e w
  unfold scaleMatrix at t
  have z := trans t y
  exact trans (lift_product (clearing p v m) (walk X (unit m) m j) m) z

#print axioms scalar_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
