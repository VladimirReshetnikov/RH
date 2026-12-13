import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortWord

/-! Write the convolution with a polynomial minor as a sum over
its permutation words, with the split of the degree summed inside. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at rowFirst columnFirst fubini)
open GaussianRationalHorner (qzero qmul subst_qmul)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalDegreeConvolution (degreeConvolution degreeTerm)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open SourceCoefficientReductionSemiMinorCells (minor_coefficient_words)
open TerminalFillingPolynomialMinor (horizon polynomialMinor signedBody signed_body_at
  signedWordsAtDegree subst_polynomialMinor subst_horizon)
open private degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packet (P N E b m e : PTm n) := pairT (pairT P N) (pairT (pairT E b) (pairT m e))

def body : PTm 3 :=
  let p := fstT (var 2)
  let z := sndT (var 2)
  piece (fstT p) (sndT p) (fstT (fstT z)) (sndT (fstT z))
    (fstT (sndT z)) (sndT (sndT z)) (var 0) (var 1)

ipra_subst packet

theorem body_at (P N E b m e i t : PTm n) :
    Γ ⊢[PRAAx] inst3 body i t (packet P N E b m e) ≐ piece P N E b m e i t := by
  ipra_eval [body,packet,subst_piece]

theorem split_sum (P N E b m e i : PTm n) :
    Γ ⊢[PRAAx] row body i (count m) (packet P N E b m e) ≐
      qmul (cut P N e i) (signedWordsAtDegree E b m (monus e i)) := by
  refine Prf.eqTrans ?_ (sum_multiply signedBody (cut P N e i) (count m)
    (pairT E (pairT b (pairT m (monus e i)))))
  unfold row
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_packet,subst_cut,subst_count]
  rw [← GaussianRationalFubini.row_body_at]
  ipra_scope t sh Δ shifting [P,N,E,b,m,e,i]
  exact (row_entry body i' t (packet P' N' E' b' m' e')).eqTrans
    ((body_at P' N' E' b' m' e' i' t).eqTrans
      ((qmul_congr (.eqRefl _) (signed_body_at E' b' m' t (monus e' i')).eqSymm).eqTrans
        (multiply_body_at signedBody (cut P' N' e' i') t _).eqSymm))

theorem split_at (P N E b m e i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    let L := TerminalFillingPolynomialMinor.horizon E b m
    Γ ⊢[PRAAx] degreeTerm P (polynomialMinor E b m L) N (m*L) e i ≐
      row body i (count m) (packet P N E b m e) := by
  intro L
  refine Prf.eqTrans ?_ (split_sum P N E b m e i).eqSymm
  ipra_cases lt_or_le e i as [out,inside] with [hi]
  · exact (term_after _ _ _ _ _ _ out).eqTrans
      ((qmul_congr (cut_after _ _ _ _ out) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm
  · exact (term_inside _ _ _ _ _ _ inside).eqTrans
      (qmul_congr ((exponent_inside P N i hi).eqSymm.eqTrans (cut_inside _ _ _ _ inside).eqSymm)
        (minor_coefficient_words _ _ _ _))

theorem expand (P N E b m e : PTm n) :
    let L := TerminalFillingPolynomialMinor.horizon E b m
    Γ ⊢[PRAAx] degreeConvolution P (polynomialMinor E b m L) N (m*L) e ≐
      columnFirst body (succ N) (count m) (packet P N E b m e) := by
  intro L
  refine Prf.eqTrans ?_ (GaussianRationalFubini.fubini body (succ N) (count m) (packet P N E b m e))
  unfold degreeConvolution rowFirst L
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_polynomialMinor,TerminalFillingPolynomialMinor.subst_horizon,subst_count,subst_packet,
    GaussianRationalLowCoefficientConvolution.subst_data]
  rw [← GaussianRationalFubini.row_sum_body_at]
  ipra_scope i sh Δ shifting [P,N,E,b,m,e]
  let M := TerminalFillingPolynomialMinor.horizon E' b' m'
  exact (degree_body_at P' (polynomialMinor E' b' m' M) N' (m'*M) e' i).eqTrans
    ((split_at P' N' E' b' m' e' i (Order.le_of_lt_succ hi)).eqTrans
      (row_sum_at body i (count m') (packet P' N' E' b' m' e')).eqSymm)

#print axioms body_at
#print axioms split_sum
#print axioms split_at
#print axioms expand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
