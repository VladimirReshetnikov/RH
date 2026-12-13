import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

/-! Compute a common spacing bound and a growth bound from the
unit column of the rational action. They are independent of both
the later sample grid and the extension of the trace table. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open ComplexLogarithmRemainder (normSq normSq_eval)
open GaussianRationalRowSpan (columnData)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalGaussianEmbedding (native embed_represents)
open RationalArgmin (denominator_positive)
open RationalFiniteSum (denominator denominatorBody)
open private reduced integral_factor from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

def scalar (x : PTm n) := zabs (numeratorOf x)
def coefficient : PTm 2 := cell (var 1) (var 0) zero
def weight : PTm 2 := scalar coefficient
def height (Z m : PTm n) := ap2 (sumF weight) m Z
def spacing (Z m : PTm n) := denominator coefficient m Z
def demand (Z m : PTm n) := succ ((m*height Z m + one)*(spacing Z m*spacing Z m))

ipra_subst scalar [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs]
ipra_subst height
ipra_subst spacing
ipra_subst demand

theorem bound (x : PTm n) :
    Γ ⊢[PRAAx] bounded (embed x) (scalar x) one := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf x)) ≐ scalar x*scalar x := by
    unfold scalar
    apply deriveNat
    rw [normSq_eval,zabs_sq]
    simp only [native,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  refine (GaussianRationalMetric.bounded_iff _ _ _ _ _ (denominator_positive x)
    (le_refl one) (embed_represents x)).iffMpr ?_
  ipra_rw [e]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (scalar x*scalar x)
    (Common.one_le_mul _ _ (denominator_positive x) (denominator_positive x)))

theorem height_bound (Z m : PTm n) :
    Γ ⊢[PRAAx] small (read Z m) m (height Z m) := by
  unfold small
  ipra_enter [hj]
  ipra_scope j sh Δ shifting [Z,m]
  have e : Δ ⊢[PRAAx] inst2 weight j Z' ≐ scalar (cell Z' j zero) := by
    ipra_eval [weight,coefficient]
  exact bound_congr (column_at Z' m' j hj).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one (le_congr e (.eqRefl _) (term_le_sum weight hj)) (bound _))

private theorem factor_bound (T Z m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (denominatorOf (RationalFiniteSum.term columnBody j
      (columnData Z (entry (hankel T m) i) zero))) (denominatorOf (RationalFiniteSum.term coefficient j Z)) := by
  have e : Γ ⊢[PRAAx] cell (hankel T m) i j ≐ trace T (i+j) := by
    refine (GaussianRationalFiberVandermonde.table_lookup TerminalTraceRecovery.hankelBody m m T i j hi hj).eqTrans ?_
    ipra_eval [TerminalTraceRecovery.hankelBody]
  have f := (column_body_at Z (entry (hankel T m) i) zero j).eqTrans
    (RationalAlgebra.multiply_congr e (.eqRefl _))
  have c : Γ ⊢[PRAAx] RationalFiniteSum.term coefficient j Z ≐ cell Z j zero := by
    unfold RationalFiniteSum.term
    ipra_eval [coefficient]
  exact le_congr (congrSucc (congrSnd f.eqSymm)) (congrSucc (congrSnd c.eqSymm))
    (integral_factor _ _ (congrSucc (snd_pair _ _)))

theorem spacing_bound (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (denominatorOf (exactMoment T Z m i)) (spacing Z m) := by
  let x := columnData Z (entry (hankel T m) i) zero
  have u := product_cell (hankel T m) Z m i zero hi (le_trans (Common.one_le_succ _) hi)
  refine le_congr (congrSucc (congrSnd u.eqSymm)) (.eqRefl _) (le_trans
    (reduced _ _ (RationalFiniteSum.denominator_positive columnBody m x)) ?_)
  refine SumTactics.prod_le_params (denominatorBody columnBody) (denominatorBody coefficient) x Z m ?_
  unfold x
  ipra_enter [hj] with [hi]
  exact factor_bound _ _ _ _ _ hi hj

#print axioms height_bound
#print axioms spacing_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
