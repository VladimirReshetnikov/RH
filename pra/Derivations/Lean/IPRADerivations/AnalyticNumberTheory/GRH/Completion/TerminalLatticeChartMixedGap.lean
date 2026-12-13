import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

/-! A mixed moment need only be integral at the prime being tested.
A nearby rational of bounded prime-to-p denominator determines a
canonical moment once the product of both denominator bounds has
been paid. -/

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
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalValueEquality (recode_eq_iff_difference_zero)
open GaussianTranslatedNonconstant (recode_eq)
open RationalArithmetic (add_guard product_denominator_positive)
open RationalGaussianEmbedding (embed_add embed_negative embed_canonical embed_zero scalarZero)
open RationalArgmin (denominator_positive)
open RationalNormalForm (wellFormed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open private reduced from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing

def difference (x y : PTm n) := RationalArithmetic.add x (RationalArithmetic.negative y)

private theorem delta (x y : PTm n) :
    Γ ⊢[PRAAx] embed (difference x y) ≐ qsub (embed x) (embed y) :=
  (embed_add _ _).eqTrans (qadd_congr (.eqRefl _) (embed_negative y))

theorem denominator_bound (x y : PTm n) :
    Γ ⊢[PRAAx] le (denominatorOf (difference x y)) (denominatorOf x * denominatorOf y) :=
  le_trans (reduced _ _ (product_denominator_positive x (RationalArithmetic.negative y)))
    (mul_le_mul_left _ (reduced _ _ (denominator_positive y)))

theorem unique (x y M D : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] wellFormed y)
    (h : Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) M D)
    (pay : Γ ⊢[PRAAx] lt (M * (denominatorOf x * denominatorOf y)) D) :
    Γ ⊢[PRAAx] x ≐ y := by
  have a := TerminalLatticeChart.exact_small (difference x y) M D (add_guard _ _)
    (bound_congr (delta x y).eqSymm (.eqRefl _) (.eqRefl _) h)
    (lt_of_le_of_lt (mul_le_mul_left _ (denominator_bound x y)) pay)
  have b := (delta x y).eqSymm.eqTrans ((embed_congr a).eqTrans embed_zero)
  have e := (recode_eq_iff_difference_zero _ _).iffMpr b
  exact canonical_equal_of_embedding x y hx hy
    ((recode_eq _ (embed_canonical x)).eqSymm.eqTrans (e.eqTrans (recode_eq _ (embed_canonical y))))

def nearby (p z R D : PTm n) := Fm.ex (wellFormed (var 0) ⋏ integral (Syn.shift p) (var 0) ⋏
  le (denominatorOf (var 0)) (Syn.shift R) ⋏
  distanceBounded (Syn.shift z) (embed (var 0)) one (Syn.shift D))
ipra_subst nearby [Syn.subst_shift,Syn.shift_subst,RationalDeterminantPrimeIntegral.subst_integral]

theorem integral_of_nearby (p x z M R D : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x)
    (hr : Γ ⊢[PRAAx] le (denominatorOf x) R)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed x) M D)
    (pay : Γ ⊢[PRAAx] lt ((M+one)*(R*R)) D) (w : Γ ⊢[PRAAx] nearby p z R D) :
    Γ ⊢[PRAAx] integral p x := by
  have hD := le_trans (Common.one_le_succ _) pay
  have f := distance_symmetric _ _ _ _ hD h
  unfold nearby at w
  ipra_obtain a := w with [hx,hr,pay,hD,f] using [RationalDeterminantPrimeIntegral.subst_integral]
  have u := distance_triangle_same _ _ _ _ _ _ hD f a.andE₂.andE₂.andE₂
  have e := unique _ _ _ _ hx a.andE₁ u (lt_of_le_of_lt
    (mul_le_mul_left _ (Common.mul_le_mul hr a.andE₂.andE₂.andE₁)) pay)
  exact TerminalLocalCoefficient.transfer _ e a.andE₂.andE₁

#print axioms unique
#print axioms integral_of_nearby

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
