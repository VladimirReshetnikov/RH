import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! # Heights and common denominators of rational columns

An integer multiple of a rational entry has reduced denominator dividing
the original denominator. This divisibility is preserved by multiplying
the factor denominators and reducing the final sum. For the first column
we also bound every radius by the sum of the absolute numerators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnBudget

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalRowSpan (columnData)
open RationalArgmin (denominator_positive)
open RationalFiniteSum (term denominator)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at combinationAt)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_dvd (Z R c i z : PTm n)
    (a : Γ ⊢[PRAAx] denominatorOf (entry R i) ≐ one) (b : Γ ⊢[PRAAx] cell Z i c ≐ z) :
    Γ ⊢[PRAAx] dvd (denominatorOf (term columnBody i (columnData Z R c))) (denominatorOf z) := by
  have e := (column_body_at Z R c i).eqTrans (RationalAlgebra.multiply_congr (.eqRefl _) b)
  exact dvd_congr_left (congrSucc (congrSnd e.eqSymm))
    (RationalSignedCommonDenominator.integer_mul_denominator_dvd _ _ a)

/-- For any integer row, the reduced denominator of its dot product divides
the product of the original column denominators. The column can be given
by any list program with the prescribed entries. -/
theorem dot_dvd (B : PTm 2) (m y : PTm n) {Z R c v : PTm n}
    (value : Γ ⊢[PRAAx] v ≐ combinationAt Z m R c)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      (denominatorOf (entry (Syn.shift R) (var 0)) ≐ one ⋏
       cell (Syn.shift Z) (var 0) (Syn.shift c) ≐ term B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] dvd (denominatorOf v) (denominator B m y) := by
  refine dvd_congr_left (congrSucc (congrSnd value.eqSymm))
    (RationalSignedCommonDenominator.sum_dvd columnBody B m (columnData Z R c) y ?_)
  ipra_enter [hi]
  have h := rows.allOpen.wk.impE hi
  exact factor_dvd _ _ _ _ _ h.andE₁ h.andE₂

#print axioms dot_dvd

def scalar (x : PTm n) := zabs (numeratorOf x)
def coefficient : PTm 2 := cell (var 1) (var 0) zero
def weight : PTm 2 := scalar coefficient
def height (Z m : PTm n) := ap2 (sumF weight) m Z
def spacing (Z m : PTm n) := denominator coefficient m Z

ipra_subst scalar [LeanProofs.IPRA.Foundations.GapDecision.subst_zabs]
ipra_subst height
ipra_subst spacing

theorem coefficient_at (Z j : PTm n) : Γ ⊢[PRAAx] term coefficient j Z ≐ cell Z j zero := by
  unfold term
  ipra_eval [coefficient]

theorem bound (x : PTm n) : Γ ⊢[PRAAx] bounded (embed x) (scalar x) one :=
  (bounded_embed_iff x (scalar x) (le_refl one)).iffMpr
    (mul_le_mul_left _ (denominator_positive x))

theorem height_at (Z m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (embed (cell Z j zero)) (height Z m) one := by
  have e : Γ ⊢[PRAAx] inst2 weight j Z ≐ scalar (cell Z j zero) := by
    ipra_eval [weight,coefficient]
  exact GaussianCoefficientNameBounds.bounded_radius_mono_one
    (le_congr e (.eqRefl _) (term_le_sum weight hj)) (bound _)

#print axioms factor_dvd
#print axioms height_at

end LeanProofs.IPRA.Analysis.RationalColumnBudget
