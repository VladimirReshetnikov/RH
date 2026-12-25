import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.SparseEulerRows
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNumerator

/-! Divisibility of a rational different coefficient. The Euler term
and the term removed by monic division each carry the factor r.
A difference of explicit integer multiples supplies the integral
quotient of the resulting row. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPolynomialMonicCompanion (rowShape values_lookup)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalEulerDerivative (eulerCoefficients)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
open GaussianRationalNaturalScale (natScale natScale_multiply natScale_congr natScale_sub)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply negative)
open RationalGaussianEmbedding (embed scalarZero embed_add embed_negative)
open RationalBivariateGaussianEmbedding (monicValues monic_value_at)
open CyclotomicRowsConstantBridge (monicList rowList)
open CyclotomicRowsEulerRows (single_row_value differentRows monic_rational_integer)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integer_add integer_negative integer_multiply integer_natCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem difference_dvd (x y a r t u : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one)
    (ha : Γ ⊢[PRAAx] embed y ≐ a)
    (h : Γ ⊢[PRAAx] embed x ≐
      qsub (natScale r (natScale t a)) (natScale r (natScale u a))) :
    Γ ⊢[PRAAx] dvd r (zabs (numeratorOf x)) := by
  let v (j : PTm n) := multiply (natCode j) y
  have int (j : PTm n) : Γ ⊢[PRAAx] denominatorOf (v j) ≐ one :=
    integer_multiply _ _ (integer_natCode _) hy
  have val (j : PTm n) : Γ ⊢[PRAAx] embed (v j) ≐ natScale j a :=
    (embed_scale j y).eqTrans (natScale_congr (.eqRefl _) ha)
  have dv : Γ ⊢[PRAAx] embed (RationalArithmetic.add (v t) (negative (v u))) ≐
      qsub (natScale t a) (natScale u a) :=
    (embed_add _ _).eqTrans ((qadd_congr (.eqRefl _) (embed_negative _)).eqTrans
      (qsub_congr (val _) (val _)))
  exact numerator_dvd _ _ _ hr (integer_add _ _ (int t) (integer_negative _ (int u)))
    (h.eqTrans ((natScale_sub _ _ _).eqTrans (natScale_congr (.eqRefl _) dv.eqSymm)))

theorem different_dvd (F f r u i : PTm n)
    (shape : Γ ⊢[PRAAx] rowShape F f zero) (ints : Γ ⊢[PRAAx] integerRows F f zero)
    (hi : Γ ⊢[PRAAx] lt i f) (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] f ≐ r*u)
    (support : Γ ⊢[PRAAx] (neg (rem (succ i) r ≐ zero) ⟶
      recode (entry (monicList F f) (succ i)) ≐ qzero))
    (h : Γ ⊢[PRAAx] entry (rowList (differentRows F f) f) i ≐
      qsub (entry (eulerCoefficients (monicList F f) f) (succ i))
        (natScale f (entry (monicList F f) (succ i)))) :
    Γ ⊢[PRAAx] dvd r (zabs (numeratorOf (entry (entry (differentRows F f) i) zero))) := by
  have hit : Γ ⊢[PRAAx] lt (succ i) (succ f) := Common.lt_succ_of_le hi
  have a := monic_value_at F f zero scalarZero (succ i) shape hit
  have b : Γ ⊢[PRAAx] entry (rowList (differentRows F f) f) i ≐
      embed (entry (entry (differentRows F f) i) zero) :=
    (values_lookup _ _ _ _ hi).eqTrans (single_row_value _ _ _ _ hi)
  refine difference_dvd _ _ _ r (weight u r (succ i)) u hr
    (monic_rational_integer _ _ _ shape ints hit) a ?_
  exact b.eqSymm.eqTrans (h.eqTrans
    (qsub_congr (euler_multiple _ _ _ _ _ hd hr hi support)
      ((natScale_congr hd (.eqRefl _)).eqTrans (natScale_multiply _ _ _).eqSymm)))

#print axioms different_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
