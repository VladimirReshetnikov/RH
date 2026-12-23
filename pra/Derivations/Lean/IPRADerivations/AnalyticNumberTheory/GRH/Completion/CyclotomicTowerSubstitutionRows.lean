import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionEuler
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsEulerRows

/-! An explicit integer quotient for every rational Euler row of a
monic polynomial supported at multiples of r. Both sides of the
multiplication identity are normalized scalar codes. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr)
open RationalSupMetric (denominatorOf)
open RationalArithmetic (multiply multiply_guard)
open RationalNormalForm (normalize_fixed_point)
open RationalGaussianEmbedding (embed scalarZero embed_multiply scalar_recode_equal rational_equal_of_embed)
open RationalBivariateGaussianEmbedding (monicValues monic_value_at)
open GaussianExponentialRealPartMajorant (embed_natural)
open CyclotomicRowsConstantBridge (monicList)
open CyclotomicRowsEulerRows (eulerRows euler_row_entry monic_rational_integer)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integer_multiply integer_natCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowQuotient (P e f r i : PTm n) :=
  multiply (natCode (weight f r i)) (entry (monicValues P e scalarZero) i)

ipra_subst rowQuotient

theorem row_quotient_integer (P e f r i : PTm n)
    (shape : Γ ⊢[PRAAx] rowShape P e zero) (ints : Γ ⊢[PRAAx] integerRows P e zero)
    (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] denominatorOf (rowQuotient P e f r i) ≐ one :=
  integer_multiply _ _ (integer_natCode _) (monic_rational_integer _ _ _ shape ints (Common.lt_succ_of_le hi))

private theorem scale_embed (k x : PTm n) :
    Γ ⊢[PRAAx] embed (multiply (natCode k) x) ≐ natScale k (embed x) :=
  (embed_multiply _ _).eqTrans ((qmul_congr (embed_natural k) (.eqRefl _)).eqTrans
    (natScale_as_product _ _).eqSymm)

private theorem scalar_products {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] embed (multiply a b) ≐ embed (multiply c d)) :
    Γ ⊢[PRAAx] multiply a b ≐ multiply c d :=
  (normalize_fixed_point _ (multiply_guard _ _)).eqSymm.eqTrans
    ((scalar_recode_equal _ _ (rational_equal_of_embed _ _ h)).eqTrans
      (normalize_fixed_point _ (multiply_guard _ _)))

theorem row_multiple (P e f r i : PTm n)
    (shape : Γ ⊢[PRAAx] rowShape P e zero)
    (hd : Γ ⊢[PRAAx] e ≐ r*f) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] le i e)
    (support : Γ ⊢[PRAAx] (neg (rem i r ≐ zero) ⟶ recode (entry (monicList P e) i) ≐ qzero)) :
    Γ ⊢[PRAAx] entry (entry (eulerRows P e) i) zero ≐ multiply (natCode r) (rowQuotient P e f r i) := by
  have j := Common.lt_succ_of_le hi
  have a := monic_value_at P e zero scalarZero i shape j
  refine (euler_row_entry _ _ _ _ j (.eqRefl _)).eqTrans (scalar_products ?_)
  refine (scale_embed _ _).eqTrans (Prf.eqTrans ?_ (scale_embed _ _).eqSymm)
  refine (natScale_congr (.eqRefl _) a).eqTrans ((euler_scale _ _ _ _ _ hd hr hi support).eqTrans ?_)
  exact natScale_congr (.eqRefl _) ((natScale_congr (.eqRefl _) a.eqSymm).eqTrans
    (scale_embed _ _).eqSymm)

#print axioms row_quotient_integer
#print axioms row_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
