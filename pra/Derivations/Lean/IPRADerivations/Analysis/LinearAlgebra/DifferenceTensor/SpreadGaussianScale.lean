import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant
import IPRADerivations.Core.ProdLemmas

/-! Clear an entire Gaussian-rational coefficient vector at one
positive scale. The resulting coordinates are signed integer codes.
Both the supplied vector and its canonical recoding retain the same
numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SpreadGaussianScale

open_ipra
open GaussianRationalL1 (rawDen rawGaussian raw_represents subst_rawDen subst_rawGaussian)
open GaussianRationalHorner
  (represents represents_congr represents_rescale canonical_unique qzero zero_represents)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianTranslatedNonconstant (recode recode_represents recode_canonical)
open ComplexLogarithmRemainder (scale subst_scale zeroCode)
open GaussianRootAlgebra (equal equal_refl)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor : PTm 2 := GaussianRationalNormalization.denominatorBody

def denominator (N x : PTm n) := ap2 (prodF factor) N x

def numerator (N x j : PTm n) :=
  let q := entry x j
  scale (quo (denominator N x) (rawDen q)) (rawGaussian q)

ipra_subst denominator
ipra_subst numerator

theorem factor_at (i x : PTm n) : inst2 factor i x = rawDen (entry x i) :=
  GaussianRationalNormalization.denominatorBody_at i x

theorem positive (N x : PTm n) : Γ ⊢[PRAAx] le one (denominator N x) :=
  GaussianRationalNormalization.prefix_denominator_positive N x

theorem factorization (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] denominator N x ≐ rawDen (entry x j)*quo (denominator N x) (rawDen (entry x j)) :=
  GaussianRationalNormalization.prefix_denominator_clears N x j hj

theorem value (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] represents (entry x j) (numerator N x j) (denominator N x) :=
  represents_congr (.eqRefl _) (equal_refl _) (factorization N x j hj).eqSymm
    (represents_rescale _ _ _ _ (raw_represents _))

theorem zero_of_numerator (N x j : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (hv : Γ ⊢[PRAAx] equal (numerator N x j) zeroCode) :
    Γ ⊢[PRAAx] recode (entry x j) ≐ qzero := by
  refine canonical_unique _ _ _ _ (recode_canonical _) qzero_canonical
    (positive N x) ?_ (zero_represents _)
  exact represents_congr (.eqRefl _) hv (factorization N x j hj).eqSymm
    (represents_rescale _ _ _ _ (recode_represents _))

#print axioms value
#print axioms zero_of_numerator

end LeanProofs.IPRA.Analysis.SpreadGaussianScale
