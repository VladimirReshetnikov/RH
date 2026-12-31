import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCodes
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFamilyDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # One positive clearing factor for every local matrix of a point

Any multiple of the common denominator through the cutoff clears
the entire family, including the identity outside its support. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity rectTests integer_of_rectTests)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (subst_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMatrixDenominator

theorem integer_multiple {A m r c : PTm n} (hd : Γ ⊢[PRAAx] dvd (clear A m r) c) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode c) A m r) m r := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [hd] using [rectTests,subst_prime,subst_integralRect,
    subst_scaleMat,subst_natCode,subst_dvd,subst_clear]
  exact integral_multiple hp hd

#print axioms integer_multiple

end RationalMatrixDenominator

namespace RationalDoubleCoset

open RationalMatrixDenominator (family subst_family family_positive family_dvd integer_multiple)

theorem point_cleared_multiple (L : PTm 2) (m D t p : PTm n) {c : PTm n}
    (hd : Γ ⊢[PRAAx] dvd (family L m D t) c) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode c) (point L p D m t) m m) m m := by
  ipra_rcases lt_or_le D p as gt | low with [hd]
  · ipra_rw [point_gt L p D m t gt] using [subst_integerRect,subst_scaleMat]
    exact RationalImageTransport.integer_scale c (integer_identity m)
  ipra_rw [point_le L p D m t low] using [subst_integerRect,subst_scaleMat]
  exact integer_multiple (dvd_trans_all (family_dvd L m D t p low) hd)

theorem point_cleared (L : PTm 2) (m D t p : PTm n) :
    let c := family L m D t
    Γ ⊢[PRAAx] le one c ⋏ integerRect (scaleMat (natCode c) (point L p D m t) m m) m m :=
  .andI (family_positive L m D t) (point_cleared_multiple L m D t p (dvd_refl _))

def codeScale (m i : PTm n) := family codeRows m (fstT i) (sndT i)

ipra_subst codeScale [subst_family,subst_fstT,subst_sndT]

theorem code_cleared (m i p : PTm n) :
    let A := point codeRows p (fstT i) m (sndT i)
    Γ ⊢[PRAAx] le one (codeScale m i) ⋏ integerRect (scaleMat (natCode (codeScale m i)) A m m) m m :=
  point_cleared codeRows m (fstT i) (sndT i) p

#print axioms point_cleared_multiple
#print axioms point_cleared
#print axioms subst_codeScale
#print axioms code_cleared

end RationalDoubleCoset
end LeanProofs.IPRA.Analysis
