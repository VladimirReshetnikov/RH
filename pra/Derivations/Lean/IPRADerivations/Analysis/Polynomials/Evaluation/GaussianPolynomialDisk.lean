import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Core.BinderTactics

/-! Caps on concentric disks and canonical coefficients of translated polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialDisk

open_ipra
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalTranslation (translated translated_coefficient_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def canonicalCoefficients (C d J : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶ canonical (coefficient (Syn.shift C) (Syn.shift d) (var 0)))
ipra_subst canonicalCoefficients [Syn.shift_subst,Syn.subst_shift]

theorem canonical_at (C d J j : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients C d J)
    (hj : Γ ⊢[PRAAx] lt j J) : Γ ⊢[PRAAx] canonical (coefficient C d j) := by
  ipra_elim h at j with [hj] using [canonicalCoefficients]

/-- `|P(w)| ≤ A/D` for every `w` with `|w| ≤ R/S`. -/
def diskCap (P R S A D : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    bounded (evaluate (Syn.shift P) (var 0)) (Syn.shift A) (Syn.shift D))
ipra_subst diskCap [Syn.shift_subst,Syn.subst_shift]

theorem disk_cap_at (P R S A D w : PTm n) (h : Γ ⊢[PRAAx] diskCap P R S A D)
    (hw : Γ ⊢[PRAAx] bounded w R S) : Γ ⊢[PRAAx] bounded (evaluate P w) A D := by
  ipra_elim h at w with [hw] using [diskCap]

/-! ### Properties of one exact translation -/

theorem translated_canonical_coefficients (P N σ d J : PTm n) (hN : Γ ⊢[PRAAx] N ≐ d) :
    Γ ⊢[PRAAx] canonicalCoefficients (translated P N σ) d J := by
  unfold canonicalCoefficients
  ipra_enter [hin] with [hN]
  exact translated_coefficient_canonical _ _ _ _ (le_congr (.eqRefl _) hN.eqSymm (Common.monus_le_self _ _))

/-- A cap on the disk of radius `R` gives the same cap on the disk of radius `R' ≤ R`. -/
theorem disk_cap_mono (C R R' B : PTm n) (hR : Γ ⊢[PRAAx] le R' R)
    (cap : Γ ⊢[PRAAx] diskCap C R one B one) : Γ ⊢[PRAAx] diskCap C R' one B one := by
  unfold diskCap; ipra_enter [hw] with [hR,cap] using [subst_diskCap]
  exact disk_cap_at _ _ _ _ _ _ cap (bounded_radius_mono_one hR hw)

#print axioms disk_cap_mono
#print axioms translated_canonical_coefficients

end LeanProofs.IPRA.Analysis.GaussianPolynomialDisk
