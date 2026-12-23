import IPRADerivations.Algebra.FiniteSeries.MapFourier
import IPRADerivations.Algebra.FiniteSeries.MapMatrixRows
import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScalarJets
import IPRADerivations.Foundations.SequenceImageRows

/-! # Mapping a repeated Fourier table and its linear forms

Only the generator and the common scalar need to match. All copies,
including the zero cells between copies, are transported together.
The number of copies can be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceImageArray

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q F R S p J r s x Z Y a b : PTm n}

/-- The target table can use any provably equal representative of the image root. -/
theorem array_image_fourier_copies (f : PTm 2) (Q H K w : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (scal : Γ ⊢[PRAAx] homScale f q F p J x a b)
    (image : Γ ⊢[PRAAx] inst2 f Z x ≐ Y) :
    Γ ⊢[PRAAx] arrayImage f
      (copyMatrix q F Q H w (fourierTable q F R S Q H Z K a))
      (copyMatrix p J Q H w (fourierTable p J r s Q H Y K b)) x (w*H) (Q*w) := by
  ipra_rw [← image] using [subst_arrayImage,subst_copyMatrix,subst_fourierTable]
  unfold arrayImage
  ipra_enter [hu] with [hom,scal] using [subst_columnImage,subst_coeffHom,subst_homScale,
    subst_copyMatrix,subst_fourierTable,subst_inst2]
  unfold columnImage
  ipra_enter [hi] with [hom,scal,hu] using [subst_entry,subst_coeffHom,subst_homScale,
    subst_copyMatrix,subst_fourierTable,subst_inst2]
  exact (map_fourier_copy f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hi hu).eqSymm

/-- Map a packed linear form using any prefix of a mapped coefficient table. -/
theorem map_network_form_of_array_image (f : PTm 2) (d : PTm n) {P M h m L t : PTm n}
    (src : Γ ⊢[PRAAx] coeffUnit q F zero zero ≐ coeffUnit q F R S)
    (dst : Γ ⊢[PRAAx] coeffUnit p J zero zero ≐ coeffUnit p J r s)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (image : Γ ⊢[PRAAx] arrayImage f P M x m t)
    (hh : Γ ⊢[PRAAx] lt h m) (hL : Γ ⊢[PRAAx] le L t) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (networkForm q F R S d L P h) ≐
      networkForm p J r s d L M h :=
  map_matrix_rows f q F R S p J r s x d L P M h h src dst hom (array_image_row f image hh hL)

/-- Congruent target scalars suffice for packed coordinate algebras. -/
theorem hom_scale_of_rem [ModularCoefficients] [CoordinateCoefficients] (f : PTm 2)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S p J r s x)
    (same : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] homScale f q F p J x a b := by
  have scal := hom_nat_scale_at f q F p J x a
    (hom_nat_scale_of_coeff_hom f q F R S p J r s x hq hp hom)
  unfold homScale
  ipra_enter [] with [hp,scal,same] using [subst_homScale,rem]
  refine (coeff_map_scale f _ _ _ _ _ _ _ _ scal).eqTrans ?_
  exact (coeff_scale_rem _ _ _ _ hp).eqTrans
    ((scale_scalar_congr _ _ _ same).eqTrans (coeff_scale_rem _ _ _ _ hp).eqSymm)

#print axioms array_image_fourier_copies
#print axioms map_network_form_of_array_image
#print axioms hom_scale_of_rem

end LeanProofs.IPRA.Algebra.FiniteSeries
