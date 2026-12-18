import IPRADerivations.Algebra.FiniteSeries.HalfPrefix
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.JetMap

/-! # The halved prefix under a coefficient homomorphism

`halfPrefix` multiplies each entry of a series by a scalar that depends only
on the modulus, the bound and the index. A coefficient homomorphism of the
same modulus commutes with scalars, so it commutes with `halfPrefix`
(`jet_map_half_prefix`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism of the same modulus commutes with the halved prefix. -/
theorem jet_map_half_prefix (f : PTm 2) (p F R S J r s x N W b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f p F R S p J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (halfPrefix p F N W b) ≐ halfPrefix p J N (jetMap f N x W) b := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hF,hR,hJ,hr,hom] using [subst_coeffHom,subst_halfPrefix,subst_jetMap]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  refine (congrInst2 f (half_prefix_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ _ _ hp hF hR hp hJ hr hom).eqTrans ?_
  exact ((half_prefix_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (jet_map_at f _ _ _ _ hi))).eqSymm

#print axioms jet_map_half_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
