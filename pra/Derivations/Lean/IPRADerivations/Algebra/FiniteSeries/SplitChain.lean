import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.TwistDescent
import IPRADerivations.Algebra.FiniteSeries.LinearRetraction

/-! # Compose split coefficient extensions

Retractions act in reverse order. The first embedding needs to
commute with normalization because the second retraction only
fixes images of normalized coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_chain_retract (f g u v : PTm 2) (q D J x y z w : PTm n)
    (a : Γ ⊢[PRAAx] coeffRetraction f u q D x z)
    (b : Γ ⊢[PRAAx] coeffRetraction g v q J y w)
    (scale : Γ ⊢[PRAAx] homScale f q D q J x one one) :
    Γ ⊢[PRAAx] coeffRetraction (coeffChain f g) (coeffChain v u) q D (pairT x y) (pairT w z) := by
  unfold coeffRetraction
  ipra_enter [fixed] with [a,b,scale] using [subst_coeffRetraction,subst_homScale,subst_coeffScale,
    subst_inst2]
  ipra_scope A sh Δ shifting [q,D,J,x,y,z,w]
  have norm := (coeff_map_scale f _ _ _ _ _ _ _ A scale).eqSymm.eqTrans
    (congrInst2 f fixed (.eqRefl _))
  have inside := (congrInst2 v (coeff_chain_at f g A x' y') (.eqRefl w')).eqTrans
    (coeff_retraction_at g v q' J' y' w' _ b norm)
  exact (coeff_chain_at v u _ w' z').eqTrans
    ((congrInst2 u inside (.eqRefl _)).eqTrans (coeff_retraction_at f u q' D' x' z' A a fixed))

theorem split_coeff_chain (f g u v : PTm 2) (q D R S J r s K T U x y z w : PTm n)
    (a : Γ ⊢[PRAAx] splitCoeffMap f u q D R S J r s x z)
    (b : Γ ⊢[PRAAx] splitCoeffMap g v q J r s K T U y w)
    (scale : Γ ⊢[PRAAx] homScale f q D q J x one one) :
    Γ ⊢[PRAAx] splitCoeffMap (coeffChain f g) (coeffChain v u) q D R S K T U
      (pairT x y) (pairT w z) := by
  unfold splitCoeffMap at a b
  ipra_rcases a as ⟨_,_,hom,ret,scal⟩
  ipra_rcases b as ⟨dim,fit,hom',ret',scal'⟩
  exact .andI dim (.andI fit (.andI
    (coeff_chain_hom f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom hom')
    (.andI (coeff_chain_retract _ _ _ _ _ _ _ _ _ _ _ ret ret' scale)
      (coeff_chain_scale _ _ _ _ _ _ _ _ _ _ scal' scal))))

#print axioms coeff_chain_retract
#print axioms split_coeff_chain

end LeanProofs.IPRA.Algebra.FiniteSeries
