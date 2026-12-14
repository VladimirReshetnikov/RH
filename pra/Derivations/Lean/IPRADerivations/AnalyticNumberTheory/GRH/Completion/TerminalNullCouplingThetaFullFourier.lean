import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierProjection
import IPRADerivations.Algebra.FiniteSeries.MapFourier
import IPRADerivations.Algebra.FiniteSeries.MapSeparation

/-! # Reduce the lifted Fourier matrix and its root together

Keep the common scale fixed. Character powers and zero entries
are reduced in the same presentation used by the Taylor sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open MinorSubst (volume subst_volume)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_fourier (q p F R S t Z H Q b m K a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let r := residueRelation q p F R
    let z := inst2 projectBody Z (pairT p F)
    Γ ⊢[PRAAx] residueMatrix p F ((b*m)*H) (volume Q b m)
      (fourierForms q F R S Z H Q b m K a) (fourierForms p F r t z H Q b m K a) := by
  intro r z
  have hom := full_hom q p F R S t hq hp hd hF hR
  have proj := project_linear q F p F (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hq) hd (le_refl _)
  have scal := hom_nat_scale_at projectBody _ _ _ _ _ a proj.andE₂
  unfold residueMatrix residueRow r z
  ipra_enter [hi,hu] with [hom,scal] using [subst_fourierForms,subst_volume,subst_residueRelation,
    subst_inst2,subst_entry,subst_scalarVector,subst_coeffHom,subst_homScale]
  refine (project_body _ _ _).eqSymm.eqTrans ?_
  exact map_fourier_copy projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal hi
    (lt_congr (.eqRefl _) (mul_assoc _ _ _) hu)

theorem full_routes (q p F R S t Z H Q b m K E A B T a w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hH : Γ ⊢[PRAAx] le one H) (root : Γ ⊢[PRAAx] separatedPowers q F R S Z H)
    (perm : Γ ⊢[PRAAx] routes A B Q T) (labels : Γ ⊢[PRAAx] labelRoutes p H Q K E A T)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K) (norm : Γ ⊢[PRAAx] rem (H*w*(a*a)) p ≐ one) :
    let r := residueRelation q p F R
    let z := inst2 projectBody Z (pairT p F)
    Γ ⊢[PRAAx] gramRoutes p F r t Q b m E A T
      (fourierForms p F r t z H Q b m K a) (fourierWeights H b m w) ((b*m)*H) := by
  intro r z
  have hom := full_hom q p F R S t hq hp.andE₁ hd hF hR
  have sep := map_separated_powers projectBody _ _ _ _ _ _ _ _ _ _ _ hom root
  exact gram_routes_of_fourier p F r t z H Q b m K E A B T a w hp hF
    (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) hH sep perm labels inj norm

#print axioms full_fourier
#print axioms full_routes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
