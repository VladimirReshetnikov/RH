import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullFourier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReturnedTable

/-! # Resolve lifted inert corrections before returning to base coefficients

The matrix and all row equations follow from the lifted root and
one univariate coefficient comparison. The equality of the total
sum with the embedded base exponent remains a hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

theorem full_resolution (f g u : PTm 2) (q p F I R S t d Q b m K A B T Z H a w x y v C X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] le one I) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hT : Γ ⊢[PRAAx] le T d) (cut : Γ ⊢[PRAAx] lt d (pw p T))
    (hH : Γ ⊢[PRAAx] le one H) (root : Γ ⊢[PRAAx] separatedPowers q F R S Z H)
    (perm : Γ ⊢[PRAAx] routes A B Q T)
    (labels : Γ ⊢[PRAAx] labelRoutes p H Q K (positiveGaps two T) A T)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K) (norm : Γ ⊢[PRAAx] rem (H*w*(a*a)) p ≐ one)
    (lin : Γ ⊢[PRAAx] linearReduction g p F p I y)
    (red : Γ ⊢[PRAAx] reducedOutput g p I y)
    (ret : Γ ⊢[PRAAx] residueReturn f g p F I x y)
    (coeff : Γ ⊢[PRAAx] projectedTable u p F d v (inertSeries p F (residueRelation q p F R) t d C X)) :
    let L := volume Q b m
    let N := wordLength d L
    let P := fourierForms q F R S Z H Q b m K a
    let W := fourierWeights H b m w
    let Λ := inertTable p F (residueRelation q p F R) t T C X
    (Γ ⊢[PRAAx] jetMap f N x Y ≐
      weightedSum (liftedBody u) q F N ((b*m)*H) W (liftedData q F R S d L P v)) →
    (Γ ⊢[PRAAx] projectJet p I N Y ≐
      projectedCoupling p d Q b m (positiveGaps two T) A (returnedTable g p F d T y Λ) I T) := by
  intro L N P W Λ sum
  have res := full_routes q p F R S t Z H Q b m K _ A B T a w hq hp hd hF hR hH root perm labels inj norm
  have mat := full_fourier q p F R S t Z H Q b m K a hq hp.andE₁ hd hF hR
  have rows := full_rows u q p F R S t d L P _ _ v C X T hq hp hd hF hR hT cut mat coeff
  have hr := residue_relation_lt q p F R (le_trans Common.one_le_two hp.andE₁)
  exact returned_projection f g (liftedBody u) p q F I _ t d Q b m _ A B Λ T _ W _ x y _ Y
    hp (le_trans Common.one_le_two hq) hd hi hF hr perm res lin red ret sum rows

#print axioms full_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
