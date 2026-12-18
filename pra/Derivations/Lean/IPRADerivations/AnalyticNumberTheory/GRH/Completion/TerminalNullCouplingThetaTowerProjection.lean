import IPRADerivations.Algebra.FiniteSeries.JetMapCompose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerLift

/-! # The tower projection from agreement of all coordinates modulo `p`

`towerProjection` asks that the exponent jet and the coupling exponent have the
same residue jet in the residue packet `(ℤ/p)[y]/(f(y)^I)` of the tower packet.
`full_network_lift` asks more: that they agree in all coordinates modulo `p`.

`tower_projection_of_full` derives the first from the second, the other
conjuncts being given: the residue map is reduction modulo `p` followed by
evaluation at the generator of the residue packet
(`tower_residue_of_projection`). So every statement of the tower chain applies
under the hypothesis of `full_network_lift`. The converse is not claimed: the
residue map forgets the multiples of `X^I`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Coefficients
open Primes (prime)
open MinorSubst (volume)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tower_projection_of_full (a : FamilyNetwork n) (b F G M f D I E c S T U V d Λ P : PTm n)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (lead : Γ ⊢[PRAAx] rem (entry f c) (pw a.p (d+d)) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ lt (Syn.shift c) (var 0) ⟶
      dvd (Syn.shift (pw a.p (d+d))) (entry (Syn.shift f) (var 0))))
    (inv : Γ ⊢[PRAAx] coeffMul (pw a.p (d+d)) F
      (generatorRelation (pw a.p (d+d)) F
        (substitutionVector (pw a.p (d+d)) F M f D (coeffScale (pw a.p (d+d)) F a.p U))) S U V ≐
      coeffUnit (pw a.p (d+d)) F
        (generatorRelation (pw a.p (d+d)) F
          (substitutionVector (pw a.p (d+d)) F M f D (coeffScale (pw a.p (d+d)) F a.p U))) S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d (volume a.Q b a.m)) (pw a.p (d+d)) F
      (wordLength d (volume a.Q b a.m)) P)
    (low : Γ ⊢[PRAAx] jetVanish (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) P
      (FiniteSeries.wordBlock d (volume a.Q b a.m) * two))
    (norm : Γ ⊢[PRAAx] jetAdd (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m))
      (jetZero (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m))) P ≐ P)
    (full : Γ ⊢[PRAAx] projectJet a.p F (wordLength d (volume a.Q b a.m)) P ≐
      projectJet a.p F (wordLength d (volume a.Q b a.m))
        (wordTable d (volume a.Q b a.m) (pw a.p (d+d)) F
          (couplingExponent a b d (pw a.p (d+d)) F Λ))) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P := by
  unfold towerProjection
  dsimp only
  exact .andI hF (.andI hFD (.andI size (.andI hG (.andI hGI (.andI hIE (.andI hcM (.andI lead
    (.andI high (.andI inv (.andI supp (.andI low (.andI norm
      (tower_residue_of_projection a.p F G _ T _ full)))))))))))))

#print axioms tower_projection_of_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
