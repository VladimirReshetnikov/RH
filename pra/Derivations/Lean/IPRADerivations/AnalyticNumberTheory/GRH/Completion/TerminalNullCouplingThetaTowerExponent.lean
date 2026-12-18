import IPRADerivations.Algebra.FiniteSeries.TowerResidueHomLead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHomExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerLift

/-! # The tower projection from a statement in the residue packet

`towerProjection` asks that the residue jet of the exponent `P` equals the
residue jet of the coupling exponent computed in the tower packet
`(ℤ/q)[Y]/(f₀(Y)^D − pU)`. The coupling exponent is natural in the
coefficient packet (`coupling_exponent_hom`), and the residue map of the
tower is a coefficient homomorphism (`tower_residue_hom_prime_power`). So the
right side is the coupling exponent of the residue packet
`(ℤ/p)[y]/(f₀(y)^I)` with the residues of the coefficients.

* `tower_projection_of_residue`: `towerProjection` from its other conjuncts,
  an array `Λ'` of residues of the coefficients `Λ` (`arrayImage`), and the
  equation, in the residue packet, of the residue jet of `P` with the coupling
  exponent with coefficients `Λ'`.
* `tower_projection_of_residue_array`: the same with `Λ'` the array of
  residues `imageArray`, so that only the equation remains as a hypothesis.

This is the counterpart of `projection_of_routed_sum` for a residue field of
any degree. There the right side is written as the explicit double sum
`projectedCoupling`; here it is the coupling exponent of the residue packet.
The equation itself, which carries the curve, stays a hypothesis. -/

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
open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage imageArray array_image_map)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tower projection from the equation of the residue jet of `P` with the coupling exponent
of the residue packet. -/
theorem tower_projection_of_residue (a : FamilyNetwork n)
    (b F G M f D I E c S T U V d Λ Λ' P : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (hd : Γ ⊢[PRAAx] le one d)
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
    (image : Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) Λ Λ'
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d)
    (residue : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      wordTable d (volume a.Q b a.m) a.p G (couplingExponent a b d a.p G Λ')) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P := by
  have homs := tower_residue_hom_prime_power a.p (d+d) F G M f D I E c S T U hp.andE₁
    (le_trans hd (le_add_right d d)) hF hFD size hG hGI hIE hcM lead high
  dsimp only at homs
  have nat := coupling_exponent_hom a (composeBody projectBody packedEvalBody) b d
    (pw a.p (d+d)) F _ S G _ T _ Λ Λ' hp perm homs.andE₁ (le_trans Common.one_le_two hF)
    homs.andE₂.andE₁ (le_trans Common.one_le_two hG) homs.andE₂.andE₂.andE₁
    homs.andE₂.andE₂.andE₂ image
  unfold towerProjection
  dsimp only
  exact .andI hF (.andI hFD (.andI size (.andI hG (.andI hGI (.andI hIE (.andI hcM (.andI lead
    (.andI high (.andI inv (.andI supp (.andI low (.andI norm
      (residue.eqTrans nat.eqSymm)))))))))))))

/-- The same with the array of residues of the coefficients, so that no hypothesis on the
coefficients remains. -/
theorem tower_projection_of_residue_array (a : FamilyNetwork n)
    (b F G M f D I E c S T U V d Λ P : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (hd : Γ ⊢[PRAAx] le one d)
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
    (residue : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      wordTable d (volume a.Q b a.m) a.p G (couplingExponent a b d a.p G
        (imageArray (composeBody projectBody packedEvalBody) Λ
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d))) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P :=
  tower_projection_of_residue a b F G M f D I E c S T U V d Λ _ P hp perm hd hF hFD size hG hGI hIE
    hcM lead high inv supp low norm (array_image_map _ Λ _ a.r d) residue

#print axioms tower_projection_of_residue
#print axioms tower_projection_of_residue_array

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
