import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrimeExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierRoutes

/-! # The tower projection from the projected coupling and from a gap family

In the residue packet `(ℤ/p)[y]/(f₀(y)^I)` of a ramified tower, of width `G`,
the coupling exponent is the explicit double sum `projectedCoupling` at width
`G` (`prime_exponent_projected`). So the tower hypothesis has the same right
side as the hypothesis of the degree-one `projection_of_routed_sum`, with the
width of the residue packet in place of the truncation length:

* `tower_projection_of_projected`: `towerProjection` from its other conjuncts
  and the equation of the residue jet of the exponent `P` with
  `projectedCoupling` at width `G`, for an array `Λ'` of residues of the
  coefficients (`arrayImage`; `array_image_map` supplies one).
* `tower_projection_of_gap_family`: the same from the equation with a gap
  family over any monic relation `(ρ, σ)` of width `G`, given the Gram routes
  that `network_resolution` takes. The relation may be the one of the residue
  packet.

* `tower_projection_of_fourier`: the Gram routes from `gram_routes_of_fourier`
  applied in the residue packet itself. That theorem takes a root of order
  `H` with separated powers in a packet of modulus `p` with any monic
  relation. In degree one the packet `(ℤ/p)[X]/(X^I)` has too few roots, and
  an auxiliary field is adjoined (`field_routes`); here the root can be taken
  in the residue packet, whose residue field has any degree.

The equation with the gap family carries the curve; the root, the labels and
the residues carry the field and the network. All of them stay hypotheses. -/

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
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage imageArray array_image_map)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tower projection from the equation of the residue jet of `P` with the projected coupling
at the width of the residue packet. -/
theorem tower_projection_of_projected (a : FamilyNetwork n)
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
    (projected : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      projectedCoupling a.p d a.Q b a.m a.edges a.forward
        Λ' G a.r) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P :=
  tower_projection_of_residue a b F G M f D I E c S T U V d Λ Λ' P hp perm hd hF hFD size hG
    hGI hIE hcM lead high inv supp low norm image
    (projected.eqTrans (prime_exponent_projected a b d G Λ' hp perm
      (le_trans Common.one_le_two hG)).eqSymm)

/-- The tower projection from the equation of the residue jet of `P` with a gap family over a
monic relation of the width of the residue packet. -/
theorem tower_projection_of_gap_family (a : FamilyNetwork n)
    (b F G M f D I E c S T U V d Λ Λ' P ρ σ K W H : PTm n)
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
    (hρ : Γ ⊢[PRAAx] lt ρ (pw a.p G))
    (res : Γ ⊢[PRAAx] gramRoutes a.p G ρ σ a.Q b a.m a.edges a.forward a.r K W H)
    (gap : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      gapFamily a.p G ρ σ (wordLength d (volume a.Q b a.m)) (volume a.Q b a.m) K
        (variableTable a.p G d (volume a.Q b a.m)) a.edges
        Λ' a.r d W H) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P :=
  tower_projection_of_projected a b F G M f D I E c S T U V d Λ Λ' P hp perm hd hF hFD size hG
    hGI hIE hcM lead high inv supp low norm image
    (gap.eqTrans (network_resolution a.p G ρ σ d a.Q b a.m a.edges a.forward a.inverse Λ' a.r
      K W H hp (le_trans Common.one_le_two hG) hρ perm res))

/-- The tower projection from a Fourier resolution in the residue packet itself: a root `Z` of
order `H` with separated powers in `(ℤ/p)[y]/(f₀(y)^I)`, the labels of the network, and the
equation of the residue jet of `P` with the gap family of the Fourier forms. -/
theorem tower_projection_of_fourier (a : FamilyNetwork n)
    (b F G M f D I E c S T U V d Λ Λ' P Z H K α w : PTm n)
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
    (hH : Γ ⊢[PRAAx] le one H)
    (root : Γ ⊢[PRAAx] separatedPowers a.p G
      (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T Z H)
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (scale : Γ ⊢[PRAAx] rem (H*w*(α*α)) a.p ≐ one)
    (gap : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody)
        (wordLength d (volume a.Q b a.m))
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) P ≐
      gapFamily a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (wordLength d (volume a.Q b a.m)) (volume a.Q b a.m)
        (fourierForms a.p G
          (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
          Z H a.Q b a.m K α)
        (variableTable a.p G d (volume a.Q b a.m)) a.edges
        Λ' a.r d (fourierWeights H b a.m w) ((b*a.m)*H)) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hρ := generator_relation_lt (Γ := Γ) a.p G
    (substitutionVector a.p G M f I (coeffZero a.p G)) pos
  exact tower_projection_of_gap_family a b F G M f D I E c S T U V d Λ Λ' P _ T _ _ _ hp perm hd
    hF hFD size hG hGI hIE hcM lead high inv supp low norm image hρ
    (gram_routes_of_fourier a.p G _ T Z H a.Q b a.m K a.edges a.forward a.inverse a.r α w hp
      (le_trans Common.one_le_two hG) hρ hH root perm labels inj scale) gap

#print axioms tower_projection_of_projected
#print axioms tower_projection_of_gap_family
#print axioms tower_projection_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
