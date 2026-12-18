import IPRADerivations.Algebra.FiniteSeries.TowerMatrixBridge
import IPRADerivations.Algebra.FiniteSeries.HighDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerProjected

/-! # The tower projection from a root of unity in the residue field

`tower_projection_of_fourier` takes a root of unity with separated powers in
the residue packet `(ℤ/p)[y]/(f₀(y)^I)` of a ramified tower.
`FiniteSeries.tower_residue_separated_powers` lifts such a root from the
residue field `k = (ℤ/p)[ȳ]/(f₀(ȳ))` to that packet. This module composes the
two.

* `tower_projection_of_field_root`: `towerProjection` from its other
  conjuncts, an array of residues of the coefficients, a root `Zk` of order
  `H` with separated powers in the residue field `k`, the labels and distinct
  residues of the network, the scale condition, and the equation of the
  residue jet of the exponent with the gap family of the Fourier forms built
  from the lift of `Zk`.

The lift needs `f₀` monic of degree at least two as a sequence of numbers, and
an exponent `μ` with `I ≤ p^μ`. After this theorem each remaining hypothesis
concerns one object: the root concerns the finite field `k`, the labels and
residues concern the network, and the equation with the gap family concerns
the curve. None of the three is constructed. -/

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

open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tower projection from a root of unity with separated powers in the residue field. -/
theorem tower_projection_of_field_root (a : FamilyNetwork n)
    (b F G M f D I E c S T U V d Λ Λ' P S₀ μ H K α w Zk : PTm n)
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
    (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (monic : Γ ⊢[PRAAx] entry f c ≐ one) (hμ : Γ ⊢[PRAAx] le I (pw a.p μ))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk : Γ ⊢[PRAAx] separatedPowers a.p c
      (generatorRelation a.p c (residueVector a.p c f)) S₀ Zk H)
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
          (packedEval a.p G
          (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
          (coeffPower a.p G
            (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
            (MonicBasis.basis a.p G one) (pw a.p μ)) c Zk)
          H a.Q b a.m K α)
        (variableTable a.p G d (volume a.Q b a.m)) a.edges Λ' a.r d
        (fourierWeights H b a.m w) ((b*a.m)*H)) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ P := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hk := le_trans hd (le_add_right d d)
  have posq : Γ ⊢[PRAAx] le one (pw a.p (d+d)) :=
    le_trans pos (le_base_pw hk)
  have hdvd : Γ ⊢[PRAAx] dvd a.p (pw a.p (d+d)) :=
    dvd_congr_left (pw_one a.p) (pw_dvd_pw (Common.pos_of_one_le pos) hk)
  have hID : Γ ⊢[PRAAx] le I D := le_congr (.eqRefl I) hIE (le_add_right I E)
  have hGF : Γ ⊢[PRAAx] le G F := le_congr hGI hFD (Common.mul_le_mul hID (le_refl c))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) M := lt_of_le_of_lt (Common.succ_le_succ hGF) size
  have highp := high_dvd_of_dvd a.p (pw a.p (d+d)) M f c pos posq hdvd high
  have root := tower_residue_separated_powers a.p G M f I c T S₀ μ H Zk hp hG hGI hI sizeG hc
    monic highp hμ rootk
  exact tower_projection_of_fourier a b F G M f D I E c S T U V d Λ Λ' P _ H K α w hp perm hd
    hF hFD size hG hGI hIE hcM lead high inv supp low norm image hH root labels inj scale gap

#print axioms tower_projection_of_field_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
