import IPRADerivations.Algebra.FiniteSeries.MappedMatrixImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerProjected

/-! # The tower projection for a weighted sum of form series

`FiniteSeries.hom_form_sum` transports a weighted sum of series along a
coefficient homomorphism: if the image of each summand is the gap series of
one linear form, the image of the sum is the gap family, and the sum has the
support, vanishing and normalization that the completion asks of an exponent.
`tower_projection_of_gap_family` derives the tower hypothesis from the
equation of a residue jet with a gap family. This module composes the two
with the residue map of the tower.

* `tower_projection_of_form_sums`: for the exponent
  `P = weightedSum g q F N H W y` over the tower packet, `towerProjection`
  follows from the ten conditions on the tower, an array `Λ'` of residues of
  the coefficients, the Gram routes over the residue packet, and, for each
  form `h < H`, the equation of the residue jet of the `h`-th series with the
  gap series of the `h`-th linear form (`homFormInputs`).
* `tower_projection_of_mapped_forms`: the same with `Λ'` the mapped matrix of
  `TowerMatrixBridge`.

The three conditions on the exponent itself (support, vanishing,
normalization) are no longer hypotheses. The equations for the single forms
and the Gram routes carry the curve and the network and stay hypotheses. -/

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

/-- The tower projection for a weighted sum of series whose residues are the gap series of the
linear forms. -/
theorem tower_projection_of_form_sums (a : FamilyNetwork n) (g : PTm 2)
    (b F G M f D I E c S T U V d Λ Λ' K W H y : PTm n)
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
    (image : Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) Λ Λ'
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d)
    (res : Γ ⊢[PRAAx] gramRoutes a.p G
      (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
      a.Q b a.m a.edges a.forward a.r K W H)
    (inputs : Γ ⊢[PRAAx] homFormInputs (composeBody projectBody packedEvalBody) g (pw a.p (d+d)) F a.p G
      (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F))
      d (volume a.Q b a.m) (volume a.Q b a.m) K (variableTable a.p G d (volume a.Q b a.m))
      a.edges Λ' a.r H y) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ
      (weightedSum g (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) H W y) := by
  have homs := tower_residue_hom_prime_power a.p (d+d) F G M f D I E c S T U hp.andE₁
    (le_trans hd (le_add_right d d)) hF hFD size hG hGI hIE hcM lead high
  dsimp only at homs
  have sum := hom_form_sum (composeBody projectBody packedEvalBody) g (pw a.p (d+d)) F _ S a.p G _ T _ d
    (volume a.Q b a.m) (volume a.Q b a.m) K (variableTable a.p G d (volume a.Q b a.m)) a.edges
    Λ' a.r W H y homs.andE₁ (le_trans Common.one_le_two hF) homs.andE₂.andE₁ hp.andE₁
    (le_trans Common.one_le_two hG) homs.andE₂.andE₂.andE₁ homs.andE₂.andE₂.andE₂ inputs
  dsimp only at sum
  exact tower_projection_of_gap_family a b F G M f D I E c S T U V d Λ Λ' _ _ T K W H hp perm hd
    hF hFD size hG hGI hIE hcM lead high inv sum.andE₁ sum.andE₂.andE₁ sum.andE₂.andE₂.andE₁
    image homs.andE₂.andE₂.andE₁ res sum.andE₂.andE₂.andE₂

/-- The same with the mapped matrix as the array of residues. -/
theorem tower_projection_of_mapped_forms (a : FamilyNetwork n) (g : PTm 2)
    (b F G M f D I E c S T U V d Λ K W H y : PTm n)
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
    (res : Γ ⊢[PRAAx] gramRoutes a.p G
      (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
      a.Q b a.m a.edges a.forward a.r K W H)
    (inputs : Γ ⊢[PRAAx] homFormInputs (composeBody projectBody packedEvalBody) g (pw a.p (d+d)) F a.p G
      (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F))
      d (volume a.Q b a.m) (volume a.Q b a.m) K (variableTable a.p G d (volume a.Q b a.m))
      a.edges
      (mappedMatrix (composeBody projectBody packedEvalBody)
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M f I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d Λ) a.r H y) :
    Γ ⊢[PRAAx] towerProjection a b F G M f D I E c S T U V d Λ
      (weightedSum g (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) H W y) :=
  tower_projection_of_form_sums a g b F G M f D I E c S T U V d Λ _ K W H y hp perm hd hF hFD
    size hG hGI hIE hcM lead high inv (array_image_mapped_matrix _ Λ _ a.r d) res inputs

#print axioms tower_projection_of_form_sums
#print axioms tower_projection_of_mapped_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
