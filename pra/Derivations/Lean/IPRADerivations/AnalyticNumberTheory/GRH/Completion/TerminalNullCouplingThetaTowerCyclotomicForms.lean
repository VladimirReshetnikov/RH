import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerComputedField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFormSum

/-! # The tower projection over the computed field, for a weighted sum of form series

`tower_projection_of_cyclotomic_field` still assumes three conditions on the
exponent and its equation with the gap family. For an exponent that is a
weighted sum of form series these follow from the equations for the single
forms (`tower_projection_of_form_sums`).

* `tower_form_sums_of_computed_field`: for the tower over the computed field
  and the exponent `weightedSum g q F N ((b·m)·H) (fourierWeights …) y`,
  `towerProjection` from the conditions on sizes, the unit of the relation,
  an array of residues of the coefficients, the labels of the network with the
  square condition on `H`, and for each form the equation of the residue jet
  of its series with the gap series of the corresponding Fourier form.
* `tower_form_sums_of_cyclotomic_field`: the same for the cyclotomic network of
  order `H`, with the array of residues given by `imageArray`.

In the second statement nothing is assumed about a root, the defining
polynomial, the routes, the labels, the array of residues, or the support,
vanishing and normalization of the exponent. What is assumed: conditions on
sizes, an inverse of the unit of the relation, and the equations for the
single forms. Those equations carry the curve and are not produced. -/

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

open LeanProofs.IPRA.Algebra.FiniteSeries (separatedPowers subst_separatedPowers)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open ModularArithmetic (frameInverse period_of_square)

open LeanProofs.IPRA.Foundations.SequenceImageArray (array_image_map)
open ModularArithmetic (frameInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tower projection for a weighted sum of form series over the computed field. -/
theorem tower_form_sums_of_computed_field (a : FamilyNetwork n) (g : PTm 2)
    (b F G M D I E c S T U V d Λ Λ' S₀ μ H K e B k y : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (hμ : Γ ⊢[PRAAx] le I (pw a.p μ))
    (inv : Γ ⊢[PRAAx] coeffMul (pw a.p (d+d)) F
      (generatorRelation (pw a.p (d+d)) F
        (substitutionVector (pw a.p (d+d)) F M (fieldSequence a.p c M) D (coeffScale (pw a.p (d+d)) F a.p U))) S U V ≐
      coeffUnit (pw a.p (d+d)) F
        (generatorRelation (pw a.p (d+d)) F
        (substitutionVector (pw a.p (d+d)) F M (fieldSequence a.p c M) D (coeffScale (pw a.p (d+d)) F a.p U))) S)
    (image : Γ ⊢[PRAAx] arrayImage (composeBody projectBody packedEvalBody) Λ Λ'
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F)) a.r d)
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size a.p c))
    (labels : Γ ⊢[PRAAx] labelRoutes a.p H a.Q K a.edges a.forward a.r)
    (inj : Γ ⊢[PRAAx] distinctResidues H a.Q K)
    (sq : Γ ⊢[PRAAx] H*e ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd a.p B))
    (hk : Γ ⊢[PRAAx] neg (dvd a.p k))
    (inputs : Γ ⊢[PRAAx] homFormInputs (composeBody projectBody packedEvalBody) g (pw a.p (d+d)) F a.p G
      (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
      (pairT (pairT a.p F) (packedEvalData a.p G
        (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
        (MonicBasis.basis a.p G one) F))
      d (volume a.Q b a.m) (volume a.Q b a.m)
        (fourierForms a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (packedEval a.p G
          (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
          (coeffPower a.p G
            (generatorRelation a.p G (substitutionVector a.p G M (fieldSequence a.p c M) I (coeffZero a.p G))) T
            (MonicBasis.basis a.p G one) (pw a.p μ)) c (fieldRoot a.p c S₀ H))
          H a.Q b a.m K (frameInverse a.p B k))
        (variableTable a.p G d (volume a.Q b a.m)) a.edges
        Λ' a.r ((b*a.m)*H) y) :
    Γ ⊢[PRAAx] towerProjection a b F G M (fieldSequence a.p c M) D I E c S T U V d Λ
      (weightedSum g (pw a.p (d+d)) F (wordLength d (volume a.Q b a.m)) ((b*a.m)*H)
        (fourierWeights H b a.m (e*(k*k))) y) := by
  have hq : Γ ⊢[PRAAx] le two (pw a.p (d+d)) :=
    le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  exact tower_projection_of_form_sums a g b F G M (fieldSequence a.p c M) D I E c S T U V d Λ Λ' _ _ _ y
    hp perm hd hF hFD size hG hGI hIE hcM (field_sequence_lead a.p c M _ hcM hq)
    (monic_word_seq_high_dvd a.p c (polynomial a.p c) M (pw a.p (d+d))) inv image
    (computed_field_routes a b F G M D I E c T S₀ μ H K e B k hp perm hFD size hG hGI hIE hcM
      hI hc hμ hdiv labels inj sq hB hk) inputs

/-- The same for the cyclotomic network of order `H`, with the array of residues of the
coefficients as a term. The hypotheses are conditions on sizes, the unit of the relation, and the
equations for the single forms. -/
theorem tower_form_sums_of_cyclotomic_field (a z : FamilyNetwork n) (g : PTm 2)
    (b F G M D I E c S T U V d Λ S₀ μ H e B k y : PTm n)
    (hz : z = cyclotomicNetwork a H)
    (hp : Γ ⊢[PRAAx] prime z.p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) M)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcM : Γ ⊢[PRAAx] lt c M) (hI : Γ ⊢[PRAAx] le one I) (hc : Γ ⊢[PRAAx] le two c)
    (hμ : Γ ⊢[PRAAx] le I (pw z.p μ))
    (inv : Γ ⊢[PRAAx] coeffMul (pw z.p (d+d)) F
      (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F M (fieldSequence z.p c M) D (coeffScale (pw z.p (d+d)) F z.p U))) S U V ≐
      coeffUnit (pw z.p (d+d)) F
        (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F M (fieldSequence z.p c M) D (coeffScale (pw z.p (d+d)) F z.p U))) S)
    (hdiv : Γ ⊢[PRAAx] dvd H (WordField.size z.p c))
    (sq : Γ ⊢[PRAAx] H*e ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd z.p B))
    (hk : Γ ⊢[PRAAx] neg (dvd z.p k))
    (inputs : Γ ⊢[PRAAx] homFormInputs (composeBody projectBody packedEvalBody) g (pw z.p (d+d)) F z.p G
      (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
      (pairT (pairT z.p F) (packedEvalData z.p G
        (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
        (MonicBasis.basis z.p G one) F))
      d (volume z.Q b z.m) (volume z.Q b z.m)
        (fourierForms z.p G
          (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
          (packedEval z.p G
          (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
          (coeffPower z.p G
            (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
            (MonicBasis.basis z.p G one) (pw z.p μ)) c (fieldRoot z.p c S₀ H))
          H z.Q b z.m (ReducedResidues.labels H) (frameInverse z.p B k))
        (variableTable z.p G d (volume z.Q b z.m)) z.edges
        (imageArray (composeBody projectBody packedEvalBody) Λ
          (pairT (pairT z.p F) (packedEvalData z.p G
        (generatorRelation z.p G (substitutionVector z.p G M (fieldSequence z.p c M) I (coeffZero z.p G))) T
        (MonicBasis.basis z.p G one) F)) z.r d) z.r ((b*z.m)*H) y) :
    Γ ⊢[PRAAx] towerProjection z b F G M (fieldSequence z.p c M) D I E c S T U V d Λ
      (weightedSum g (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) ((b*z.m)*H)
        (fourierWeights H b z.m (e*(k*k))) y) := by
  subst hz
  have sites := cyclotomic_routes a H e B hp sq hB
  exact tower_form_sums_of_computed_field (cyclotomicNetwork a H) g b F G M D I E c S T U V d Λ _
    S₀ μ H (ReducedResidues.labels H) e B k y hp sites.andE₁ hd hF hFD size hG hGI hIE hcM hI hc
    hμ inv (array_image_map _ Λ _ _ d) hdiv sites.andE₂.andE₂ sites.andE₂.andE₁ sq hB hk inputs

#print axioms tower_form_sums_of_computed_field
#print axioms tower_form_sums_of_cyclotomic_field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
