import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerCyclotomicForms

/-! # The original jet test for the cyclotomic network over the computed field

`original_jet_of_tower` derives `originalJet` from `towerProjectedJet`, which
asks for a tower packet with `towerProjection` and the read of the extended
source. `tower_form_sums_of_cyclotomic_field` proves `towerProjection` for the
cyclotomic network of order `H`, the tower over the computed field, and an
exponent that is a weighted sum of form series. This module puts the two
together in the theory of a model.

* `tower_projected_jet_of_cyclotomic_forms`: `towerProjectedJet` from
  conditions on sizes, an inverse of the unit of the relation, the equations
  for the single forms, the integrality of the coefficients of the target,
  and the read of the extended source.
* `original_jet_of_cyclotomic_forms`: `originalJet` under the same
  hypotheses.
* `comparison_of_cyclotomic_forms`: the comparison with the jet, in the theory
  of a generated model, with the scale conditions.

The witnesses are explicit: the tower over `fieldSequence`, and the exponent
`weightedSum g q F N ((b·m)·H) (fourierWeights …) y`. The equations for the
single forms and the read of the source carry the curve; they are hypotheses
and are not produced. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)
open ModularArithmetic (frameInverse)
open Coefficients

variable {M : PRAModel} {x : M.V}

/-- The projection data over the tower for the cyclotomic network over the computed field. -/
theorem tower_projected_jet_of_cyclotomic_forms (a z : FamilyNetwork 1) (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H e B k y : PTm 1)
    (hz : z = cyclotomicNetwork a H)
    (hp : prime z.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw z.p μ) ∈ theory M x)
    (inv : (coeffMul (pw z.p (d+d)) F
      (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S U V ≐
      coeffUnit (pw z.p (d+d)) F
        (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size z.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd z.p B) ∈ theory M x) (hk : neg (dvd z.p k) ∈ theory M x)
    (inputs : homFormInputs (composeBody projectBody packedEvalBody) g (pw z.p (d+d)) F z.p G₀
      (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
      (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F))
      d (volume z.Q b z.m) (volume z.Q b z.m)
        (fourierForms z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (packedEval z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (coeffPower z.p G₀
            (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
            (MonicBasis.basis z.p G₀ one) (pw z.p μ)) c (fieldRoot z.p c S₀ H))
          H z.Q b z.m (ReducedResidues.labels H) (frameInverse z.p B k))
        (variableTable z.p G₀ d (volume z.Q b z.m)) z.edges
        (imageArray (composeBody projectBody packedEvalBody) Λ
          (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F)) z.r d) z.r ((b*z.m)*H) y ∈ theory M x)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x →
      integral z.p (multiply (natCode (pw z.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead z.p D d (volume z.Q b z.m) F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
          (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U) V
          (extendedSource z.p d (volume z.Q b z.m) F
            (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
            (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U)
            (wordTable d (volume z.Q b z.m) (pw z.p (d+d)) F W)
            (weightedSum g (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) ((b*z.m)*H)
        (fourierWeights H b z.m (e*(k*k))) y)) j l ≐
        entry (target z.p d F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    towerProjectedJet z (theory M x) b D I d Gt := by
  refine ⟨coeffs, fun hd => ?_⟩
  have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
    (prepend hGI (prepend hIE (prepend hcN (prepend hI (prepend hc (prepend hμ (prepend inv
    (prepend hdiv (prepend sq (prepend hB (prepend hk (prepend inputs
    (by simp [Uses] : Uses (theory M x) []))))))))))))))))))
  have proj := tower_form_sums_of_cyclotomic_field a z g b F G₀ N₀ D I E c S T U V d Λ S₀ μ H e
    B k y hz (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6) (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 10) (item ctx 11)
    (item ctx 12) (item ctx 13) (item ctx 14) (item ctx 15) (item ctx 16) (item ctx 17)
  exact ⟨F, G₀, N₀, (fieldSequence z.p c N₀), E, c, S, T, U, V, W, Λ,
    (weightedSum g (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) ((b*z.m)*H)
        (fourierWeights H b z.m (e*(k*k))) y),
    close (maximal M x) ctx proj, read⟩

/-- The original jet test for the cyclotomic network over the computed field. -/
theorem original_jet_of_cyclotomic_forms (a z : FamilyNetwork 1) (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H e B k y : PTm 1)
    (hz : z = cyclotomicNetwork a H)
    (hp : prime z.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw z.p μ) ∈ theory M x)
    (inv : (coeffMul (pw z.p (d+d)) F
      (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S U V ≐
      coeffUnit (pw z.p (d+d)) F
        (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size z.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd z.p B) ∈ theory M x) (hk : neg (dvd z.p k) ∈ theory M x)
    (inputs : homFormInputs (composeBody projectBody packedEvalBody) g (pw z.p (d+d)) F z.p G₀
      (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
      (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F))
      d (volume z.Q b z.m) (volume z.Q b z.m)
        (fourierForms z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (packedEval z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (coeffPower z.p G₀
            (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
            (MonicBasis.basis z.p G₀ one) (pw z.p μ)) c (fieldRoot z.p c S₀ H))
          H z.Q b z.m (ReducedResidues.labels H) (frameInverse z.p B k))
        (variableTable z.p G₀ d (volume z.Q b z.m)) z.edges
        (imageArray (composeBody projectBody packedEvalBody) Λ
          (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F)) z.r d) z.r ((b*z.m)*H) y ∈ theory M x)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x →
      integral z.p (multiply (natCode (pw z.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead z.p D d (volume z.Q b z.m) F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
          (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U) V
          (extendedSource z.p d (volume z.Q b z.m) F
            (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
            (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U)
            (wordTable d (volume z.Q b z.m) (pw z.p (d+d)) F W)
            (weightedSum g (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) ((b*z.m)*H)
        (fourierWeights H b z.m (e*(k*k))) y)) j l ≐
        entry (target z.p d F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    originalJet z (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_cyclotomic_forms a z g Gt b F G₀ N₀ D I E c S T U V d W Λ
    S₀ μ H e B k y hz hp hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk inputs coeffs read
  subst hz
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes a H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (cyclotomicNetwork a H) b D I d Gt hp perm jet

/-- The comparison with the jet for the cyclotomic network over the computed field, in the
theory of a generated model. -/
theorem comparison_of_cyclotomic_forms (a z : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d W Λ S₀ μ H e B k y : PTm 1)
    (hz : z = cyclotomicNetwork a H)
    (hs : scales z.p D I C ∈ theory M x)
    (hp : prime z.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw z.p μ) ∈ theory M x)
    (inv : (coeffMul (pw z.p (d+d)) F
      (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S U V ≐
      coeffUnit (pw z.p (d+d)) F
        (generatorRelation (pw z.p (d+d)) F
        (substitutionVector (pw z.p (d+d)) F N₀ (fieldSequence z.p c N₀) D (coeffScale (pw z.p (d+d)) F z.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size z.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd z.p B) ∈ theory M x) (hk : neg (dvd z.p k) ∈ theory M x)
    (inputs : homFormInputs (composeBody projectBody packedEvalBody) g (pw z.p (d+d)) F z.p G₀
      (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
      (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F))
      d (volume z.Q b z.m) (volume z.Q b z.m)
        (fourierForms z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (packedEval z.p G₀
          (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
          (coeffPower z.p G₀
            (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
            (MonicBasis.basis z.p G₀ one) (pw z.p μ)) c (fieldRoot z.p c S₀ H))
          H z.Q b z.m (ReducedResidues.labels H) (frameInverse z.p B k))
        (variableTable z.p G₀ d (volume z.Q b z.m)) z.edges
        (imageArray (composeBody projectBody packedEvalBody) Λ
          (pairT (pairT z.p F) (packedEvalData z.p G₀
        (generatorRelation z.p G₀ (substitutionVector z.p G₀ N₀ (fieldSequence z.p c N₀) I (coeffZero z.p G₀))) T
        (MonicBasis.basis z.p G₀ one) F)) z.r d) z.r ((b*z.m)*H) y ∈ theory M x)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x →
      integral z.p (multiply (natCode (pw z.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume z.Q b z.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead z.p D d (volume z.Q b z.m) F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
          (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U) V
          (extendedSource z.p d (volume z.Q b z.m) F
            (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S
            (towerParameter z d F N₀ (fieldSequence z.p c N₀) D c S U)
            (wordTable d (volume z.Q b z.m) (pw z.p (d+d)) F W)
            (weightedSum g (pw z.p (d+d)) F (wordLength d (volume z.Q b z.m)) ((b*z.m)*H)
        (fourierWeights H b z.m (e*(k*k))) y)) j l ≐
        entry (target z.p d F
          (towerRelation z d F N₀ (fieldSequence z.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    comparison z (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_cyclotomic_forms a z g Gt b F G₀ N₀ D I E c S T U V d W Λ
    S₀ μ H e B k y hz hp hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk inputs coeffs read
  subst hz
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes a H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (cyclotomicNetwork a H) gen b D I C d Gt hp perm hs jet

#print axioms tower_projected_jet_of_cyclotomic_forms
#print axioms original_jet_of_cyclotomic_forms
#print axioms comparison_of_cyclotomic_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
