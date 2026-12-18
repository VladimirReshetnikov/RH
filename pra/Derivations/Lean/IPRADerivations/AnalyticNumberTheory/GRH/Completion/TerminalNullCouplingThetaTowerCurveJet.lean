import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerCyclotomicJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHomCurveInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveNetwork

/-! # The jet test over the tower from curve rows in the residue packet

In degree one, `comparison_of_curve_jet` derives the comparison for the curve
network of a branch from one reduced curve equation at each weighted form and
the read of the source. Here the same is proved over the tower built on the
computed field of degree `c ≥ 2`: the curve equations are stated in the
residue packet of the tower, and the high-precision exponents are compared
through the residue map.

* `tower_projected_jet_of_curve`: `towerProjectedJet` for the curve network
  `curveNetwork s a₀ H d`, from conditions on sizes, an inverse of the unit of
  the relation, a coefficient array `Λ` over the tower whose residues are the
  table of the branch, a curve row `homCurveRow` for every form, the
  integrality of the coefficients of the target, and the read of the extended
  source.
* `original_jet_of_tower_curve`, `comparison_of_tower_curve`: `originalJet`
  and the comparison under the same hypotheses.

The proof passes through `hom_form_inputs_of_curve`, the routes of the
cyclotomic network, and `tower_form_sums_of_computed_field`. The digit
conditions of the branch come from `curve_digits`. The hypotheses that carry
the curve are the curve rows and the read of the source; the array `Λ` with
the table of the branch as residues is also a hypothesis. None is produced. -/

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

open LeanProofs.IPRA.Foundations.SequenceImageArray (arrayImage)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)

variable {M : PRAModel} {x : M.V}

/-- The projection data over the tower for the curve network of a branch, from curve rows in the
residue packet. -/
theorem tower_projected_jet_of_curve (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H e B k y Cc Xc : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (image : arrayImage (composeBody projectBody packedEvalBody) Λ
        (s.table v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (curveLast v.p d) Cc Xc)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F)) v.r d ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (extendedSource v.p d (volume v.Q b v.m) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
            (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U)
            (wordTable d (volume v.Q b v.m) (pw v.p (d+d)) F W)
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  subst hv
  refine ⟨coeffs, fun hd => ?_⟩
  have ctx₀ := prepend hp (prepend hd (prepend hG (by simp [Uses] : Uses (theory M x) [])))
  have prime₀ := item ctx₀ 0
  have pos₀ := le_trans Common.one_le_two prime₀.andE₁
  have last := (curve_digits a₀.p d prime₀ (item ctx₀ 1)).andE₂
  have inputs := hom_form_inputs_of_curve (composeBody projectBody packedEvalBody) s gen g _ F a₀.p G₀ _ T _ d _ _
    _ Cc Xc y (curveLast a₀.p d) hp
    (close (maximal M x) ctx₀ (le_trans Common.one_le_two (item ctx₀ 2)))
    (close (maximal M x) ctx₀ (generator_relation_lt a₀.p G₀ _ pos₀))
    (close (maximal M x) ctx₀ last.andE₁) (close (maximal M x) ctx₀ last.andE₂) valid rows
  have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
    (prepend hGI (prepend hIE (prepend hcN (prepend hI (prepend hc (prepend hμ (prepend inv
    (prepend image (prepend hdiv (prepend sq (prepend hB (prepend hk (prepend inputs
    (by simp [Uses] : Uses (theory M x) [])))))))))))))))))))
  have sites := cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 15)
    (item ctx 16)
  have proj := tower_form_sums_of_computed_field (curveNetwork s a₀ H d) g b F G₀ N₀ D I E c S T
    U V d Λ _ S₀ μ H (ReducedResidues.labels H) e B k y (item ctx 0) sites.andE₁ (item ctx 1)
    (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8)
    (item ctx 9) (item ctx 10) (item ctx 11) (item ctx 12) (item ctx 13) (item ctx 14)
    sites.andE₂.andE₂ sites.andE₂.andE₁ (item ctx 15) (item ctx 16) (item ctx 17) (item ctx 18)
  exact ⟨F, G₀, N₀, _, E, c, S, T, U, V, W, Λ, _, close (maximal M x) ctx proj, read⟩

/-- The original jet test for the curve network over the tower. -/
theorem original_jet_of_tower_curve (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H e B k y Cc Xc : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (image : arrayImage (composeBody projectBody packedEvalBody) Λ
        (s.table v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (curveLast v.p d) Cc Xc)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F)) v.r d ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (extendedSource v.p d (volume v.Q b v.m) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
            (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U)
            (wordTable d (volume v.Q b v.m) (pw v.p (d+d)) F W)
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_curve s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H
    e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk image rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet for the curve network over the tower, in the theory of a
generated model. -/
theorem comparison_of_tower_curve (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d W Λ S₀ μ H e B k y Cc Xc : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hs : scales v.p D I C ∈ theory M x)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hI : le one I ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (image : arrayImage (composeBody projectBody packedEvalBody) Λ
        (s.table v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (curveLast v.p d) Cc Xc)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F)) v.r d ∈ theory M x)
    (rows : homCurveInputs (composeBody projectBody packedEvalBody) s (theory M x) g (pw v.p (d+d)) F v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Cc Xc y)
    (coeffs : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+d))) (inst2 Gt j (var 0))) ∈ theory M x)
    (read : ∀ j l : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x → lt l F ∈ theory M x →
      (normalizedRead v.p D d (volume v.Q b v.m) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) V
          (extendedSource v.p d (volume v.Q b v.m) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
            (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U)
            (wordTable d (volume v.Q b v.m) (pw v.p (d+d)) F W)
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_curve s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W Λ S₀ μ H
    e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk image rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms tower_projected_jet_of_curve
#print axioms original_jet_of_tower_curve
#print axioms comparison_of_tower_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
