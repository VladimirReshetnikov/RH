import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerCurveLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerClearedRead

/-! # The cleared source over the tower

In degree one, `comparison_of_cleared_jet` replaces the read of the stored
source by the read of the homogeneously cleared product (`clearedSource`),
which is the object that a product of factors is compared with. Over the
tower the replacement of the read is `tower_cleared_source_read`, which
assumes `towerProjection`. With the curve rows that hypothesis is derived, so
the cleared form of the criterion follows.

* `tower_projection_of_curve_rows`: `towerProjection` itself, in the theory of
  a generated model, for the curve network of a branch, the tower over the
  computed field, the entrywise section of the table of the branch as the
  coefficient array, and the weighted sum of the form series as the exponent.
  The earlier theorems prove it inside an existential statement; here it is
  stated for the explicit witnesses.
* `tower_projected_jet_of_cleared_rows`, `original_jet_of_cleared_rows`,
  `comparison_of_cleared_rows`: the statements of
  `TerminalNullCouplingThetaTowerCurveLift` with the read of the extended
  source replaced by the read of `towerClearedSource`.

The curve rows and the read of the cleared source carry the curve and are not
produced. -/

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

open LeanProofs.IPRA.Foundations.SequenceImageArray (composedAs subst_composedAs array_image_compose
  array_image_map)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)

variable {M : PRAModel} {x : M.V}

/-- `towerProjection` for the curve network of a branch over the tower on the computed field,
with explicit coefficient array and exponent. -/
theorem tower_projection_of_curve_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k y Cc Xc : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hd : le one d ∈ theory M x)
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
        ((b*v.m)*H) Cc Xc y) :
    towerProjection v b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d
      (imageArray packedEvalBody
        (s.table v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (curveLast v.p d) Cc Xc)
        (packedEvalData (pw v.p (d+d)) F
          (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S
          (MonicBasis.basis (pw v.p (d+d)) F one) G₀) v.r d)
      (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y) ∈ theory M x := by
  subst hv
  have ctx₀ := prepend hp (prepend hd (prepend hG (prepend hF (prepend hFD (prepend size
    (prepend hGI (prepend hIE (prepend hcN (by simp [Uses] : Uses (theory M x) [])))))))))
  have prime₀ := item ctx₀ 0
  have pos₀ := le_trans Common.one_le_two prime₀.andE₁
  have last := (curve_digits a₀.p d prime₀ (item ctx₀ 1)).andE₂
  have inputs := hom_form_inputs_of_curve (composeBody projectBody packedEvalBody) s gen g _ F a₀.p G₀ _ T _ d _ _
    _ Cc Xc y (curveLast a₀.p d) hp
    (close (maximal M x) ctx₀ (le_trans Common.one_le_two (item ctx₀ 2)))
    (close (maximal M x) ctx₀ (generator_relation_lt a₀.p G₀ _ pos₀))
    (close (maximal M x) ctx₀ last.andE₁) (close (maximal M x) ctx₀ last.andE₂) valid rows
  have ctx₁ := prepend hp (prepend hd (prepend hG (prepend hF (prepend hFD (prepend size
    (prepend hGI (prepend hIE (prepend hcN (prepend inputs
    (by simp [Uses] : Uses (theory M x) []))))))))))
  have comp := computed_field_section a₀.p (d+d) F G₀ N₀ D I E c S T U (item ctx₁ 0).andE₁
    (le_trans (item ctx₁ 1) (le_add_right d d)) (item ctx₁ 3) (item ctx₁ 4) (item ctx₁ 5)
    (item ctx₁ 2) (item ctx₁ 6) (item ctx₁ 7) (item ctx₁ 8)
  have inputs₂ := close (maximal M x) ctx₁ (hom_form_inputs_of_reduced (composeBody projectBody packedEvalBody) g
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two (item ctx₁ 0).andE₁)
    (array_image_compose (composeBody projectBody packedEvalBody) packedEvalBody projectBody
      _ _ _ _ _ _ comp) (item ctx₁ 9))
  have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
    (prepend hGI (prepend hIE (prepend hcN (prepend hI (prepend hc (prepend hμ (prepend inv
    (prepend hdiv (prepend sq (prepend hB (prepend hk (prepend inputs₂
    (by simp [Uses] : Uses (theory M x) []))))))))))))))))))
  have sites := cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 14)
    (item ctx 15)
  have proj := tower_form_sums_of_computed_field (curveNetwork s a₀ H d) g b F G₀ N₀ D I E c S T
    U V d _ _ S₀ μ H (ReducedResidues.labels H) e B k y (item ctx 0) sites.andE₁ (item ctx 1)
    (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8)
    (item ctx 9) (item ctx 10) (item ctx 11) (item ctx 12) (array_image_map _ _ _ _ _)
    (item ctx 13) sites.andE₂.andE₂ sites.andE₂.andE₁ (item ctx 14) (item ctx 15) (item ctx 16)
    (item ctx 17)
  exact close (maximal M x) ctx proj

/-- The projection data over the tower from curve rows, with the read of the cleared source. -/
theorem tower_projected_jet_of_cleared_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W S₀ μ H e B k y Cc Xc : PTm 1)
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
          (towerClearedSource v b d F N₀ (fieldSequence v.p c N₀) D c S U W
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine ⟨coeffs, fun hd => ?_⟩
  have proj := tower_projection_of_curve_rows s a₀ v gen g b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k y Cc Xc hv hd hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows
  refine ⟨F, G₀, N₀, _, E, c, S, T, U, V, W, _, _, proj, ?_⟩
  intro j l w hl
  have ctx := prepend hp (prepend proj (prepend w (prepend (read j l w hl)
    (by simp [Uses] : Uses (theory M x) []))))
  have eq := tower_cleared_source_read v b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d _ W _ j l
    (item ctx 0) (item ctx 1) (item ctx 2)
  exact close (maximal M x) ctx (eq.eqTrans (item ctx 3))

/-- The original jet test from curve rows, with the read of the cleared source. -/
theorem original_jet_of_cleared_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d W S₀ μ H e B k y Cc Xc : PTm 1)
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
          (towerClearedSource v b d F N₀ (fieldSequence v.p c N₀) D c S U W
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_cleared_rows s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W S₀
    μ H e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet from curve rows, with the read of the cleared source. -/
theorem comparison_of_cleared_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (g Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d W S₀ μ H e B k y Cc Xc : PTm 1)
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
          (towerClearedSource v b d F N₀ (fieldSequence v.p c N₀) D c S U W
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_cleared_rows s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W S₀
    μ H e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms tower_projection_of_curve_rows
#print axioms tower_projected_jet_of_cleared_rows
#print axioms original_jet_of_cleared_rows
#print axioms comparison_of_cleared_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
