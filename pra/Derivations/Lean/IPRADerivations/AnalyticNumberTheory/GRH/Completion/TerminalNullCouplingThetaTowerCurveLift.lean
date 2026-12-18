import IPRADerivations.Foundations.SequenceImageCompose
import IPRADerivations.Algebra.FiniteSeries.GapSeriesReduced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerCurveJet

/-! # The coefficient array of the branch, lifted to the tower

`tower_projected_jet_of_curve` assumes a coefficient array over the tower
whose residues are the table of the branch. This module removes that
hypothesis.

* `computed_field_section_at`, `computed_field_section`: over the tower built
  on the computed field, evaluation at the generator followed by the residue
  map is the reduction of a vector (`composedAs`). So the residue map has a
  section on vectors.
* `tower_projected_jet_of_curve_rows`, `original_jet_of_curve_rows`,
  `comparison_of_curve_rows`: the statements of
  `TerminalNullCouplingThetaTowerCurveJet` without the hypothesis on a
  coefficient array. The array over the tower is the entrywise section of the
  table of the branch; its residues are the entrywise reduction of that table
  (`array_image_compose`), and a gap series does not change when its
  coefficients are replaced by their reductions
  (`hom_form_inputs_of_reduced`).

The inputs are now: conditions on sizes, an inverse of the unit of the
relation, a curve row for every form in the residue packet, the integrality
of the coefficients of the target, and the read of the extended source. This
is the list of inputs of the degree-one `comparison_of_curve_jet`, with the
parameter packet replaced by the tower. The curve rows and the read carry the
curve and are not produced. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst fieldSequence [subst_monicWordSeq,subst_polynomial]

/-- Over the tower built on the computed field, evaluation of a vector at the generator followed
by the residue map is the reduction of the vector. -/
theorem computed_field_section_at (p k F G N₀ D I E c S T U b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N₀)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcN : Γ ⊢[PRAAx] lt c N₀) :
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (inst2 packedEvalBody b (packedEvalData (pw p k) F
          (generatorRelation (pw p k) F (substitutionVector (pw p k) F N₀ (fieldSequence p c N₀) D
            (coeffScale (pw p k) F p U))) S (MonicBasis.basis (pw p k) F one) G))
        (pairT (pairT p F) (packedEvalData p G
          (generatorRelation p G (substitutionVector p G N₀ (fieldSequence p c N₀) I
            (coeffZero p G))) T (MonicBasis.basis p G one) F)) ≐
      inst2 projectBody b (pairT p G) := by
  have pos := le_trans Common.one_le_two hp
  have hq : Γ ⊢[PRAAx] le two (pw p k) := le_trans hp (le_base_pw hk)
  have hd : Γ ⊢[PRAAx] dvd p (pw p k) :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le pos) hk)
  have sec := tower_residue_section p (pw p k) F G N₀ (fieldSequence p c N₀) D I E c S T U b
    hp hq hd hF hFD size hG hGI hIE hcN (field_sequence_lead p c N₀ _ hcN hq)
    (monic_word_seq_high_dvd p c (polynomial p c) N₀ (pw p k))
  dsimp only at sec
  refine (congrInst2 (composeBody projectBody packedEvalBody) (monic_eval_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact sec.eqTrans (project_body p G b).eqSymm

/-- The same as a relation between the three maps. -/
theorem computed_field_section (p k F G N₀ D I E c S T U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * c ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N₀)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * c ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hcN : Γ ⊢[PRAAx] lt c N₀) :
    Γ ⊢[PRAAx] composedAs (composeBody projectBody packedEvalBody) packedEvalBody projectBody
      (pairT (pairT p F) (packedEvalData p G
        (generatorRelation p G (substitutionVector p G N₀ (fieldSequence p c N₀) I
          (coeffZero p G))) T (MonicBasis.basis p G one) F))
      (packedEvalData (pw p k) F
        (generatorRelation (pw p k) F (substitutionVector (pw p k) F N₀ (fieldSequence p c N₀) D
          (coeffScale (pw p k) F p U))) S (MonicBasis.basis (pw p k) F one) G)
      (pairT p G) := by
  unfold composedAs
  ipra_enter [] with [hp,hk,hF,hFD,size,hG,hGI,hIE,hcN] using
    [subst_inst2,subst_packedEvalData,subst_generatorRelation,subst_substitutionVector,
     subst_fieldSequence,subst_basis,subst_coeffScale,subst_coeffZero,pw]
  exact computed_field_section_at _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hp hk hF hFD size hG hGI hIE hcN

variable {M : PRAModel} {x : M.V}

/-- The projection data over the tower for the curve network of a branch, from curve rows in the
residue packet, with no hypothesis on a coefficient array. -/
theorem tower_projected_jet_of_curve_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
  exact ⟨F, G₀, N₀, _, E, c, S, T, U, V, W, _, _, close (maximal M x) ctx proj, read⟩

/-- The original jet test for the curve network over the tower, from curve rows. -/
theorem original_jet_of_curve_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
          (extendedSource v.p d (volume v.Q b v.m) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
            (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U)
            (wordTable d (volume v.Q b v.m) (pw v.p (d+d)) F W)
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_curve_rows s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W S₀ μ
    H e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet for the curve network over the tower, from curve rows, in the
theory of a generated model. -/
theorem comparison_of_curve_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
          (extendedSource v.p d (volume v.Q b v.m) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
            (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U)
            (wordTable d (volume v.Q b v.m) (pw v.p (d+d)) F W)
            (weightedSum g (pw v.p (d+d)) F (wordLength d (volume v.Q b v.m)) ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) y)) j l ≐
        entry (target v.p d F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S (inst2 Gt j (var 0))) l) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_curve_rows s a₀ v gen g Gt b F G₀ N₀ D I E c S T U V d W S₀ μ
    H e B k y Cc Xc hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk rows coeffs read
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms computed_field_section
#print axioms tower_projected_jet_of_curve_rows
#print axioms original_jet_of_curve_rows
#print axioms comparison_of_curve_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
