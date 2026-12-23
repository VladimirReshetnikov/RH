import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerEulerJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatrixInputs

/-! # One slope check for the whole matrix of forms, over the tower

In degree one the Euler tests at each form follow from slope tests
(`euler_of_slope_inputs`), and for forms given by the rows of a matrix `P` the
slope tests follow from one slope check of the one-variable program and a
twist relation at each form (`slope_inputs_of_matrix`); the curve rows follow
from reduced rows of the Taylor substitution (`curve_rows_of_reduced`). The
lemmas of the general library behind these steps hold in any packet and for
any parameter.

* `euler_of_hom_slope`: `eulerInputs` from `slopeInputs`, in any packet.
* `homReducedRows`, `hom_curve_inputs_of_reduced`: for the correction program
  of the matrix `P`, the curve rows under a coefficient map from the reduced
  curve equation at each form and the equality of the image of the Taylor
  substitution with the reduced exponent.
* `slope_inputs_of_packet_matrix`: `slope_inputs_of_matrix` with the parameter
  packet replaced by any packet with `1 ≤ F` and a relation below its size.
* `tower_projected_jet_of_matrix_rows`, `original_jet_of_matrix_rows`,
  `comparison_of_matrix_rows`: the curve theorems over the tower for the forms
  given by a matrix over the tower packet.

The inputs of the last three are: the reduced rows in the residue packet, the
order condition on the correction program, one slope check for the whole
matrix, a twist relation at each form, the integrality bound and the entry
equality of the product. They carry the curve and are not produced. -/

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

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)

open LeanProofs.IPRA.Foundations.SequenceImageArray (subst_composedAs)

open LeanProofs.IPRA.Foundations.SequenceImageArray (imageArray)

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)

open LeanProofs.IPRA.Foundations.BlockComplement

variable {M : PRAModel} {x : M.V}

/-- The Euler tests from the slope tests, in any packet with any parameter. -/
theorem euler_of_hom_slope (φ₀ : PTm 2) (s : CurveBranch) (l f : PTm 2)
    (p F R S X d L W r h z u p' G R' T x' U C' X' : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p (d+d)) F) ∈ theory M x)
    (rows : homCurveInputs φ₀ s (theory M x) f (pw p (d+d)) F p' G R' T x' d L U W C' X' u)
    (tests : slopeInputs s (theory M x) l f p (d+d) F R S X d L W r h z u) :
    eulerInputs s (theory M x) l f p (d+d) F R S X d L W r h z u := by
  intro i hi
  obtain ⟨_,_,row⟩ := rows i hi
  obtain ⟨form,hom,eq,rel⟩ := tests i hi
  have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend row (prepend form
    (prepend hom (prepend eq (by simp [Uses] : Uses (theory M x) []))))))))
  have corr := item ctx 4
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  have data := curve_projected_slopes _ _ _ _ _ _ _ _ _ _ _ _ _ (item ctx 0) hq (item ctx 2)
    (item ctx 3) corr.andE₁ corr.andE₂.andE₁ (item ctx 5) (item ctx 6) (item ctx 7)
  exact ⟨form,close (maximal M x) ctx (word_linear_vanish _ _ _ _ _ (item ctx 6)),
    euler_at_form_of_relation s _ _ _ _ _ _ _ _ _ _
      (close (maximal M x) ctx (le_trans Common.one_le_two hq)) (close (maximal M x) ctx data) rel⟩

/-- At each form of the matrix `P`, the reduced curve equation and the equality of the image of
the Taylor substitution with the reduced exponent. -/
def homReducedRows (φ : PTm 2) (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2)
    (q F R S p G R' T x' d L U W C X P u : PTm 1) : Prop :=
  let N := wordLength d L
  ∀ i : PTm 1, lt i W ∈ Ω →
    let A := taylorAt f q F R S N (succ d) (networkForm q F R S d L P i) u
    ∃ Y E : PTm 1, s.equations p G R' T d L U i C X Y E ∈ Ω ∧ (jetMap φ N x' A ≐ E) ∈ Ω

/-- The curve rows of the correction program from the reduced rows. -/
theorem hom_curve_inputs_of_reduced (φ : PTm 2) (s : CurveBranch) (f : PTm 2)
    (q F R S p G R' T x' d L U W C X P u : PTm 1)
    (low : correctionOrder f q F u ∈ theory M x)
    (rows : homReducedRows φ s (theory M x) f q F R S p G R' T x' d L U W C X P u) :
    homCurveInputs φ s (theory M x) (correctionProgram f q F R S d L P u) q F p G R' T x' d L U W
      C X (var 0) := by
  intro i hi
  obtain ⟨Y,E,eq,read⟩ := rows i hi
  refine ⟨Y,E,?_⟩
  rw [correction_program_at]
  have ctx := prepend low (prepend eq (prepend read (by simp [Uses] : Uses (theory M x) [])))
  have ord := matrix_correction_order f _ _ R S d L P _ i (item ctx 0)
  exact close (maximal M x) ctx (.andI ord.andE₁ (.andI ord.andE₂ (.andI (item ctx 1) (item ctx 2))))

/-- The slope tests for the forms of a matrix from one slope check and a twist relation at each
form, in any packet with any parameter. -/
theorem slope_inputs_of_packet_matrix (s : CurveBranch) (f : PTm 2)
    (p F R S X d L W a h P u : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p (d+d)) F) ∈ theory M x)
    (rows : slopeRows f p (d+d) F R S X d a h (s.period p) u ∈ theory M x)
    (rel : matrixTwists s (theory M x) p (d+d) F R S X d L W a h P) :
    slopeInputs s (theory M x) (matrixProgram (pw p (d+d)) F R S d L P)
      (correctionProgram f (pw p (d+d)) F R S d L P u) p (d+d) F R S X d L W a h (var 0)
      (var 0) := by
  intro i hi
  dsimp only
  rw [matrix_program_at,correction_program_at]
  have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend rows
    (by simp [Uses] : Uses (theory M x) [])))))
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  refine ⟨close (maximal M x) ctx (network_form_support _ _ _ _ _ _ _ _),
    close (maximal M x) ctx (network_form_homogeneous _ _ _ _ _ _ _ _),?_,rel i hi⟩
  exact close (maximal M x) ctx (slope_agreement_of_rows f _ _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 0) hq (item ctx 2) (item ctx 3) (network_form_support _ _ _ _ _ _ _ _)
    (network_form_homogeneous _ _ _ _ _ _ _ _) (item ctx 4))

section

variable (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u : PTm 1)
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
    (low : correctionOrder f (pw v.p (d+d)) F u ∈ theory M x)
    (rrows : le one d ∈ theory M x → homReducedRows (composeBody projectBody packedEvalBody) s (theory M x) f (pw v.p (d+d)) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p G₀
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
        ((b*v.m)*H) Cc Xc Pm u)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (twists : le one d ∈ theory M x → matrixTwists s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh Pm)

include hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes twists
    gen

/-- Retain the tower projection and its residual product before choosing
a rational coefficient or a coordinate for the valuation test. -/
theorem tower_source_of_matrix_core :
    le one d ∈ theory M x →
    towerSourceData v (theory M x) b F G₀ N₀ (fieldSequence v.p c N₀) D I E c S T U V d
      (residualProduct
        (curveProgram
          (matrixProgram (pw v.p (d+d)) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
          v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh (var 0))
        (pw v.p (d+d)) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
        (fourierWeights H b v.m (e*(k*k))) (var 0)) := by
  refine tower_source_of_euler_core s a₀ v gen
    (matrixProgram (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
    (correctionProgram f (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm u)
    b F G₀ N₀ D I E c S T U V d S₀ μ H e B k (var 0) Cc Xc Cr r hh (var 0) hv
    hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk
    (fun hd => (hom_curve_inputs_of_reduced _ s f _ F _ S v.p G₀ _ T _ d _ _ _ Cc Xc Pm u low
      (rrows hd))) hD (fun hd => ?_)
  have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  have hF1 := close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2))
  have hR := close (maximal M x) ctx
    (generator_relation_lt (Γ := _) _ F
      (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))
      (le_trans Common.one_le_two hq))
  exact euler_of_hom_slope _ s _ _ v.p F _ S _ d _ _ r hh (var 0) (var 0) _ _ _ _ _ _ Cc Xc
    hp hd hF1 hR (hom_curve_inputs_of_reduced _ s f _ F _ S v.p G₀ _ T _ d _ _ _ Cc Xc Pm u low
      (rrows hd))
    (slope_inputs_of_packet_matrix s f v.p F _ S _ d _ _ r hh Pm u hp hd hF1 hR slopes (twists hd))

/-- The same with the twist relations required only for `1 ≤ d`, the case in which they are
used. -/
theorem tower_projected_jet_of_matrix_core
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram
              (matrixProgram (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
              v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh (var 0))
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt :=
  tower_projected_jet_of_source v b F G₀ N₀ D I E c S T U V d _ Gt hp hF hFD size hcN inv hD
    (tower_source_of_matrix_core s a₀ v gen f b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u
      hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes twists) ints top

end

/-- The projection data over the tower for the forms of a matrix. -/
theorem tower_projected_jet_of_matrix_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u : PTm 1)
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
    (low : correctionOrder f (pw v.p (d+d)) F u ∈ theory M x)
    (rrows : homReducedRows (composeBody projectBody packedEvalBody) s (theory M x) f (pw v.p (d+d)) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p G₀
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
        ((b*v.m)*H) Cc Xc Pm u)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (twists : matrixTwists s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh Pm)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram
              (matrixProgram (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
              v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh (var 0))
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    towerProjectedJet v (theory M x) b D I d Gt :=
  tower_projected_jet_of_matrix_core s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc
    Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low (fun _ => rrows) hD
    slopes (fun _ => twists) ints top

/-- The original jet test over the tower for the forms of a matrix. -/
theorem original_jet_of_matrix_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u : PTm 1)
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
    (low : correctionOrder f (pw v.p (d+d)) F u ∈ theory M x)
    (rrows : homReducedRows (composeBody projectBody packedEvalBody) s (theory M x) f (pw v.p (d+d)) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p G₀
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
        ((b*v.m)*H) Cc Xc Pm u)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (twists : matrixTwists s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh Pm)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram
              (matrixProgram (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
              v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh (var 0))
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    originalJet v (theory M x) b D I d Gt := by
  have jet := tower_projected_jet_of_matrix_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes twists ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet over the tower for the forms of a matrix. -/
theorem comparison_of_matrix_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u : PTm 1)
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
    (low : correctionOrder f (pw v.p (d+d)) F u ∈ theory M x)
    (rrows : homReducedRows (composeBody projectBody packedEvalBody) s (theory M x) f (pw v.p (d+d)) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p G₀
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
        ((b*v.m)*H) Cc Xc Pm u)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (twists : matrixTwists s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) ((b*v.m)*H) r hh Pm)
    (ints : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      integral v.p (multiply (natCode (pw v.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x)
    (top : ∀ j : PTm 1, degreeWord d (volume v.Q b v.m) j d ∈ theory M x →
      (entry (residualProduct
            (curveProgram
              (matrixProgram (pw v.p (d+d)) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m) Pm)
              v.p (d+d) F
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
              (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d (volume v.Q b v.m) r hh (var 0))
            (pw v.p (d+d)) F
            (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S v.p d (volume v.Q b v.m) Cr ((b*v.m)*H)
            (fourierWeights H b v.m (e*(k*k))) (var 0))
          (FiniteSeries.wordIndex d (volume v.Q b v.m) j d) ≐
        blockCoefficient v.p (d+d) F
          (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
          (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) U d (quo d D) (rem d D)
          (inst2 Gt j (var 0))) ∈ theory M x) :
    comparison v (theory M x) b D d Gt := by
  have jet := tower_projected_jet_of_matrix_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes twists ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms euler_of_hom_slope
#print axioms hom_curve_inputs_of_reduced
#print axioms slope_inputs_of_packet_matrix
#print axioms tower_source_of_matrix_core
#print axioms tower_projected_jet_of_matrix_core
#print axioms tower_projected_jet_of_matrix_rows
#print axioms original_jet_of_matrix_rows
#print axioms comparison_of_matrix_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
