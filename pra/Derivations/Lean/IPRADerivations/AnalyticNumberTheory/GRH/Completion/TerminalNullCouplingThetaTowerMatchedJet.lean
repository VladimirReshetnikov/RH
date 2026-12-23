import IPRADerivations.Algebra.FiniteSeries.MapTaylorForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerSeriesJet

/-! # Matched rows over the tower

In degree one the two unknown tables at each form are eliminated by comparing
projections of products in two different algebras (`reduced_rows_iff_matched`).
Over the tower the residue map is a coefficient homomorphism, so the image of
the Taylor value of the correction at a form is the evaluation of the image
coefficients at the image form (`map_taylor_network_form`), and both sides of
the reduced row live in the residue packet.

* `liftedForms`: every row of the matrix maps to the row of the forms.
* `reducedCorrection`: the coefficients of the correction map to the entries
  of the reduced series of the branch. This does not depend on the form.
* `hom_reduced_rows_of_matched`: the two give the reduced rows, for any
  coefficient homomorphism into a packet of prime modulus.
* `tower_projected_jet_of_matched_rows`, `original_jet_of_matched_rows`,
  `comparison_of_matched_rows`: the curve theorems over the tower with the
  reduced rows replaced by these two statements.

The inputs that concern the curve are now three statements that do not depend
on the form: the correction maps to the reduced series, the slope check, and
the test on the curve series. A matrix that lifts the forms, the order
condition, and the entry equality with its integrality bound remain. None of
the inputs is produced. -/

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

/-- Every row of the matrix `P` maps to the row of the forms `U`. -/
def liftedForms (φ : PTm 2) (Ω : Set (Fm PTm 1)) (x' L U W P : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i W ∈ Ω →
    Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 φ (entry (Syn.shift (entry P i)) (var 0)) (Syn.shift x') ≐
        entry (Syn.shift (entry U i)) (var 0)) ∈ Ω

/-- The coefficients of the correction map to the entries of the reduced series of the branch. -/
def reducedCorrection (φ f : PTm 2) (s : CurveBranch) (p G R' T x' d C X u : PTm 1) : Fm PTm 1 :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    inst2 φ (inst2 f (var 0) (Syn.shift u)) (Syn.shift x') ≐
      entry (Syn.shift (s.reducedSeries p G R' T d C X)) (var 0))

/-- The reduced rows along a coefficient homomorphism into a packet of prime modulus, from a
matrix that lifts the forms and a correction that lifts the reduced series. -/
theorem hom_reduced_rows_of_matched (φ : PTm 2) (s : CurveBranch) (f : PTm 2)
    (q F R S p G R' T x' d L U W C X P u : PTm 1)
    (hq : le two q ∈ theory M x) (hF : le one F ∈ theory M x) (hR : lt R (pw q F) ∈ theory M x)
    (hp : prime p ∈ theory M x) (hG : le one G ∈ theory M x) (hR' : lt R' (pw p G) ∈ theory M x)
    (guard : s.guard p ∈ theory M x)
    (hom : coeffHom φ q F R S p G R' T x' ∈ theory M x)
    (lift : liftedForms φ (theory M x) x' L U W P)
    (series : reducedCorrection φ f s p G R' T x' d C X u ∈ theory M x) :
    homReducedRows φ s (theory M x) f q F R S p G R' T x' d L U W C X P u := by
  intro i hi
  unfold reducedCorrection at series
  have ctx := prepend hq (prepend hF (prepend hR (prepend hp (prepend hG (prepend hR' (prepend guard
    (prepend hom (prepend (lift i hi) (prepend series
    (by simp [Uses] : Uses (theory M x) []))))))))))
  have eqs := equations_computed s p G R' T d L U i C X (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6)
  have img := MonicCoefficients.map_taylor_network_form φ f q F R S p G R' T x' d L P U i i u
    (s.reducedSeries p G R' T d C X) (item ctx 0) (item ctx 3).andE₁ (item ctx 1) (item ctx 2)
    (item ctx 4) (item ctx 5) (item ctx 7) (item ctx 8) (item ctx 9)
  exact ⟨_,_,close (maximal M x) ctx eqs,close (maximal M x) ctx img⟩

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
    (lift : liftedForms (composeBody projectBody packedEvalBody) (theory M x)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Pm)
    (series : reducedCorrection (composeBody projectBody packedEvalBody) f s v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d Cc Xc u ∈ theory M x)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (test : seriesTest s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d
      (curveSeries v.p (d+d) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
        (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh))

include hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low lift series hD slopes
    test gen

/-- Retain the tower projection and its residual product before choosing
a rational coefficient or a coordinate for the valuation test. -/
theorem tower_source_of_matched_rows :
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
  refine tower_source_of_matrix_core s a₀ v gen f b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low
    (fun hd => ?_) hD slopes (fun hd => ?_)
  · have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
      (prepend hGI (prepend hIE (prepend hcN (by simp [Uses] : Uses (theory M x) [])))))))))
    have hk1 := le_trans (item ctx 1) (le_add_right d d)
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw hk1)
    have homs := tower_residue_hom_prime_power v.p (d+d) F G₀ N₀ (fieldSequence v.p c N₀) D I E c
      S T U (item ctx 0).andE₁ hk1 (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6)
      (item ctx 7) (item ctx 8) (field_sequence_lead v.p c N₀ _ (item ctx 8) hq)
      (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d)))
    dsimp only at homs
    exact hom_reduced_rows_of_matched _ s f _ F _ S v.p G₀ _ T _ d _ _ _ Cc Xc Pm u
      (close (maximal M x) ctx homs.andE₁)
      (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2)))
      (close (maximal M x) ctx homs.andE₂.andE₁) hp
      (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 5)))
      (close (maximal M x) ctx homs.andE₂.andE₂.andE₁) valid
      (close (maximal M x) ctx homs.andE₂.andE₂.andE₂) lift series
  · have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have hF1 := close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2))
    have hR := close (maximal M x) ctx
      (generator_relation_lt (Γ := _) _ F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))
        (le_trans Common.one_le_two hq))
    exact matrix_twists_of_packet_series s v.p F _ S _ d _ _ r hh Pm hp hd hF1 hR test

/-- The projection data over the tower from a matrix that lifts the forms, a correction that lifts
the reduced series, the slope check and one test on the curve series. -/
theorem tower_projected_jet_of_matched_rows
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
    (tower_source_of_matched_rows s a₀ v gen f b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh Pm u
      hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low lift series hD slopes test) ints top

end

/-- The original jet test over the tower from the same inputs. -/
theorem original_jet_of_matched_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (lift : liftedForms (composeBody projectBody packedEvalBody) (theory M x)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Pm)
    (series : reducedCorrection (composeBody projectBody packedEvalBody) f s v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d Cc Xc u ∈ theory M x)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (test : seriesTest s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d
      (curveSeries v.p (d+d) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
        (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh))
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
  have jet := tower_projected_jet_of_matched_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low lift series hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet over the tower with one test on the curve series. -/
theorem comparison_of_matched_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    (lift : liftedForms (composeBody projectBody packedEvalBody) (theory M x)
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      (volume v.Q b v.m)
        (fourierForms v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (packedEval v.p G₀
          (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
          (coeffPower v.p G₀
            (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
            (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
          H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
        ((b*v.m)*H) Pm)
    (series : reducedCorrection (composeBody projectBody packedEvalBody) f s v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (pairT (pairT v.p F) (packedEvalData v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) F))
      d Cc Xc u ∈ theory M x)
    (hD : le one D ∈ theory M x)
    (slopes : slopeRows f v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh (s.period v.p) u ∈ theory M x)
    (test : seriesTest s (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d
      (curveSeries v.p (d+d) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
        (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d r hh))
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
  have jet := tower_projected_jet_of_matched_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low lift series hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms hom_reduced_rows_of_matched
#print axioms tower_source_of_matched_rows
#print axioms tower_projected_jet_of_matched_rows
#print axioms original_jet_of_matched_rows
#print axioms comparison_of_matched_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
