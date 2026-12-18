import IPRADerivations.Algebra.FiniteSeries.SectionTaylorForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerCurveLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerMatchedJet

/-! # The lifted matrix of the Fourier forms over the tower

`comparison_of_section_rows` assumes a matrix over the tower packet whose rows
map to the rows of the Fourier forms. Here the matrix is constructed: its
entries are the evaluations at the generator of the entries of the forms
(`towerFormMatrix`). Its rows map to the reduced rows of the forms, because
evaluation at the generator is a section of the residue map up to reduction
(`computed_field_section`), and a linear form depends on its coefficients only
through their reductions (`map_taylor_section_form`). So no assumption that
the entries of the Fourier forms are reduced is needed.

* `hom_reduced_rows_of_section`: the reduced rows for the matrix of images
  under a section, for any coefficient homomorphism into a packet of prime
  modulus.
* `tower_projected_jet_of_section_rows`, `original_jet_of_section_rows`,
  `comparison_of_section_rows`: the curve theorems over the tower for
  `towerFormMatrix`, with no hypothesis on a matrix.

The hypotheses that concern the curve are the three of
`comparison_of_section_rows`, none depending on the form: the correction maps
to the reduced series, the slope check, and the test on the curve series. The
order condition on the correction and the entry equality with its integrality
bound remain. None of them is produced. -/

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

open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open TerminalModelInstances (all_iff)

open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Foundations.BlockComplement

variable {M : PRAModel} {x : M.V}

/-- The matrix over the tower packet whose entries are the evaluations at the generator of the
entries of the Fourier forms of the residue packet. -/
def towerFormMatrix (v : FamilyNetwork 1) (b F G₀ N₀ D I c S T U d S₀ μ H B k : PTm 1) : PTm 1 :=
  imageArray packedEvalBody
    (fourierForms v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (packedEval v.p G₀
      (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
      (coeffPower v.p G₀
        (generatorRelation v.p G₀ (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))) T
        (MonicBasis.basis v.p G₀ one) (pw v.p μ)) c (fieldRoot v.p c S₀ H))
      H v.Q b v.m (ReducedResidues.labels H) (frameInverse v.p B k))
    (packedEvalData (pw v.p (d+d)) F (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (MonicBasis.basis (pw v.p (d+d)) F one) G₀)
    ((b*v.m)*H) (volume v.Q b v.m)

/-- The reduced rows along a coefficient homomorphism into a packet of prime modulus, for the
matrix of images of the forms under a section and a correction that lifts the reduced series. -/
theorem hom_reduced_rows_of_section (φ ψ : PTm 2) (s : CurveBranch) (f : PTm 2)
    (q F R S p G R' T x' y d L U W C X u : PTm 1)
    (hq : le two q ∈ theory M x) (hF : le one F ∈ theory M x) (hR : lt R (pw q F) ∈ theory M x)
    (hp : prime p ∈ theory M x) (hG : le one G ∈ theory M x) (hR' : lt R' (pw p G) ∈ theory M x)
    (guard : s.guard p ∈ theory M x)
    (hom : coeffHom φ q F R S p G R' T x' ∈ theory M x)
    (sect : composedAs φ ψ projectBody x' y (pairT p G) ∈ theory M x)
    (series : reducedCorrection φ f s p G R' T x' d C X u ∈ theory M x) :
    homReducedRows φ s (theory M x) f q F R S p G R' T x' d L U W C X (imageArray ψ U y W L) u := by
  intro i hi
  unfold reducedCorrection at series
  have ctx := prepend hq (prepend hF (prepend hR (prepend hp (prepend hG (prepend hR' (prepend guard
    (prepend hom (prepend hi (prepend sect (prepend series
    (by simp [Uses] : Uses (theory M x) [])))))))))))
  have eqs := equations_computed s p G R' T d L U i C X (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6)
  have img := MonicCoefficients.map_taylor_section_form φ ψ f q F R S p G R' T x' y d L U W i u
    (s.reducedSeries p G R' T d C X) (item ctx 0) (item ctx 3).andE₁ (item ctx 1) (item ctx 2)
    (item ctx 4) (item ctx 5) (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 10)
  exact ⟨_,_,close (maximal M x) ctx eqs,close (maximal M x) ctx img⟩

/-- The projection data over the tower for the lifted matrix of the Fourier forms, from a
correction that lifts the reduced series, the slope check and one test on the curve series. -/
theorem tower_projected_jet_of_section_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh u : PTm 1)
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
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m)
              (towerFormMatrix v b F G₀ N₀ D I c S T U d S₀ μ H B k))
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
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine tower_projected_jet_of_matrix_core s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k Cc Xc Cr r hh
    (towerFormMatrix v b F G₀ N₀ D I c S T U d S₀ μ H B k) u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv
    sq hB hk low (fun hd => ?_) hD slopes (fun hd => ?_) ints top
  · have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
      (prepend hGI (prepend hIE (prepend hcN (by simp [Uses] : Uses (theory M x) [])))))))))
    have hk1 := le_trans (item ctx 1) (le_add_right d d)
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw hk1)
    have homs := tower_residue_hom_prime_power v.p (d+d) F G₀ N₀ (fieldSequence v.p c N₀) D I E c
      S T U (item ctx 0).andE₁ hk1 (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6)
      (item ctx 7) (item ctx 8) (field_sequence_lead v.p c N₀ _ (item ctx 8) hq)
      (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d)))
    dsimp only at homs
    unfold towerFormMatrix
    exact hom_reduced_rows_of_section _ packedEvalBody s f _ F _ S v.p G₀ _ T _ _ d _ _ _ Cc Xc u
      (close (maximal M x) ctx homs.andE₁)
      (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2)))
      (close (maximal M x) ctx homs.andE₂.andE₁) hp
      (close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 5)))
      (close (maximal M x) ctx homs.andE₂.andE₂.andE₁) valid
      (close (maximal M x) ctx homs.andE₂.andE₂.andE₂)
      (close (maximal M x) ctx (computed_field_section v.p (d+d) F G₀ N₀ D I E c S T U
        (item ctx 0).andE₁ hk1 (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6)
        (item ctx 7) (item ctx 8))) series
  · have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have hF1 := close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2))
    have hR := close (maximal M x) ctx
      (generator_relation_lt (Γ := _) _ F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))
        (le_trans Common.one_le_two hq))
    exact matrix_twists_of_packet_series s v.p F _ S _ d _ _ r hh _ hp hd hF1 hR test

/-- The original jet test over the tower from the same inputs. -/
theorem original_jet_of_section_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I E c S T U V d S₀ μ H e B k Cc Xc Cr r hh u : PTm 1)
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
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m)
              (towerFormMatrix v b F G₀ N₀ D I c S T U d S₀ μ H B k))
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
  have jet := tower_projected_jet_of_section_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low series hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet over the tower with one test on the curve series. -/
theorem comparison_of_section_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k Cc Xc Cr r hh u : PTm 1)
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
              (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d (volume v.Q b v.m)
              (towerFormMatrix v b F G₀ N₀ D I c S T U d S₀ μ H B k))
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
  have jet := tower_projected_jet_of_section_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low series hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms hom_reduced_rows_of_section
#print axioms tower_projected_jet_of_section_rows
#print axioms original_jet_of_section_rows
#print axioms comparison_of_section_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
