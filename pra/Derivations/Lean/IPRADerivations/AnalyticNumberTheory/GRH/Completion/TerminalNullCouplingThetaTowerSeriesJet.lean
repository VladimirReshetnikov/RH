import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerMatrixJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTest

/-! # One test on the curve series for all forms, over the tower

In degree one, `matrix_twists_of_series` derives the twist relation at every
row of a matrix of forms from one test on the one-variable curve series
(`seriesTest`: an integral twist with a scalar lift at a ramified prime, after
a split extension of the coefficient algebra at an inert prime). The lemmas
behind it, `series_relation` and `mapped_series_relation`, hold in any packet
and for any parameter.

* `matrix_twists_of_packet_series`: `matrix_twists_of_series` with the
  parameter packet replaced by any packet with `1 ≤ F` and a relation below
  its size.
* `tower_projected_jet_of_series_rows`, `original_jet_of_series_rows`,
  `comparison_of_series_rows`: the curve theorems over the tower with the
  twist relations at the forms replaced by one test on the curve series over
  the tower packet.

The inputs are now: the reduced rows in the residue packet, the order
condition on the correction program, and three statements that do not depend
on the form (the slope check, the test on the curve series, the entry
equality with its integrality bound). The test on the curve series over the
tower packet is the statement that the inert and ramified criteria prove over
their own packets; it is not transported to the tower here. None of the
inputs is produced. -/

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

/-- The twist relation at every row of a matrix from one test on the curve series, in any packet
with any parameter. -/
theorem matrix_twists_of_packet_series (s : CurveBranch)
    (p F R S X d L W a h P : PTm 1)
    (hp : prime p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one F ∈ theory M x) (hR : lt R (pw (pw p (d+d)) F) ∈ theory M x)
    (test : seriesTest s (theory M x) p (d+d) F R S d (curveSeries p (d+d) F R S X d a h)) :
    matrixTwists s (theory M x) p (d+d) F R S X d L W a h P := by
  intro i _hi
  cases s with
  | ramified =>
    obtain ⟨w,hw,check⟩ := test
    have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend check
      (by simp [Uses] : Uses (theory M x) [])))))
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have rel := series_relation p (d+d) F R S X d L a h P i _ _ _
      (item ctx 0) hq (item ctx 2) (item ctx 3) (item ctx 4)
    exact ⟨w,_,hw,close (maximal M x) ctx rel⟩
  | inert =>
    obtain ⟨φ,ψ,J,r,t,u,v,Z,g,H,maps,hg,res,check⟩ := test
    have ctx := prepend hp (prepend hd (prepend hF (prepend hR (prepend check (prepend maps
      (by simp [Uses] : Uses (theory M x) []))))))
    have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
    have rel := mapped_series_relation φ ψ p (d+d) F R S X d L a h P i J r t u v _ _ _
      (item ctx 0) hq (item ctx 2) (item ctx 3) (item ctx 5) (item ctx 4)
    exact ⟨φ,ψ,J,r,t,u,v,Z,g,H,_,maps,hg,res,close (maximal M x) ctx rel⟩

/-- The projection data over the tower with one test on the curve series. -/
theorem tower_projected_jet_of_series_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
    towerProjectedJet v (theory M x) b D I d Gt := by
  refine tower_projected_jet_of_matrix_core s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ H e B
    k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low (fun _ => rrows) hD slopes (fun hd => ?_) ints top
  have ctx := prepend hp (prepend hd (prepend hF (by simp [Uses] : Uses (theory M x) [])))
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw (le_trans (item ctx 1) (le_add_right d d)))
  have hF1 := close (maximal M x) ctx (le_trans Common.one_le_two (item ctx 2))
  have hR := close (maximal M x) ctx
    (generator_relation_lt (Γ := _) _ F
      (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))
      (le_trans Common.one_le_two hq))
  exact matrix_twists_of_packet_series s v.p F _ S _ d _ _ r hh Pm hp hd hF1 hR test

/-- The original jet test over the tower with one test on the curve series. -/
theorem original_jet_of_series_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
  have jet := tower_projected_jet_of_series_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact original_jet_of_tower (curveNetwork s a₀ H d) b D I d Gt hp perm jet

/-- The comparison with the jet over the tower with one test on the curve series. -/
theorem comparison_of_series_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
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
  have jet := tower_projected_jet_of_series_rows s a₀ v gen f Gt b F G₀ N₀ D I E c S T U V d S₀ μ
    H e B k Cc Xc Cr r hh Pm u hv hp valid hF hFD size hG hGI hIE hcN hI hc hμ inv hdiv sq hB hk low rrows hD slopes test ints top
  subst hv
  have ctx := prepend hp (prepend sq (prepend hB (by simp [Uses] : Uses (theory M x) [])))
  have perm := close (maximal M x) ctx
    (cyclotomic_routes (curveEdges s a₀ d) H e B (item ctx 0) (item ctx 1) (item ctx 2)).andE₁
  exact comparison_of_tower_jet (curveNetwork s a₀ H d) gen b D I C d Gt hp perm hs jet

#print axioms matrix_twists_of_packet_series
#print axioms tower_projected_jet_of_series_rows
#print axioms original_jet_of_series_rows
#print axioms comparison_of_series_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
