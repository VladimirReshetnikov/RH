import IPRADerivations.Algebra.DividedPowers.SeriesTwistMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerParameterJet

/-! # The test on the curve series over the tower, ramified branch

For the ramified branch the test on the curve series is an integral twist at
a scalar point, with no extension of the coefficient algebra. An integral
twist is natural under coefficient homomorphisms of the same modulus
(`ramified_twist_map`), so the test over the tower packet follows from the
test over the parameter packet of degree one, along evaluation at the tower
parameter.

* `tower_series_test_of_parameter_ramified`: the test over the tower packet of
  the computed field from the test of degree one.
* `comparison_of_parameter_ramified`: the comparison for the curve network of
  the ramified branch over a residue field of degree at least two, with every
  curve hypothesis stated over the parameter packet of degree one and its
  residue packet.

What `comparison_of_parameter_ramified` still takes over the tower packet: the
inverse of the unit, the integrality bound and the entry equality for the
actual jet. The inert branch is not covered here: its test maps the series
into an extension, which has to be built over the tower packet. Nothing
produces the statements of degree one for a family of curves. -/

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

/-- The ramified test on the curve series over the tower packet, at the tower parameter, from the
test over a packet of degree `D` whose generator has `D`-th power `p·u`. -/
theorem tower_series_test_of_parameter_ramified (v : FamilyNetwork 1)
    (D R₁ S₁ F N₀ c S u d a h : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hD : le two D ∈ theory M x) (hR₁ : lt R₁ (pw (pw v.p (d+d)) D) ∈ theory M x)
    (rel : (generatorPower (pw v.p (d+d)) D R₁ S₁ D ≐
      coeffScale (pw v.p (d+d)) D v.p
        (coeffScale (pw v.p (d+d)) D u (coeffUnit (pw v.p (d+d)) D R₁ S₁))) ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (test : seriesTest CurveBranch.ramified (theory M x) v.p (d+d) D R₁ S₁ d
      (curveSeries v.p (d+d) D R₁ S₁ (MonicBasis.basis (pw v.p (d+d)) D one) d a h)) :
    let U := towerScalarUnit v d F u
    let y := towerParameterData v d F N₀ D c S u
    seriesTest CurveBranch.ramified (theory M x) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S d
      (curveSeries v.p (d+d) F
        (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
        (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d
        (inst2 packedEvalBody a y) (inst2 packedEvalBody h y)) := by
  intro U y
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  obtain ⟨e, he, tw⟩ := test
  refine ⟨e, he, ?_⟩
  have ctx := prepend hp (prepend hd (prepend hD (prepend hR₁ (prepend rel (prepend hF
    (prepend hFD (prepend size (prepend hcN (prepend tw
    (by simp [Uses] : Uses (theory M x) []))))))))))
  have hk1 := le_trans (item ctx 1) (le_add_right d d)
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw hk1)
  have homs := MonicCoefficients.parameter_tower_hom_of_lead v.p (d+d) D R₁ S₁ F N₀
    (fieldSequence v.p c N₀) c S u (item ctx 0).andE₁ hk1 (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8)
    (field_sequence_lead v.p c N₀ _ (item ctx 8) hq)
    (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d)))
  dsimp only at homs
  have hD1 := le_trans Common.one_le_two (item ctx 2)
  have hF1 := le_trans Common.one_le_two (item ctx 5)
  exact close (maximal M x) ctx (DividedPowers.Cleared.ramified_twist_map packedEvalBody v.p (d+d)
    D R₁ S₁ F _ S _ _ _ d a h e (item ctx 0) (le_add_right d d) hq hD1 (item ctx 3) hF1
    homs.andE₂.andE₁ homs.andE₂.andE₂.andE₂ homs.andE₂.andE₂.andE₁ (item ctx 9))

/-- The comparison for the curve network of the ramified branch over the tower, with every curve
hypothesis stated over the parameter packet of degree one and its residue packet. -/
theorem comparison_of_parameter_ramified (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f₁ Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k Cr r hh : PTm 1)
    (R₁ S₁ S₂ u₀ a₁ h₁ w C₁ X₁ : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hs₀ : s = CurveBranch.ramified)
    (hU : U = towerScalarUnit v d F u₀)
    (hr : r = inst2 packedEvalBody a₁ (towerParameterData v d F N₀ D c S u₀))
    (hhh : hh = inst2 packedEvalBody h₁ (towerParameterData v d F N₀ D c S u₀))
    (hd : le one d ∈ theory M x)
    (hD2 : le two D ∈ theory M x) (hR₁ : lt R₁ (pw (pw v.p (d+d)) D) ∈ theory M x)
    (rel : (generatorPower (pw v.p (d+d)) D R₁ S₁ D ≐
      coeffScale (pw v.p (d+d)) D v.p
        (coeffScale (pw v.p (d+d)) D u₀ (coeffUnit (pw v.p (d+d)) D R₁ S₁))) ∈ theory M x)
    (low₁ : correctionOrder f₁ (pw v.p (d+d)) D w ∈ theory M x)
    (rows₁ : slopeRows f₁ v.p (d+d) D R₁ S₁ (MonicBasis.basis (pw v.p (d+d)) D one) d a₁ h₁
      (s.period v.p) w ∈ theory M x)
    (hI2 : le two I ∈ theory M x)
    (table : projectedTable f₁ v.p I d w (s.reducedSeries v.p I zero S₂ d C₁ X₁) ∈ theory M x)
    (hs : scales v.p D I C ∈ theory M x)
    (hp : prime v.p ∈ theory M x) (valid : s.guard v.p ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x) (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x) (hIE : (I + E ≐ D) ∈ theory M x)
    (hcN : lt c N₀ ∈ theory M x) (hc : le two c ∈ theory M x)
    (hμ : le I (pw v.p μ) ∈ theory M x)
    (inv : (coeffMul (pw v.p (d+d)) F
      (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S U V ≐
      coeffUnit (pw v.p (d+d)) F
        (generatorRelation (pw v.p (d+d)) F
        (substitutionVector (pw v.p (d+d)) F N₀ (fieldSequence v.p c N₀) D (coeffScale (pw v.p (d+d)) F v.p U))) S) ∈ theory M x)
    (hdiv : dvd H (WordField.size v.p c) ∈ theory M x)
    (sq : (H*e ≐ B*B) ∈ theory M x) (hB : neg (dvd v.p B) ∈ theory M x) (hk : neg (dvd v.p k) ∈ theory M x)
    (test₁ : seriesTest s (theory M x) v.p (d+d) D R₁ S₁ d
      (curveSeries v.p (d+d) D R₁ S₁ (MonicBasis.basis (pw v.p (d+d)) D one) d a₁ h₁))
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
  subst hs₀
  have t := tower_series_test_of_parameter_ramified v D R₁ S₁ F N₀ c S u₀ d a₁ h₁ hp hd hD2 hR₁
    rel hF hFD size hcN test₁
  subst hU hr hhh
  exact comparison_of_parameter_rows CurveBranch.ramified a₀ v gen f₁ Gt b F G₀ N₀ D I C E c S T _
    V d S₀ μ H e B k Cr _ _ R₁ S₁ S₂ u₀ a₁ h₁ w C₁ X₁ hv rfl rfl rfl hd hD2 hR₁ rel low₁ rows₁ hI2
    table hs hp valid hF hFD size hG hGI hIE hcN hc hμ inv hdiv sq hB hk t ints top

#print axioms tower_series_test_of_parameter_ramified
#print axioms comparison_of_parameter_ramified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
