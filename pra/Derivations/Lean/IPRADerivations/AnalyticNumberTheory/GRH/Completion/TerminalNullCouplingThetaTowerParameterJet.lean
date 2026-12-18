import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerParameterReduced

/-! # The comparison over the tower from curve data of degree one

`comparison_of_section_rows` takes three curve hypotheses over the tower
packet besides the test on the curve series. For the inert branch they follow
from statements over the parameter packet of degree one
(`tower_slopes_of_parameter`, `tower_reduced_correction_of_parameter`).

`comparison_of_parameter_rows` states the comparison with those inputs: the
order condition and the slope rows of a program `f₁` over a packet of degree
`D` whose generator has `D`-th power `p·u₀`, and the projected table of `f₁`
over its residue packet of degree `I`. The correction program over the tower,
its data and the constants of the reduced series no longer appear: they are
the composite program and the images. The unit and the two curve constants of
the tower still occur in the remaining hypotheses, and enter as equalities
with the images of those of degree one.

Still hypotheses over the tower: the test on the curve series, the inverse of
the unit, the integrality bound and the entry equality. Assumed for the
transport: `1 ≤ d`, `2 ≤ I`, and that the generator of the residue packet of
degree one has `I`-th power zero. None of the inputs is produced for a family
of curves. -/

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

/-- The comparison for the curve network of the inert branch over the tower, from the order
condition, the slope rows and the projected table of a program over the parameter packet of
degree one. -/
theorem comparison_of_parameter_rows (s : CurveBranch) (a₀ v : FamilyNetwork 1) (gen : Generated M x)
    (f₁ Gt : PTm 2)
    (b F G₀ N₀ D I C E c S T U V d S₀ μ H e B k Cr r hh : PTm 1)
    (R₁ S₁ R₂ S₂ u₀ a₁ h₁ w C₁ X₁ : PTm 1)
    (hv : v = curveNetwork s a₀ H d)
    (hs₀ : s = CurveBranch.inert)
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
    (hI2 : le two I ∈ theory M x) (hR₂ : lt R₂ (pw v.p I) ∈ theory M x)
    (rel₂ : (generatorPower v.p I R₂ S₂ I ≐ coeffZero v.p I) ∈ theory M x)
    (table : projectedTable f₁ v.p I d w (inertSeries v.p I R₂ S₂ d C₁ X₁) ∈ theory M x)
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
  subst hs₀ hU hr hhh
  have sl := tower_slopes_of_parameter v f₁ D R₁ S₁ F N₀ c S u₀ d a₁ h₁
    (CurveBranch.inert.period v.p) w hp hd hD2 hR₁ rel hF hFD size hcN low₁ rows₁
  have red := tower_reduced_correction_of_parameter v gen f₁ D I E R₂ S₂ F G₀ N₀ c S T u₀ d C₁ X₁
    w hp hd hF hFD size hG hGI hIE hcN hI2 hR₂ rel₂ table
  have c1 := prepend hD2 (prepend hI2 (by simp [Uses] : Uses (theory M x) []))
  have hD := close (maximal M x) c1 (le_trans Common.one_le_two (item c1 0))
  have hI := close (maximal M x) c1 (le_trans Common.one_le_two (item c1 1))
  exact comparison_of_section_rows CurveBranch.inert a₀ v gen (composeBody f₁ packedEvalBody) Gt
    b F G₀ N₀ D I C E c S T _ V d S₀ μ H e B k _ _ Cr _ _ _ hv hs hp valid hF hFD size hG hGI hIE
    hcN hI hc hμ inv hdiv sq hB hk sl.1 red hD sl.2 test ints top

#print axioms comparison_of_parameter_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
