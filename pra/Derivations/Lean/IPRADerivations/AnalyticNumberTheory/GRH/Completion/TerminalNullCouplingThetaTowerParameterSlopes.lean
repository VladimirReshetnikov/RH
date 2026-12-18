import IPRADerivations.Algebra.DividedPowers.SlopeRowsMap
import IPRADerivations.Algebra.FiniteSeries.ParameterTowerHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerSectionJet

/-! # The slope check over the tower from the parameter packet

The slope check and the order condition of a correction program are two of
the hypotheses of the comparison over the tower. In degree one they are
statements over a parameter packet `(ℤ/q)[X]/(R₁)` with `X^D = p·u`.

When `u` is a scalar, evaluation at the tower parameter is a coefficient
homomorphism from that packet into the tower packet built with the same
scalar (`parameter_tower_hom_of_lead`), and the slope rows are natural under
coefficient homomorphisms (`slope_rows_compose`). So both hypotheses over the
tower follow from the same statements of degree one, for the composite
program and the images of the curve constants.

* `towerScalarUnit`, `towerParameterData`: the unit `u` of the tower packet
  and the data of evaluation at the tower parameter.
* `tower_slopes_of_parameter`: `correctionOrder` and `slopeRows` over the
  tower packet of the computed field, at the tower parameter, from
  `correctionOrder` and `slopeRows` over the packet of degree one at its
  generator.

Not here: the same for the test on the curve series and for the statement
that the correction maps to the reduced series. Nothing produces the
statements of degree one for a family of curves. -/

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

/-- The scalar `u` as an element of the tower packet. -/
def towerScalarUnit (v : FamilyNetwork 1) (d F u : PTm 1) : PTm 1 :=
  coeffScale (pw v.p (d+d)) F u (coeffUnit (pw v.p (d+d)) F zero zero)

/-- The data of evaluation at the tower parameter, for a source of degree `D`. -/
def towerParameterData (v : FamilyNetwork 1) (d F N₀ D c S u : PTm 1) : PTm 1 :=
  packedEvalData (pw v.p (d+d)) F
    (towerRelation v d F N₀ (fieldSequence v.p c N₀) D (towerScalarUnit v d F u)) S
    (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S (towerScalarUnit v d F u)) D

/-- The order condition and the slope rows over the tower packet, at the tower parameter, from
the same statements over a packet of degree `D` whose generator has `D`-th power `p·u`. -/
theorem tower_slopes_of_parameter (v : FamilyNetwork 1) (f : PTm 2)
    (D R₁ S₁ F N₀ c S u d a h m w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hD : le two D ∈ theory M x) (hR₁ : lt R₁ (pw (pw v.p (d+d)) D) ∈ theory M x)
    (rel : (generatorPower (pw v.p (d+d)) D R₁ S₁ D ≐
      coeffScale (pw v.p (d+d)) D v.p
        (coeffScale (pw v.p (d+d)) D u (coeffUnit (pw v.p (d+d)) D R₁ S₁))) ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (low : correctionOrder f (pw v.p (d+d)) D w ∈ theory M x)
    (rows : slopeRows f v.p (d+d) D R₁ S₁ (MonicBasis.basis (pw v.p (d+d)) D one) d a h m w ∈
      theory M x) :
    let U := towerScalarUnit v d F u
    let y := towerParameterData v d F N₀ D c S u
    correctionOrder (composeBody f packedEvalBody) (pw v.p (d+d)) F (pairT w y) ∈ theory M x ∧
    slopeRows (composeBody f packedEvalBody) v.p (d+d) F
      (towerRelation v d F N₀ (fieldSequence v.p c N₀) D U) S
      (towerParameter v d F N₀ (fieldSequence v.p c N₀) D c S U) d
      (inst2 packedEvalBody a y) (inst2 packedEvalBody h y) m (pairT w y) ∈ theory M x := by
  intro U y
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  have ctx := prepend hp (prepend hd (prepend hD (prepend hR₁ (prepend rel (prepend hF
    (prepend hFD (prepend size (prepend hcN (prepend low (prepend rows
    (by simp [Uses] : Uses (theory M x) [])))))))))))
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
  exact ⟨close (maximal M x) ctx (DividedPowers.Cleared.correction_order_compose packedEvalBody f _ D R₁ S₁ _ F _ S _ w
      homs.andE₂.andE₂.andE₂ (item ctx 9)),
    close (maximal M x) ctx (DividedPowers.Cleared.slope_rows_compose packedEvalBody f v.p (d+d) D R₁ S₁ F _ S _ _ _ d
      a h m w hq hD1 (item ctx 3) hF1 homs.andE₂.andE₁ homs.andE₂.andE₂.andE₂
      homs.andE₂.andE₂.andE₁ (item ctx 10))⟩

#print axioms tower_slopes_of_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
