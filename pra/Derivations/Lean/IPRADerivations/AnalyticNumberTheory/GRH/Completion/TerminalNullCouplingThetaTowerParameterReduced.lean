import IPRADerivations.Algebra.FiniteSeries.TowerResidueFactor
import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerParameterSlopes

/-! # The reduced correction over the tower from the parameter packet

The third curve hypothesis of the comparison over the tower says that the
coefficients of the correction map, under the residue map of the tower, to
the entries of the reduced series of the branch (`reducedCorrection`).

In degree one the corresponding statement is a projected table: the first `I`
coordinates modulo `p` of the coefficients of the correction are the entries
of the reduced series over the residue packet of degree one
(`projectedTable`, as `functional_data` proves it for the slope program).

Evaluation at the tower parameter followed by the residue map of the tower
factors through that reduction (`tower_residue_factor_at`), and the second
factor is a coefficient homomorphism (`nilpotent_eval_hom`), under which the
reduced series of the inert branch is natural (`map_inert_series`).

* `tower_reduced_correction_of_parameter`: `reducedCorrection` for the inert
  branch over the tower packet of the computed field, for the composite
  program, from the projected table of degree one.

Hypotheses beyond the table: `2 ≤ I`, and that the generator of the residue
packet of degree one has `I`-th power zero. The second is not derived here for
the relation code zero. The ramified branch is not treated: naturality of its
reduced series is not in the library. -/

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

/-- The reduced correction of the inert branch over the tower, from the projected table over a
packet of degree `I` whose generator has `I`-th power zero. -/
theorem tower_reduced_correction_of_parameter (v : FamilyNetwork 1) (gen : Generated M x)
    (f : PTm 2) (D I E R₀ S₀ F G₀ N₀ c S T u d C₁ X₁ w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x)
    (hIE : (I + E ≐ D) ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (hI : le two I ∈ theory M x) (hR₀ : lt R₀ (pw v.p I) ∈ theory M x)
    (rel₀ : (generatorPower v.p I R₀ S₀ I ≐ coeffZero v.p I) ∈ theory M x)
    (table : projectedTable f v.p I d w (inertSeries v.p I R₀ S₀ d C₁ X₁) ∈ theory M x) :
    let y := towerParameterData v d F N₀ D c S u
    let r := generatorRelation v.p G₀
      (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))
    let x' := pairT (pairT v.p F) (packedEvalData v.p G₀ r T (MonicBasis.basis v.p G₀ one) F)
    let z := packedEvalData v.p G₀ r T
      (packedEval v.p G₀ r T (MonicBasis.basis v.p G₀ one) (succ c) (fieldSequence v.p c N₀)) I
    reducedCorrection (composeBody projectBody packedEvalBody) (composeBody f packedEvalBody)
      CurveBranch.inert v.p G₀ r T x' d (inst2 packedEvalBody C₁ z) (inst2 packedEvalBody X₁ z)
      (pairT w y) ∈ theory M x := by
  intro y r x' z
  unfold reducedCorrection
  rw [all_iff gen]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]
  intro j hj₀
  have hj : lt j (succ d) ∈ theory M x := hj₀
  have ctx := prepend hp (prepend hd (prepend hF (prepend hFD (prepend size (prepend hG
    (prepend hGI (prepend hIE (prepend hcN (prepend hI (prepend hR₀ (prepend rel₀ (prepend table
    (prepend hj (by simp [Uses] : Uses (theory M x) []))))))))))))))
  have hk1 := le_trans (item ctx 1) (le_add_right d d)
  have pos := le_trans Common.one_le_two (item ctx 0).andE₁
  have hq := le_trans (item ctx 0).andE₁ (le_base_pw hk1)
  have hdv := dvd_congr_left (pw_one v.p) (pw_dvd_pw (Common.pos_of_one_le pos) hk1)
  have lead := field_sequence_lead v.p c N₀ _ (item ctx 8) hq
  have res := tower_residue_parameter v.p (pw v.p (d+d)) F G₀ N₀ (fieldSequence v.p c N₀) D I E c
    S T (towerScalarUnit v d F u) (item ctx 0).andE₁ hq hdv (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6) (item ctx 7) (item ctx 8) lead
    (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d)))
  dsimp only at res
  have hG1 := le_trans Common.one_le_two (item ctx 5)
  have hr := generator_relation_lt (Γ := _) v.p G₀
    (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀)) pos
  have μhom := MonicCoefficients.nilpotent_eval_hom v.p I R₀ S₀ G₀ _ T _ (item ctx 0).andE₁
    (item ctx 9) (item ctx 10) hG1 hr (item ctx 11) res.andE₂.andE₂
  have factor := MonicCoefficients.tower_residue_factor_at v.p (pw v.p (d+d)) F G₀ N₀
    (fieldSequence v.p c N₀) D I E c S T (towerScalarUnit v d F u) (inst2 f j w)
    (item ctx 0).andE₁ hq hdv (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6)
    (item ctx 7) (item ctx 8) lead
    (monic_word_seq_high_dvd v.p c (polynomial v.p c) N₀ (pw v.p (d+d)))
  dsimp only at factor
  exact close (maximal M x) ctx (MonicCoefficients.reduced_coefficient_factor
    (composeBody projectBody packedEvalBody) packedEvalBody packedEvalBody f v.p I d w _ _ _ _ _ j
    factor (item ctx 12) (item ctx 13)
    (map_inert_series packedEvalBody v.p I R₀ S₀ G₀ _ T _ d C₁ X₁ μhom))

#print axioms tower_reduced_correction_of_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
