import IPRADerivations.Algebra.FiniteSeries.TowerResidueFactor
import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobenius
import IPRADerivations.Algebra.FiniteSeries.HalfPrefixMap
import IPRADerivations.Algebra.FiniteSeries.MapFrobenius
import IPRADerivations.Algebra.FiniteSeries.FourierVisibleRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReducedRamified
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
reduced series of either branch is natural (`map_reduced_series`: the inert
one by `map_inert_series`, the ramified one by `jet_map_half_prefix`).

* `tower_reduced_correction_of_parameter`: `reducedCorrection` over the tower
  packet of the computed field, for the composite program, from the projected
  table over a packet of degree `I` whose generator has `I`-th power zero.
* `tower_reduced_correction_of_table`: the same for the relation code zero,
  the residue packet of degree one, where that power is zero by
  `r0_generator_nilpotent`.

The remaining hypothesis beyond the table is `2 ≤ I`. -/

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

section Series

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reduced series of the ramified branch under a coefficient homomorphism of prime modulus. -/
theorem map_ramified_series (f : PTm 2) (p F R S J r t x d C X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f p F R S p J r t x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (ramifiedExponentSeries p F R S d C X) ≐
      ramifiedExponentSeries p J r t d (inst2 f C x) (inst2 f X x) := by
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  have inner := (jet_map_act f _ _ _ _ _ _ _ _ _ (succ d) C
      (jetMul p F R S (succ d) (linearFrobeniusSeries p F R S d X one)
        (linearFrobeniusSeries p F R S d X one)) hom).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) ((jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (jet_mul_congr _ _ _ _ _ (map_linear_frobenius f p F R S J r t x d X one hom)
        (map_linear_frobenius f p F R S J r t x d X one hom))))
  unfold ramifiedExponentSeries
  dsimp only
  refine (jet_map_half_prefix f p F R S J r t x _ _ _ hp hF hR hJ hr hom).eqTrans ?_
  ipra_rw [inner] using [subst_halfPrefix]

/-- The reduced series of a branch under a coefficient homomorphism of prime modulus. -/
theorem map_reduced_series (s : CurveBranch) (f : PTm 2) (p F R S J r t x d C X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw p J))
    (hom : Γ ⊢[PRAAx] coeffHom f p F R S p J r t x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (s.reducedSeries p F R S d C X) ≐
      s.reducedSeries p J r t d (inst2 f C x) (inst2 f X x) := by
  cases s with
  | inert => exact map_inert_series f p F R S J r t x d C X hom
  | ramified => exact map_ramified_series f p F R S J r t x d C X hp hF hR hJ hr hom

end Series

/-- The reduced correction of a branch over the tower, from the projected table over a packet of
degree `I` whose generator has `I`-th power zero. -/
theorem tower_reduced_correction_of_parameter (s : CurveBranch) (v : FamilyNetwork 1)
    (gen : Generated M x)
    (f : PTm 2) (D I E R₀ S₀ F G₀ N₀ c S T u d C₁ X₁ w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x)
    (hIE : (I + E ≐ D) ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (hI : le two I ∈ theory M x) (hR₀ : lt R₀ (pw v.p I) ∈ theory M x)
    (rel₀ : (generatorPower v.p I R₀ S₀ I ≐ coeffZero v.p I) ∈ theory M x)
    (table : projectedTable f v.p I d w (s.reducedSeries v.p I R₀ S₀ d C₁ X₁) ∈ theory M x) :
    let y := towerParameterData v d F N₀ D c S u
    let r := generatorRelation v.p G₀
      (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))
    let x' := pairT (pairT v.p F) (packedEvalData v.p G₀ r T (MonicBasis.basis v.p G₀ one) F)
    let z := packedEvalData v.p G₀ r T
      (packedEval v.p G₀ r T (MonicBasis.basis v.p G₀ one) (succ c) (fieldSequence v.p c N₀)) I
    reducedCorrection (composeBody projectBody packedEvalBody) (composeBody f packedEvalBody)
      s v.p G₀ r T x' d (inst2 packedEvalBody C₁ z) (inst2 packedEvalBody X₁ z)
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
    (map_reduced_series s packedEvalBody v.p I R₀ S₀ G₀ _ T _ d C₁ X₁ (item ctx 0).andE₁
      (le_trans Common.one_le_two (item ctx 9)) (item ctx 10) hG1 hr μhom))

/-- The reduced correction of a branch over the tower from the projected table over the residue
packet of degree one, whose relation code is zero. -/
theorem tower_reduced_correction_of_table (s : CurveBranch) (v : FamilyNetwork 1)
    (gen : Generated M x)
    (f : PTm 2) (D I E S₀ F G₀ N₀ c S T u d C₁ X₁ w : PTm 1)
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le two F ∈ theory M x) (hFD : (D * c ≐ F) ∈ theory M x)
    (size : lt (succ F) N₀ ∈ theory M x)
    (hG : le two G₀ ∈ theory M x) (hGI : (I * c ≐ G₀) ∈ theory M x)
    (hIE : (I + E ≐ D) ∈ theory M x) (hcN : lt c N₀ ∈ theory M x)
    (hI : le two I ∈ theory M x)
    (table : projectedTable f v.p I d w (s.reducedSeries v.p I zero S₀ d C₁ X₁) ∈ theory M x) :
    let y := towerParameterData v d F N₀ D c S u
    let r := generatorRelation v.p G₀
      (substitutionVector v.p G₀ N₀ (fieldSequence v.p c N₀) I (coeffZero v.p G₀))
    let x' := pairT (pairT v.p F) (packedEvalData v.p G₀ r T (MonicBasis.basis v.p G₀ one) F)
    let z := packedEvalData v.p G₀ r T
      (packedEval v.p G₀ r T (MonicBasis.basis v.p G₀ one) (succ c) (fieldSequence v.p c N₀)) I
    reducedCorrection (composeBody projectBody packedEvalBody) (composeBody f packedEvalBody)
      s v.p G₀ r T x' d (inst2 packedEvalBody C₁ z) (inst2 packedEvalBody X₁ z)
      (pairT w y) ∈ theory M x := by
  have c0 := prepend hp (prepend hI (by simp [Uses] : Uses (theory M x) []))
  have pos := le_trans Common.one_le_two (item c0 0).andE₁
  exact tower_reduced_correction_of_parameter s v gen f D I E zero S₀ F G₀ N₀ c S T u d C₁ X₁ w
    hp hd hF hFD size hG hGI hIE hcN hI (close (maximal M x) c0 (pw_one_le pos I))
    (close (maximal M x) c0 (r0_generator_nilpotent v.p I S₀ (item c0 0).andE₁ (item c0 1))) table

#print axioms map_ramified_series
#print axioms map_reduced_series
#print axioms tower_reduced_correction_of_parameter
#print axioms tower_reduced_correction_of_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
