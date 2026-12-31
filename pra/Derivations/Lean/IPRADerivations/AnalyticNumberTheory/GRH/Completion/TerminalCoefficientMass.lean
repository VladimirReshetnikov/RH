import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassPrice

/-! # Checking the support mass before assembling any packet

Use a separate height B for the translation weights. A bound of
2^Y on X·2B suffices at every embedding, even when the coefficient
and response lists need a larger height H. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_le_of_le_two_pow)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalL1Algebra (qL1_of_bounded)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (order_of_representations)
open RationalFiniteSum (sum_monotone termwiseLE)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalSignedInteger (natCode natCode_multiply natCode_order natCode_represents)
open RationalSumConstants (constantBody term_constant sum_constant)
open TerminalDirectBound (target_bound)
open TerminalGeneratorHankel (images)
open TerminalGeneratorProjection (subst_source)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (under fits paid)
open TerminalRateProduct (change_scale)
open TerminalRestrictedMassPrice (mass)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S m i A D B H X : PTm n}

theorem raise_height (w : Γ ⊢[PRAAx] columnSources A m D B S X) (h : Γ ⊢[PRAAx] le B H) :
    Γ ⊢[PRAAx] columnSources A m D H S X := by
  unfold columnSources
  ipra_enter [hx] with [w,h] using [subst_columnSources,subst_source]
  have s := source_at w hx
  refine .andI s.andE₁ (.andI ?_ s.andE₂.andE₂)
  unfold images
  ipra_enter [hi] with [s,h] using [subst_source]
  exact bounded_radius_mono_one h (target_bound s hi)

theorem support_bound (w : Γ ⊢[PRAAx] columnSources A m D B S X) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (supportMass S m i X) (natCode (X*(two*B))) := by
  have eq := (sum_constant (Γ := Γ) X (natCode (two*B))
    (normalize_well_formed _ _ (le_refl one))).eqTrans
      ((RationalAlgebra.multiply_commutative _ _).eqTrans (natCode_multiply X (two*B)))
  refine rationalLE_congr (.eqRefl _) eq (sum_monotone supportBody constantBody X
    (pairT S (pairT m i)) _ ?_)
  unfold termwiseLE
  ipra_enter [hx] with [w,hi] using [subst_columnSources,RationalSignedInteger.subst_natCode]
  rw [term_constant]
  exact rationalLE_congr (support_term _ _ _ _).eqSymm (.eqRefl _)
    (qL1_of_bounded _ _ _ (le_refl one) (target_bound (source_at w hx) hi))

theorem priced_support {Γ : List (Fm PTm 1)} {S m i A D B X L u Y : PTm 1}
    (w : Γ ⊢[PRAAx] columnSources A m D B S X) (hi : Γ ⊢[PRAAx] lt i m)
    (hd : Γ ⊢[PRAAx] le one L) (cost : Γ ⊢[PRAAx] le (X*(two*B)) (pw two Y)) :
    Γ ⊢[PRAAx] rationalLE (supportMass S m i X) (mass L u Y) := by
  let J := scale L u
  let z := ZT.ofNat (J*Y)
  have hj := scale_positive L u hd
  have hp := pw_one_le (Γ := Γ) Common.one_le_two Y
  have init : Γ ⊢[PRAAx] under (pw two Y) one one (ZT.ofNat Y*ZT.ofNat one) :=
    .andI (.andI hp (le_refl one)) (log_le_of_le_two_pow _ _ hp (le_refl _))
  have price : Γ ⊢[PRAAx] under (pw two Y) one J z := change_scale (le_refl one) hj init (by
    apply ZT.derive
    simp only [z,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring)
  have cmp := fits _ _ J z hj price
  have den := (paid J z hj).andE₁.andE₂
  refine transitive (support_bound w hi) (transitive (natCode_order _ _ cost) ?_)
  exact order_of_representations _ _ _ _ _ _ (natCode_represents _)
    (normalize_preserves_value _ _ den) (le_refl _) den (by ipra_zle sl cmp)

#print axioms raise_height
#print axioms support_bound
#print axioms priced_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
