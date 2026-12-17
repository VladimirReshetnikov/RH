import IPRADerivations.Algebra.FiniteSeries.MonicSubstitution
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion

/-! # The universal property of the substitution packet

Let `f₀` be monic of degree `a` with scalar coefficients `A`, `F = D·a`, and
let `𝔓 = (ℤ/q)[Y]/(f₀(Y)^D − Z(Y))` be the packet of `monic_substitution`,
with relation `Y^F = Z − Low`. For an element `X` of any packet `𝔅` of the
same modulus:

  if `f₀(X)^D = Z(X)` in `𝔅`, then `X` satisfies the relation of `𝔓`
  (`substitution_root`), and evaluation at `X` is a coefficient homomorphism
  `𝔓 → 𝔅` (`substitution_hom`).

Here `Z(X)` is the evaluation at `X` of the vector `Z`. The proof evaluates
the jet of `f₀^D` at `X`: it is `Low(X) + X^F`, and `Low(X)` is the
evaluation at `X` of the vector `Low` (`low_power_vector`,
`low_power_eval`).

With `Z = 0` and `𝔅` the packet `(ℤ/q)[Y]/(f₀(Y)^I)`, `I ≤ D`, this gives
the truncation `(ℤ/q)[Y]/(f₀(Y)^D) → (ℤ/q)[Y]/(f₀(Y)^I)`, the second half of
the residue map of the tower packet. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open MonicCoefficients (generator_vector monic_eval_hom monic_eval_self)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- The low part of `f₀^D` is the vector of its first `F` coefficients. -/
theorem low_power_vector (q F N A D : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F)
    (hFN : Γ ⊢[PRAAx] le F N) :
    Γ ⊢[PRAAx] lowPower q F N A D ≐ coeffScale q F one (scalarPow N A D) := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have h0 : Γ ⊢[PRAAx] lt zero (pw q F) := pw_one_le pos F
  unfold lowPower
  exact (tower_eval_packed q F zero zero (basis q F one) F N (scalarPow N A D) hq hF1 h0 hFN).eqTrans
    (monic_eval_self q F zero zero (scalarPow N A D) hq hF h0)

/-- The evaluation at `X` of the low vector is the low part of the jet of `f₀^D` at `X`. -/
theorem low_power_eval (q F N A D J r s X : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le two F) (hFN : Γ ⊢[PRAAx] le F N)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] packedEval q J r s X F (lowPower q F N A D) ≐
      towerEval q J r s X F (scalarImage q J N (scalarPow N A D)) := by
  have pos := le_trans Common.one_le_two hq
  refine (monic_eval_congr q J r s X F (low_power_vector q F N A D hq hF hFN)).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  refine (packed_eval_scalar_vector q J r s X F one _ pos).eqTrans ?_
  refine (monic_eval_reduced _ _ _ _ _ _ _ pos).eqTrans ?_
  exact (tower_eval_packed q J r s X F N (scalarPow N A D) hq hJ hr hFN).eqSymm

/-- An element with `f₀(X)^D = Z(X)` satisfies the relation of the substitution packet. -/
theorem substitution_root (q F N A D a S Z J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q J N (scalarImage q J N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q J N A) a ≐ basis q J zero)
    (root : Γ ⊢[PRAAx] coeffPower q J r s (towerEval q J r s X N (scalarImage q J N A)) D ≐
      packedEval q J r s X F Z) :
    let R := generatorRelation q F (substitutionVector q F N A D Z)
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffPower q F R S (basis q F one) F) ≐
      coeffPower q J r s X F := by
  intro R
  have pos := le_trans Common.one_le_two hq
  have hFN : Γ ⊢[PRAAx] le F N := le_of_lt (le_of_lt size)
  let P := scalarPow N A D
  let 𝒥 := scalarImage q J N P
  have sizeD : Γ ⊢[PRAAx] lt (succ (D * a)) N := lt_congr (congrSucc hFD.eqSymm) (.eqRefl _) size
  have T := tower_eval_power q J r s X N (scalarImage q J N A) a D hq hJ hr hA sizeD
  unfold powerEvalFm at T
  have img := jet_power_image q J r s N A D hq hJ hr
  have vP := vanish_of_cut q J N (D * a) T.andE₁
  have vJ : Γ ⊢[PRAAx] jetVanishAbove q J N 𝒥 F := by
    have v2 := jet_vanish_above_mono _ _ _ _ vP (le_congr (.eqRefl _) hFD (le_refl _))
    ipra_rw [img] at v2 using [subst_jetVanishAbove]
    exact v2
  have topP := power_top q J r s N (scalarImage q J N A) a D hq hJ hr hA top sizeD
  unfold powerTopFm at topP
  have topJ : Γ ⊢[PRAAx] entry 𝒥 F ≐ basis q J zero := (entry_congr img.eqSymm hFD.eqSymm).eqTrans topP
  have cutJ := tower_eval_bound q J r s X N 𝒥 (succ F) hq hJ hr (bound_of_vanish_above _ _ _ _ _ vJ)
    (le_of_lt size)
  have unitX : Γ ⊢[PRAAx] coeffMul q J r s (coeffPower q J r s X F) (basis q J zero) ≐
      coeffPower q J r s X F :=
    (mul_pair_congr _ _ _ _ (.eqRefl _) (MonicCoefficients.unit_basis q J r s hq hJ hr).eqSymm).eqTrans
      ((coeff_mul_comm _ _ _ _ _ _ pos hJ).eqTrans (coeff_power_unit _ _ _ _ _ _ hq hJ hr))
  -- the jet of f₀^D at X is the low part plus X^F, and it is Z(X)
  have split : Γ ⊢[PRAAx] towerEval q J r s X N 𝒥 ≐
      coeffAdd q J (towerEval q J r s X F 𝒥) (coeffPower q J r s X F) :=
    cutJ.eqTrans ((tower_eval_succ _ _ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _)
      ((mul_pair_congr _ _ _ _ (.eqRefl _) topJ).eqTrans unitX)))
  have full : Γ ⊢[PRAAx] coeffAdd q J (coeffPower q J r s X F)
      (packedEval q J r s X F (lowPower q F N A D)) ≐ packedEval q J r s X F Z :=
    (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _
      (low_power_eval q F N A D J r s X hq hF hFN hJ hr) (.eqRefl _)).eqTrans
      (split.eqSymm.eqTrans ((tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) img).eqSymm.eqTrans
        (T.andE₂.eqTrans root))))
  have powRed : Γ ⊢[PRAAx] coeffScale q J one (coeffPower q J r s X F) ≐ coeffPower q J r s X F :=
    (scalar_right_congr q J one unitX.eqSymm).eqTrans ((one_product q J r s _ _ pos).eqTrans unitX)
  have moved := coeff_sub_of_add q J _ _ _ pos powRed (monic_eval_reduced _ _ _ _ _ _ _ pos) full
  -- the relation vector at X
  have src := generator_vector q F S (substitutionVector q F N A D Z) hq hF
  refine (monic_eval_congr q J r s X F src).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  refine (packed_eval_scalar_vector q J r s X F one _ pos).eqTrans ?_
  refine (monic_eval_reduced _ _ _ _ _ _ _ pos).eqTrans ?_
  refine Prf.eqTrans ?_ moved.eqSymm
  unfold substitutionVector
  rw [CoordinateCoefficients.coordinate_add, CoordinateCoefficients.coordinate_scale]
  refine (packed_eval_add q J r s X F Z (scalarVector q F (pred q) (lowPower q F N A D)) _ pos ?_).eqTrans
    (sum_congr _ _ (.eqRefl _) (packed_eval_scalar_vector q J r s X F (pred q) _ pos))
  ipra_enter [hi] using [LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd.subst_sumVector, subst_scalarVector]
  exact LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd.sum_vector_at _ _ _ _ _ hi

/-- Evaluation at an element with `f₀(X)^D = Z(X)` is a coefficient homomorphism from the
substitution packet. -/
theorem substitution_hom (q F N A D a S Z J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hA : Γ ⊢[PRAAx] jetVanishAbove q J N (scalarImage q J N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q J N A) a ≐ basis q J zero)
    (root : Γ ⊢[PRAAx] coeffPower q J r s (towerEval q J r s X N (scalarImage q J N A)) D ≐
      packedEval q J r s X F Z) :
    let R := generatorRelation q F (substitutionVector q F N A D Z)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q F R S q J r s (packedEvalData q J r s X F) := by
  intro R
  have pos := le_trans Common.one_le_two hq
  exact monic_eval_hom q F R S J r s X hq hF (generator_relation_lt q F _ pos) hJ hr
    (substitution_root q F N A D a S Z J r s X hq hF hFD size hJ hr hA top root)

#print axioms low_power_vector
#print axioms low_power_eval
#print axioms substitution_root
#print axioms substitution_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
