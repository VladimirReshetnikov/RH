import IPRADerivations.Algebra.FiniteSeries.TowerPowerTop
import IPRADerivations.Algebra.FiniteSeries.ScalarJetPower
import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot

/-! # Substituting a monic polynomial into a monic presentation

Let `f₀` be a monic polynomial of degree `a` with scalar coefficients, given
by a number sequence `A` (`scalarImage … A` vanishes above `a` and has the unit
at `a`), and let `F = D·a`. Write `Y` for the generator `basis q F 1`. The jet
`J = scalarImage (scalarPow N A D)` of `f₀^D` contains no relation, and the part
of its evaluation at `Y` below degree `F` is the same in every packet
(`low_part`). Put `Low` for that part, computed with the zero relation, and
take the relation `Y^F = Z − Low`. Then `X = f₀(Y)` satisfies `X^D = Z`
(`monic_substitution`). With `Z = p·U` this is the tower packet
`(ℤ/q)[Y]/(f₀(Y)^D − pU)` of the blueprint, with `X^D = pU`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open MonicCoefficients (generator_power generator_vector)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- `Y^j · e₀ = basis j` below the degree. -/
theorem power_times_unit (q F R S j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt j F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S (basis q F one) j) (basis q F zero) ≐ basis q F j := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have ub := MonicCoefficients.unit_basis q F R S hq hF1 hR
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ub.eqSymm).eqTrans ((coeff_mul_comm _ _ _ _ _ _ pos hF1).eqTrans ?_)
  exact (coeff_power_unit _ _ _ _ _ _ hq hF1 hR).eqTrans (generator_power q F R S j hq hF hR hj)

/-- `X^k · e₀ = X^k` for every exponent. -/
theorem power_times_unit' (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S (basis q F one) F) (basis q F zero) ≐
      coeffPower q F R S (basis q F one) F := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have ub := MonicCoefficients.unit_basis q F R S hq hF1 hR
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ub.eqSymm).eqTrans ((coeff_mul_comm _ _ _ _ _ _ pos hF1).eqTrans ?_)
  exact coeff_power_unit _ _ _ _ _ _ hq hF1 hR

/-- A summand of the evaluation of a scalar image at the generator, below the degree. -/
theorem low_summand (q F R S N P j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt j F) (hFN : Γ ⊢[PRAAx] le F N) :
    Γ ⊢[PRAAx] inst2 towerBody j (crossData q F R S (basis q F one) (scalarImage q F N P) zero) ≐
      coeffScale q F (entry P j) (basis q F j) := by
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  refine (tower_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr (.eqRefl _) (zero_add j)).eqTrans
    (scalar_image_at q F N P j (lt_of_lt_of_le hj hFN)))).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF1).eqTrans
    (scalar_right_congr q F _ (power_times_unit q F R S j hq hF hR hj))

/-- The part below the degree does not see the relation. -/
theorem low_part (q F R S N P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hFN : Γ ⊢[PRAAx] le F N) :
    Γ ⊢[PRAAx] towerEval q F R S (basis q F one) F (scalarImage q F N P) ≐
      towerEval q F zero zero (basis q F one) F (scalarImage q F N P) := by
  have pos := le_trans Common.one_le_two hq
  have h0 : Γ ⊢[PRAAx] lt zero (pw q F) := pw_one_le pos F
  unfold towerEval towerTail
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hF,hR,h0,hFN] using [subst_crossData,subst_scalarImage,subst_basis]
  exact (low_summand _ _ _ _ _ _ (var 0) hq hF hR hj hFN).eqTrans
    (low_summand _ _ _ _ _ _ (var 0) hq hF h0 hj hFN).eqSymm

/-- The low part of `f₀^D` at the generator, computed with the zero relation. -/
def lowPower (q F N A D : PTm n) :=
  towerEval q F zero zero (basis q F one) F (scalarImage q F N (scalarPow N A D))

/-- The relation vector `Z − Low`. -/
def substitutionVector (q F N A D Z : PTm n) :=
  coeffAdd q F Z (coeffScale q F (pred q) (lowPower q F N A D))

theorem low_reduced (q F N A D : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffScale q F one (lowPower q F N A D) ≐ lowPower q F N A D := by
  have pos := le_trans Common.one_le_two hq
  have h0 : Γ ⊢[PRAAx] lt zero (pw q F) := pw_one_le pos F
  have u := tower_eval_unit q F zero zero (basis q F one) F (scalarImage q F N (scalarPow N A D)) hq hF h0
  unfold lowPower
  exact (scalar_right_congr q F one u.eqSymm).eqTrans ((one_product q F zero zero _ _ pos).eqTrans u)

/-- In the packet with relation `Y^F = Z − Low`, `f₀(Y)^D = Z`. -/
theorem monic_substitution (q F N A D a S Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ basis q F zero)
    (hZ : Γ ⊢[PRAAx] coeffScale q F one Z ≐ Z) :
    let R := generatorRelation q F (substitutionVector q F N A D Z)
    let Y := basis q F one
    Γ ⊢[PRAAx] coeffPower q F R S (towerEval q F R S Y N (scalarImage q F N A)) D ≐ Z := by
  intro R Y
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have sizeD : Γ ⊢[PRAAx] lt (succ (D * a)) N := lt_congr (congrSucc hFD.eqSymm) (.eqRefl _) size
  have T := tower_eval_power q F R S Y N (scalarImage q F N A) a D hq hF1 hR hA sizeD
  unfold powerEvalFm at T
  have img := jet_power_image q F R S N A D hq hF1 hR
  let J := scalarImage q F N (scalarPow N A D)
  -- J vanishes above F, with the unit at F
  have vP := vanish_of_cut q F N (D * a) T.andE₁
  have vJ : Γ ⊢[PRAAx] jetVanishAbove q F N J F := by
    have v2 := jet_vanish_above_mono _ _ _ _ vP (le_congr (.eqRefl _) hFD (le_refl _))
    ipra_rw [img] at v2 using [subst_jetVanishAbove]
    exact v2
  have topP := power_top q F R S N (scalarImage q F N A) a D hq hF1 hR hA top sizeD
  unfold powerTopFm at topP
  have topJ : Γ ⊢[PRAAx] entry J F ≐ basis q F zero := (entry_congr img.eqSymm hFD.eqSymm).eqTrans topP
  -- the evaluation of J: low part plus the top term
  have cutJ := tower_eval_bound q F R S Y N J (succ F) hq hF1 hR (bound_of_vanish_above _ _ _ _ _ vJ) (le_of_lt size)
  have split : Γ ⊢[PRAAx] towerEval q F R S Y N J ≐
      coeffAdd q F (lowPower q F N A D) (coeffScale q F one (substitutionVector q F N A D Z)) := by
    refine cutJ.eqTrans ((tower_eval_succ _ _ _ _ _ _ _).eqTrans (sum_congr _ _
      (low_part q F R S N _ hq hF hR (le_of_lt (le_of_lt size))) ?_))
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) topJ).eqTrans ((power_times_unit' q F R S hq hF hR).eqTrans
      (generator_vector q F S _ hq hF))
  refine T.andE₂.eqSymm.eqTrans ((tower_eval_congr q F R S (.eqRefl Y) (.eqRefl N) img).eqTrans (split.eqTrans ?_))
  refine (add_comm_vec _ _ _ _).eqTrans (coeff_add_of_sub q F _ _ Z pos (low_reduced q F N A D hq hF1) hZ ?_)
  unfold substitutionVector
  exact (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ hZ (one_scaled _ _ _ _ pos))

#print axioms low_part
#print axioms monic_substitution

end LeanProofs.IPRA.Algebra.FiniteSeries
