import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.MonicSubstitution
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # An exact root of the residue polynomial in the tower packet

Let `q = p^k`, let `f₀ = T^a + Σ_{i<a} A_i T^i` have coded coefficients `A`
(`A_a = 1`), and let `F = D·a`. The tower packet of `monic_substitution` is
`(ℤ/q)[Y]/(f₀(Y)^D − pU₀)`; in it `X = f₀(Y)` satisfies `X^D = pU₀`
(`tower_parameter_power`), so `X` is nilpotent, and `Y` is a root of `f₀`
modulo `X`. Given an inverse `u₀` of `f₀'(Y)` modulo `X`, Newton's iteration
from `Y` reaches an exact root `W` of `f₀` with `W ≡ Y` modulo `X`
(`tower_root`, by `parameter_hensel_exact_root`). The unit law that the lift
needs holds in every monic packet (`monic_unit_action`), so no hypothesis on
the coefficient interface is added.

A root `w` of `f₀` in any monic packet satisfies the relation
`w^a = v₀(w)` of the packet `E = (ℤ/q)[w]/(f₀)` (`relation_of_root`), and
evaluation at `w` is then a coefficient homomorphism from `E`
(`root_inclusion`). With the root `W` this embeds `E` into the tower packet
(`tower_inclusion`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open MonicCoefficients (generator_power generator_vector monic_eval_hom monic_unit_action)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- A root of the monic polynomial `T^a + Σ_{i<a} A_i T^i` satisfies `w^a = v₀(w)`. -/
theorem relation_of_root (q F R S w a A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (root : Γ ⊢[PRAAx] packedEval q F R S w (succ a) A ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffPower q F R S w a ≐ packedEval q F R S w a (residueVector q a A) := by
  have topTerm : Γ ⊢[PRAAx] inst2 packedEvalTerm a (crossData q F R S w A zero) ≐ coeffPower q F R S w a :=
    (monic_eval_term _ _ _ _ _ _ _).eqTrans ((scale_scalar_congr q F _ hA1).eqTrans (one_scaled_power q F R S w a hq ha))
  have sum0 : Γ ⊢[PRAAx] coeffAdd q F (coeffPower q F R S w a) (packedEval q F R S w a A) ≐ coeffZero q F := by
    refine (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) topTerm.eqSymm).eqTrans ?_)
    unfold packedEval at root ⊢
    exact (coeff_sum_succ _ _ _ _ _).eqSymm.eqTrans root
  have wa := coeff_sub_of_add q F _ _ _ hq (one_scaled_power q F R S w a hq ha)
    (monic_eval_reduced _ _ _ _ _ _ _ hq) sum0
  refine wa.eqTrans ((zero_scalar q F _ _ hq).eqTrans ?_)
  unfold residueVector
  exact (packed_eval_scalar_vector q F R S w a (pred q) A hq).eqSymm

/-- Evaluation at a root of `f₀` maps the packet `(ℤ/q)[w]/(f₀)` into the packet of the root. -/
theorem root_inclusion (q a A S0 F R S w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] le two a)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (root : Γ ⊢[PRAAx] packedEval q F R S w (succ a) A ≐ coeffZero q F) :
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S w a) := by
  intro R0
  have pos := le_trans Common.one_le_two hq
  have ha1 := le_trans Common.one_le_two ha
  have hR0 : Γ ⊢[PRAAx] lt R0 (pw q a) := generator_relation_lt q a _ pos
  refine monic_eval_hom q a R0 S0 F R S w hq ha hR0 hF hR ?_
  have src := generator_vector q a S0 (residueVector q a A) hq ha
  refine (monic_eval_congr q F R S w a src).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  refine (packed_eval_scalar_vector q F R S w a one _ pos).eqTrans ?_
  refine (monic_eval_reduced _ _ _ _ _ _ _ pos).eqTrans ?_
  exact (relation_of_root q F R S w a A pos ha1 hA1 root).eqSymm

/-- The generator of a monic packet is a reduced vector. -/
theorem generator_reduced (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (basis q F one) ≐ basis q F one := by
  have pos := le_trans Common.one_le_two hq
  have gp := generator_power q F R S one hq hF hR hF
  exact (scalar_right_congr q F one gp.eqSymm).eqTrans
    ((one_scaled_power q F R S (basis q F one) one pos (le_refl one)).eqTrans gp)

/-- In the tower packet, `X = f₀(Y)` in packed form satisfies `X^D = pU₀`. -/
theorem tower_parameter_power (p k F N A D a S U0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove (pw p k) F N (scalarImage (pw p k) F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage (pw p k) F N A) a ≐ basis (pw p k) F zero) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    Γ ⊢[PRAAx] coeffPower q F R S (packedEval q F R S (basis q F one) (succ a) A) D ≐ coeffScale q F p U0 := by
  intro q R
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have hZ : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F p U0) ≐ coeffScale q F p U0 :=
    coeff_scale_one_scale q F p U0 pos
  have sub := monic_substitution q F N A D a S (coeffScale q F p U0) hq hF hFD size hA top hZ
  have cut := tower_eval_bound q F R S (basis q F one) N (scalarImage q F N A) (succ a) hq hF1 hR
    (bound_of_vanish_above _ _ _ _ _ hA) haN
  have pk := tower_eval_packed q F R S (basis q F one) (succ a) N A hq hF1 hR haN
  exact (power_base_congr' q F R S D (cut.eqTrans pk)).eqSymm.eqTrans sub

/-- Newton's iteration from the generator reaches an exact root of `f₀` in the tower packet. -/
theorem tower_root (p k F N A D a S U0 u0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove (pw p k) F N (scalarImage (pw p k) F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage (pw p k) F N A) a ≐ basis (pw p k) F zero)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (sep :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let Y := basis q F one
      Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
          (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0) ≐
        coeffMul q F R S (packedEval q F R S Y (succ a) A) b0) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U := newtonInv q F R S (succ a) A Y u0 (D * k)
    let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 ⋏
      coeffScale q F one W ≐ W ⋏
      packedEval q F R S W (succ a) A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W (succ a) A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F Y (coeffMul q F R S X C) := by
  intro q R Y X W U C
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have hXe : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size haN hA top
  have hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X := monic_eval_reduced q F R S Y (succ a) A pos
  have hY : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y := generator_reduced q F R S hq hF hR
  have hf0 : Γ ⊢[PRAAx] packedEval q F R S Y (succ a) A ≐ coeffMul q F R S X (coeffUnit q F R S) :=
    ((coeff_mul_comm q F R S X _ pos hF1).eqTrans
      ((monic_unit_action q F R S X hq hF1 hR).eqTrans hX)).eqSymm
  have hex := parameter_hensel_exact_root p k F R S (succ a) A X D U0 Y u0 (coeffUnit q F R S) b0
    hq hF1 hR hX hXe hY hu0 hf0 sep
  exact .andI hXe (.andI hex.andE₁ (.andI hex.andE₂.andE₂.andE₁
    (.andI hex.andE₂.andE₂.andE₂.andE₁ hex.andE₂.andE₂.andE₂.andE₂)))

/-- The packet `E = (ℤ/q)[w]/(f₀)` embeds into the tower packet by evaluation at the root. -/
theorem tower_inclusion (p k F N A D a S S0 U0 u0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove (pw p k) F N (scalarImage (pw p k) F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage (pw p k) F N A) a ≐ basis (pw p k) F zero)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (sep :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let Y := basis q F one
      Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
          (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0) ≐
        coeffMul q F R S (packedEval q F R S Y (succ a) A) b0) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) := by
  intro q R W R0
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have rootW := (tower_root p k F N A D a S U0 u0 b0 hq hF hFD size haN hA top hu0 sep).andE₂.andE₂.andE₁
  exact root_inclusion q a A S0 F R S W hq ha hF1 hR hA1 rootW

#print axioms relation_of_root
#print axioms root_inclusion
#print axioms tower_parameter_power
#print axioms tower_root
#print axioms tower_inclusion

end LeanProofs.IPRA.Algebra.FiniteSeries
