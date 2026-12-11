import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# A finite sum of derivations is linear in the buffer

`combinationRow C A B N α β` says that every coefficient of the buffer `C` of horizon `N` is `α` times
the coefficient of `A` plus `β` times the coefficient of `B`, for two Gaussian rational codes `α`,
`β`.

Proved, for arbitrary terms in an arbitrary context and an arbitrary family of derivations of
`SourceCoefficientReductionSemiDerivation`:

* `raising_sum_combination`: under `combinationRow C A B N α β`, the coefficient of degree `d` of the
  derivation applied to `C` is `α` times that of `A` plus `β` times that of `B`;
* `derived_combination_vanishes`: hence, if the derivation kills `A` and kills `B`, it kills `C`.

So condition (R) of the class of `SourceCoefficientReductionSemiEuler` is preserved by Gaussian
rational combinations of two buffers of the same horizon.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiLinear

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open SourceCoefficientReductionSemiColumn (rowVanishes vanishes_at)
open SourceCoefficientReductionSemiDerivation (raisingTerm raising_body_at raisingSum derivedRow derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (eulerCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)} (cB lB dB : PTm 2)

/-! ## Combinations of two buffers -/

/-- Every coefficient of `C` is `α` times the coefficient of `A` plus `β` times the coefficient of
`B`, up to the horizon `N`. -/
def combinationRow (C A B N α β : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    exponentCoefficient (Syn.shift C) (Syn.shift N) (var 0) ≐
      qadd (qmul (Syn.shift α) (exponentCoefficient (Syn.shift A) (Syn.shift N) (var 0)))
        (qmul (Syn.shift β) (exponentCoefficient (Syn.shift B) (Syn.shift N) (var 0))))

ipra_subst combinationRow [subst_up_shift']

/-- Read `combinationRow` at a degree; above the horizon both sides are zero. -/
theorem combination_at (C A B N α β e : PTm n) (h : Γ ⊢[PRAAx] combinationRow C A B N α β) :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐
      qadd (qmul α (exponentCoefficient A N e)) (qmul β (exponentCoefficient B N e)) := by
  ipra_cases lt_or_le N e as [hlt, hle] with [h]
  · exact (exponent_outside C N e hlt).eqTrans
      ((qadd_congr (qmul_congr (.eqRefl _) (exponent_outside A N e hlt))
        (qmul_congr (.eqRefl _) (exponent_outside B N e hlt))).eqTrans (by ipra_gauss_eq)).eqSymm
  · ipra_elim h at e with [Order.lt_succ_of_le hle] using [combinationRow]

/-! ## One summand -/

/-- `c (s (α x + β z)) = α (c (s x)) + β (c (s z))`. -/
private theorem scalar_combination (c s α β x z : PTm n) :
    Γ ⊢[PRAAx] qmul c (qmul s (qadd (qmul α x) (qmul β z))) ≐
      qadd (qmul α (qmul c (qmul s x))) (qmul β (qmul c (qmul s z))) := by
  ipra_gauss_eq

/-- The summand of a row for a combination of two buffers. -/
theorem raising_term_combination (C A B N b y d α β a : PTm n)
    (h : Γ ⊢[PRAAx] combinationRow C A B N α β) :
    Γ ⊢[PRAAx] raisingTerm cB lB dB C N b y d a ≐
      qadd (qmul α (raisingTerm cB lB dB A N b y d a)) (qmul β (raisingTerm cB lB dB B N b y d a)) := by
  unfold raisingTerm eulerCoefficient
  exact (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (combination_at C A B N α β _ h))).eqTrans
    (scalar_combination _ _ α β _ _)

/-! ## The sum -/

/-- The derivation of a combination of two buffers is the combination of the derivations, at every
degree. -/
theorem raising_sum_combination (C A B N b y K d α β : PTm n)
    (h : Γ ⊢[PRAAx] combinationRow C A B N α β) :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐
      qadd (qmul α (raisingSum cB lB dB A N b y K d)) (qmul β (raisingSum cB lB dB B N b y K d)) := by
  ipra_qsum_congr [_ha] with [h] using [raisingSum]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_term_combination cB lB dB _ _ _ _ _ _ _ _ _ (var 0) h).eqTrans
      (qadd_congr (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqSymm)
        (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqSymm)))

/-! ## Vanishing derivations -/

/-- If a finite sum of derivations kills the buffers `A` and `B`, it kills every buffer whose
coefficients are a fixed combination of the coefficients of `A` and `B`. -/
theorem derived_combination_vanishes (C A B N b y K α β : PTm n)
    (h : Γ ⊢[PRAAx] combinationRow C A B N α β)
    (hA : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB A N b y K) N)
    (hB : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB B N b y K) N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N := by
  unfold rowVanishes
  ipra_enter [_he] with [h, hA, hB]
  have hA0 := (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqSymm.eqTrans (vanishes_at _ _ (var 0) hA)
  have hB0 := (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqSymm.eqTrans (vanishes_at _ _ (var 0) hB)
  exact (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_sum_combination cB lB dB _ _ _ _ _ _ _ (var 0) _ _ h).eqTrans
      ((qadd_congr (qmul_congr (.eqRefl _) hA0) (qmul_congr (.eqRefl _) hB0)).eqTrans (by ipra_gauss_eq)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiLinear
