import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn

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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalCoefficientScaling (qmul_add)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open SourceCoefficientReductionSemiColumn (rowVanishes vanishes_at)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData raisingBody raising_body_at raisingSum derivedRow derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (eulerCoefficient left_data_at right_data_at sum_pair_add)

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

private theorem zero_sum : Γ ⊢[PRAAx] qadd (qzero : PTm n) qzero ≐ qzero := qzero_add _ qzero_canonical

/-- Read `combinationRow` at a degree; above the horizon both sides are zero. -/
theorem combination_at (C A B N α β e : PTm n) (h : Γ ⊢[PRAAx] combinationRow C A B N α β) :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐
      qadd (qmul α (exponentCoefficient A N e)) (qmul β (exponentCoefficient B N e)) := by
  refine .orE (lt_or_le N e) ?_ ?_
  · exact (exponent_outside C N e Prf.hyp0).eqTrans
      ((qadd_congr
        ((qmul_congr (.eqRefl _) (exponent_outside A N e Prf.hyp0)).eqTrans (qmul_zero_right _))
        ((qmul_congr (.eqRefl _) (exponent_outside B N e Prf.hyp0)).eqTrans (qmul_zero_right _))).eqTrans
        zero_sum).eqSymm
  · have h' : le e N :: Γ ⊢[PRAAx] combinationRow C A B N α β := h.wk
    ipra_elim h' at e with [Order.lt_succ_of_le Prf.hyp0] using [combinationRow]

/-! ## One summand -/

private theorem scale_left (c u e : PTm n) : Γ ⊢[PRAAx] qmul c (qmul u e) ≐ qmul u (qmul c e) :=
  (qmul_associative c u e).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative c u) (.eqRefl e)).eqTrans (qmul_associative u c e))

/-- `c (s (α x + β z)) = α (c (s x)) + β (c (s z))`. -/
private theorem scalar_combination (c s α β x z : PTm n) :
    Γ ⊢[PRAAx] qmul c (qmul s (qadd (qmul α x) (qmul β z))) ≐
      qadd (qmul α (qmul c (qmul s x))) (qmul β (qmul c (qmul s z))) :=
  (qmul_congr (.eqRefl c) (qmul_add s (qmul α x) (qmul β z))).eqTrans
    ((qmul_add c _ _).eqTrans
      (qadd_congr
        ((qmul_congr (.eqRefl c) (scale_left s α x)).eqTrans (scale_left c α (qmul s x)))
        ((qmul_congr (.eqRefl c) (scale_left s β z)).eqTrans (scale_left c β (qmul s z)))))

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
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    ((sum_pair_add (multiplyBody (raisingBody cB lB dB)) (multiplyBody (raisingBody cB lB dB)) K
      (pairT α (raisingData A N b y d)) (pairT β (raisingData B N b y d))).eqSymm.eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) α K _)
        (GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) β K _)))
  unfold termsEqual
  ipra_enter [ha] with [h]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_term_combination cB lB dB _ _ _ _ _ _ _ _ _ (var 0) h).eqTrans
      (qadd_congr
        ((left_data_at _ _ _ (var 0)).eqTrans
          ((multiply_body_at (raisingBody cB lB dB) _ (var 0) _).eqTrans
            (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)))))
        ((right_data_at _ _ _ (var 0)).eqTrans
          ((multiply_body_at (raisingBody cB lB dB) _ (var 0) _).eqTrans
            (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)))))).eqSymm)

/-! ## Vanishing derivations -/

/-- If a finite sum of derivations kills the buffers `A` and `B`, it kills every buffer whose
coefficients are a fixed combination of the coefficients of `A` and `B`. -/
theorem derived_combination_vanishes (C A B N b y K α β : PTm n)
    (h : Γ ⊢[PRAAx] combinationRow C A B N α β)
    (hA : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB A N b y K) N)
    (hB : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB B N b y K) N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N := by
  unfold rowVanishes
  ipra_enter [he] with [h, hA, hB]
  exact (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_sum_combination cB lB dB _ _ _ _ _ _ _ (var 0) _ _ h).eqTrans
      ((qadd_congr
        ((qmul_congr (.eqRefl _)
          ((derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqSymm.eqTrans (vanishes_at _ _ (var 0) hA))).eqTrans
          (qmul_zero_right _))
        ((qmul_congr (.eqRefl _)
          ((derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqSymm.eqTrans (vanishes_at _ _ (var 0) hB))).eqTrans
          (qmul_zero_right _))).eqTrans zero_sum))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiLinear
