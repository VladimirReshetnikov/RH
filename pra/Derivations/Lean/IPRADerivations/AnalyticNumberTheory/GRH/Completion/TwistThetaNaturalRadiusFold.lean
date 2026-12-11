import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.SpecializeTactic

/-! Finite Gaussian rational sums with a common denominator and a
natural row-dependent numerator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNaturalRadiusFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qzero zero_represents)
open GaussianRationalHornerPerturbation (bounded_sum_same_den)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radiusRows (f g : PTm 2) (N x y A D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A*inst2 g (var 0) (Syn.shift y)) (Syn.shift D))

ipra_subst radiusRows [Syn.subst_shift, Syn.shift_subst]

private theorem row_at (f g : PTm 2) (N x y A D i : PTm n)
    (rows : Γ ⊢[PRAAx] radiusRows f g N x y A D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 f i x) (A*inst2 g i y) D := by
  ipra_specialize rows at i as sampled with [hi] using [radiusRows]
  exact sampled

private def prefixLaw (f g : PTm 2) (N x y A D L : PTm n) : Fm PTm n :=
  le L N ⟶ bounded (sum f L x) (A*ap2 (sumF g) L y) D

ipra_subst prefixLaw [subst_sum, subst_ap2]

/-- Summing the Gaussian rows inherits the exact natural sum of their
radius numerators. The common denominator stays fixed. -/
theorem bounded_by_natural_fold (f g : PTm 2) (N x y A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] radiusRows f g N x y A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) (A*ap2 (sumF g) N y) D := by
  let sh (x : PTm n) := Syn.shift x
  have hs : Γ.map Fm.shift ⊢[PRAAx] radiusRows f g (sh N) (sh x) (sh y) (sh A) (sh D) := by
    simpa only [sh, Fm.shift, Syn.shift, subst_radiusRows] using rows.shift
  have all : Γ ⊢[PRAAx] .all (prefixLaw f g (sh N) (sh x) (sh y) (sh A) (sh D) (var 0)) := by
    refine PRA.qfInd _ (by simp [prefixLaw, bounded, RationalArgmin.rationalLE, Fm.QF, le_QF]) ?_ ?_
    · simp only [sh, subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      refine .impI (bound_congr (A := zero) (GaussianRationalFiniteSum.sum_zero f x).eqSymm ?_ (.eqRefl _) ?_)
      · exact ((congrMul (.eqRefl A) (sum_zero g y)).eqTrans (mul_zero A)).eqSymm
      · exact bounded_of_cleared qzero ComplexLogarithmRemainder.zeroCode one zero D (le_refl one) hD.wk
          (zero_represents one) (by ipra_rw [ComplexLogarithmRemainder.normSq_zero]; ipra_le!)
    · simp only [sh, subst_prefixLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (sh N) :: prefixLaw f g (sh N) (sh x) (sh y) (sh A) (sh D) i :: Γ.map Fm.shift
      have start : Δ ⊢[PRAAx] prefixLaw f g (sh N) (sh x) (sh y) (sh A) (sh D) i := Prf.hyp1
      have first := start.impE (le_trans (le_succ_self i) Prf.hyp0)
      have next := row_at (Γ := Δ) f g (sh N) (sh x) (sh y) (sh A) (sh D) i hs.wk.wk Prf.hyp0
      have together := bounded_sum_same_den _ _ _ _ _ (Order.shift_one_le hD).wk.wk first next
      refine bound_congr (GaussianRationalFiniteSum.sum_succ f i (sh x)).eqSymm ?_ (.eqRefl _) together
      exact (by ipra_ring : _ ⊢[PRAAx] sh A*ap2 (sumF g) i (sh y)+sh A*inst2 g i (sh y) ≐
        sh A*(ap2 (sumF g) i (sh y)+inst2 g i (sh y))).eqTrans
        (congrMul (.eqRefl (sh A)) (sum_succ' g i (sh y)).eqSymm)
  have final : Γ ⊢[PRAAx] prefixLaw f g N x y A D N := by
    simpa only [sh, subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact final.impE (le_refl N)

#print axioms bounded_by_natural_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNaturalRadiusFold
