import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSum
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-! Summing harmonic-size rational rows at the exact factorial
denominator, without a rowwise rounding loss. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHarmonicPrefix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S S_at_succ hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum (fact_quo)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr)
open Products (fact)
open RationalHarmonicDyadicUpper (upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each row with index i has norm at most A/(i+1). -/
def rowBounds (f : PTm 2) (N x A : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (succ (var 0)))

ipra_subst rowBounds [subst_bounded, PTm.subst_succ, Syn.subst_shift, Syn.shift_subst]

private theorem row_at (f : PTm 2) (N x A i : PTm n) (h : Γ ⊢[PRAAx] rowBounds f N x A)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 f i x) A (succ i) := by
  have use : Γ ⊢[PRAAx] lt i N ⟶ bounded (inst2 f i x) A (succ i) := by
    simpa only [rowBounds,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,PTm.subst_succ,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact use.impE hi

private def prefixBound (f : PTm 2) (i x A F : PTm n) : Fm PTm n :=
  bounded (sum f i x) (A*S i F) F

ipra_subst prefixBound [subst_bounded, subst_sum, S, subst_ap2, PTm.subst_mul]

private theorem scaled_step (A i F : PTm n) :
    Γ ⊢[PRAAx] A*S (succ i) F ≐ A*S i F+A*quo F (succ i) := by
  ipra_lc 𝔞 A*natEq (S_at_succ i F)

private theorem fact_prefix (f : PTm 2) (N x A : PTm n) (h : Γ ⊢[PRAAx] rowBounds f N x A) :
    Γ ⊢[PRAAx] prefixBound f N x A (fact N) := by
  let F := fact N
  let I : Fm PTm (n+1) := prefixBound f (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift F)
  have hF := Common.one_le_of_pos (fact_pos (Γ := Γ) N)
  ipra_qfind_upto N with I (le_QF _ _) [I, F, subst_prefixBound]
  · have e : Γ ⊢[PRAAx] A*S zero F ≐ zero :=
      (congrMul (.eqRefl A) (LeanProofs.IPRA.sum_zero hB F)).eqTrans (mul_zero A)
    exact bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm e.eqSymm (.eqRefl _) (zero_bounded zero F hF)
  · ipra_step [ih, hi] with [h, hF] using [I, F, fact, subst_ap2, subst_rowBounds, subst_prefixBound]
    let m : PTm (n+1) := var 0
    let c := Syn.shift A
    let t := Syn.shift x
    let D := fact (Syn.shift N)
    have row := row_at f (Syn.shift N) t c m h hi
    have clear : _ ⊢[PRAAx] D ≐ succ m*quo D (succ m) := fact_quo hi
    have equal : _ ⊢[PRAAx] (c*quo D (succ m))*succ m ≐ c*D :=
      (by ipra_ring : _ ⊢[PRAAx] (c*quo D (succ m))*succ m ≐ c*(succ m*quo D (succ m))).eqTrans
        (congrMul (.eqRefl c) clear.eqSymm)
    have scaled : _ ⊢[PRAAx] bounded (inst2 f m t) (c*quo D (succ m)) D :=
      bounded_radius_mono _ _ _ _ _ (Common.one_le_succ m) hF
        (le_congr (.eqRefl _) equal.eqSymm (le_refl (c*D))) row
    have combined := bounded_sum_same _ _ _ _ D hF ih scaled
    exact bound_congr (GaussianRationalFiniteSum.sum_succ f m t).eqSymm (scaled_step c m D).eqSymm (.eqRefl _) combined

/-- An exact finite harmonic majorant yields a logarithmic head cap. -/
theorem prefix_bound (f : PTm 2) (N x A L : PTm n) (h : Γ ⊢[PRAAx] rowBounds f N x A)
    (hN : Γ ⊢[PRAAx] le N (unit L)) :
    Γ ⊢[PRAAx] bounded (sum f N x) (A*(one+L)) one := by
  let F := fact N
  have hF := Common.one_le_of_pos (fact_pos (Γ := Γ) N)
  have pay := mul_le_mul_left A (upper N L F hN)
  exact bounded_radius_mono _ _ _ _ _ hF (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_assoc A (one+L) F).eqSymm pay) (fact_prefix f N x A h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHarmonicPrefix
