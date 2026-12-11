import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The finite Gaussian Euler correction

The radical's actual prime-divisor bit selects the correction terms
at the changed level. Integer norm caps on the selected local samples
multiply over this same finite fold.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e inst2_F₁)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (rad_pos rad_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (qone qone_bounded bound_congr bounded_product_one bounded_difference_one)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def productLaw (f b : PTm 2) (x y K : PTm n) : Fm PTm n :=
  bounded (qprod f K x) (ap2 (prodF b) K y) one

ipra_subst productLaw

/-- Multiply the exact integer radius bounds of the live factors
along the actual Gaussian fold. -/
theorem bounded_product_by_radii (f b : PTm 2) (x y N : PTm n)
    (pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (inst2 b (var 0) (Syn.shift y)) one)) :
    Γ ⊢[PRAAx] bounded (qprod f N x) (ap2 (prodF b) N y) one := by
  change Γ ⊢[PRAAx] productLaw f b x y N
  ipra_qfind_upto N with (productLaw f b (Syn.shift x) (Syn.shift y) (var 0)) (le_QF _ _) [subst_productLaw]
  · exact bound_congr (product_zero _ _).eqSymm (prod_zero _ _).eqSymm (.eqRefl _) qone_bounded
  · ipra_step [prev, hi] using [subst_productLaw]
    exact bound_congr (product_succ f _ _).eqSymm (prod_succ b _ _).eqSymm (.eqRefl _)
      (bounded_product_one prev (.impE pointwise.allOpen.wk.wk hi))

/-- One minus the supplied approximation at a prime divisor, with the
multiplicative identity at every unselected slot. -/
def factor (Q p z : PTm n) : PTm n := sel (inst2 eB p Q) (qsub qone z) qone

private def factorBody : PTm 2 :=
  factor (fstT (var 1)) (var 0) (entry (sndT (var 1)) (var 0))

/-- The exact row program used by the correction product. -/
abbrev correctionRows : PTm 2 := factorBody

/-- The correction uses the sample at slot p for the local value
chi(p) times p raised to the negative query. -/
def correction (Q Z : PTm n) : PTm n := qprod factorBody (succ Q) (pairT Q Z)

ipra_subst factor [EulerProduct.inst2_e, GaussianRationalMetric.subst_qsub]
ipra_subst correction

theorem factor_at (Q Z p : PTm n) : Γ ⊢[PRAAx]
    inst2 factorBody p (pairT Q Z) ≐ factor Q p (entry Z p) := by
  ipra_congr (factor (var 0) (var 1) (entry (var 2) (var 1)) : PTm 3)
    with [fst_pair Q Z, .eqRefl p, snd_pair Q Z] using [factorBody, inst2, subst_factor, subst_entry]

theorem factor_inactive (Q p z : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ zero) :
    Γ ⊢[PRAAx] factor Q p z ≐ qone :=
  sel_zero h

theorem factor_active (Q p z : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ one) :
    Γ ⊢[PRAAx] factor Q p z ≐ qsub qone z :=
  sel_one h

theorem mask_cases (Q p : PTm n) :
    Γ ⊢[PRAAx] inst2 eB p Q ≐ zero ⋎ inst2 eB p Q ≐ one := by
  rw [inst2_e]
  ipra_rcases isP_01 p as hp0 | hp1
  · exact .orI₁ (mul_eq_zero_of_left hp0)
  · ipra_rcases eq_or_ne (rem Q p) zero as hdiv | hnd with [hp1]
    · exact .orI₂ (by ipra_rw [hp1, eqb_of_eq hdiv, one_mul])
    · exact .orI₁ (mul_eq_zero_of_right (eqb_of_ne hnd))

private abbrev radiusBody : PTm 2 :=
  LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.pB
    LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.F₁

private theorem radius_at (Q p : PTm n) : inst2 radiusBody p Q = pw p (inst2 eB p Q) :=
  (LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.inst2_pB _ p Q).trans (congrArg (fun b => pw b (inst2 eB p Q)) (inst2_F₁ p Q))

/-- An active correction slot has prime index at least two. -/
theorem active_prime (Q p : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ one) :
    Γ ⊢[PRAAx] le two p := by
  ipra_rcases isP_01 p as hp0 | hp1 with [h]
  · rw [inst2_e] at h
    ipra_rw [hp0, zero_mul] at h
    exact succ_ne_zero' _ h.eqSymm
  · exact (prime_of_isP hp1).andE₁

/-- The correction fold depends only on the supplied values at its
active slots. -/
theorem correction_congr_active (Q X Y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      inst2 eB (var 0) (Syn.shift Q) ≐ one ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))) :
    Γ ⊢[PRAAx] correction Q X ≐ correction Q Y := by
  unfold correction
  apply GaussianRationalFiniteProduct.product_congr_bounded
  ipra_enter [hp] using [subst_pairT]
  ipra_rw [factor_at, factor_at]
  ipra_rcases mask_cases (Syn.shift Q) (var 0) as h0 | h1 with [hp]
  · ipra_rw [factor_inactive _ _ _ h0, factor_inactive _ _ _ h0]
  · have entries := Prf.impE (Prf.impE h.allOpen.wk.wk hp) h1
    exact (factor_active _ _ _ h1).eqTrans
      ((GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) entries).eqTrans
        (factor_active _ _ _ h1).eqSymm)

private theorem factor_radius (Q p z : PTm n)
    (on : Γ ⊢[PRAAx] inst2 eB p Q ≐ one ⟶ bounded z one one) :
    Γ ⊢[PRAAx] bounded (factor Q p z) (inst2 radiusBody p Q) one := by
  rw [radius_at]
  ipra_rcases mask_cases Q p as h0 | h1 with [on]
  · have radius : ((inst2 eB p Q ≐ zero) :: Γ) ⊢[PRAAx] pw p (inst2 eB p Q) ≐ one := by
      ipra_rw [h0, pw_zero]
    exact bound_congr (factor_inactive Q p z h0).eqSymm radius.eqSymm (.eqRefl _) qone_bounded
  · have radius : ((inst2 eB p Q ≐ one) :: Γ) ⊢[PRAAx] pw p (inst2 eB p Q) ≐ p := by
      ipra_rw [h1, Common.pw_one]
    have h2 : ((inst2 eB p Q ≐ one) :: Γ) ⊢[PRAAx] le (one + one) p :=
      le_congr (by ipra_ring) (.eqRefl _) (active_prime Q p h1)
    exact bound_congr (factor_active Q p z h1).eqSymm radius.eqSymm (.eqRefl _)
      (bounded_radius_mono_same (le_refl one) h2
        (bounded_difference_one qone_bounded (.impE on h1)))

/-- The correction has norm at most the actual modulus once the live
local inputs have norm at most one. The proof first bounds it by the
actual radical and then uses the object divisibility of that radical. -/
theorem correction_bounded (Q Z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (localBounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      inst2 eB (var 0) (Syn.shift Q) ≐ one ⟶
        bounded (entry (Syn.shift Z) (var 0)) one one)) :
    Γ ⊢[PRAAx] bounded (correction Q Z) Q one := by
  have pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      bounded (inst2 factorBody (var 0) (Syn.shift (pairT Q Z)))
        (inst2 radiusBody (var 0) (Syn.shift Q)) one) := by
    ipra_enter [hp] using [subst_pairT]
    exact bound_congr (factor_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (factor_radius _ _ _ (.impE localBounds.allOpen.wk hp))
  exact bounded_radius_mono_same (le_refl one)
    (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le' (rad_pos Q) (rad_dvd Q) hQ)
    (bounded_product_by_radii factorBody radiusBody (pairT Q Z) Q (succ Q) pointwise)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection
