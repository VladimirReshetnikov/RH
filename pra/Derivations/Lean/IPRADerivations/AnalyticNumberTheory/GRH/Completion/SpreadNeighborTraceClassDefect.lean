import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdeal

/-! A frequency k has order d = q / gcd(k,q). The local p-block
depends only on whether the valuation of d is 0, 1, or larger.
Use the gcd rather than v_p(k) so the test also applies at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val le_val_of_dvd)
open SpreadNeighborIdeal (step subst_step)
open SourceCoefficientReductionSignedScalar (signed_congr signed_mul signed_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN om sq)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {e d g : PTm n}

theorem order_positive (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (step k q) := by
  have u := Common.pos_of_one_le hq
  exact Common.one_le_of_pos (pos_of_eq_mul u (SpreadNeighborIdeal.product k u))

theorem order_divides (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] dvd (step k q) q :=
  dvd_of_eq' (Common.pos_of_one_le (order_positive k hq))
    ((SpreadNeighborIdeal.product k (Common.pos_of_one_le hq)).eqTrans (mul_comm _ _))

theorem exponent_split (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p q ≐ val p (gcd k q) + val p (step k q) := by
  have u := Common.pos_of_one_le hq
  have t := SpreadNeighborIdeal.product k u
  exact (ValuationMul.val_congr p t).eqTrans
    (ValuationMul.val_mul hp (Euler.gcd_positive_of_right u) (pos_of_eq_mul u t))

theorem test_pass (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le e (val p (gcd k q))) :
    Γ ⊢[PRAAx] eqb (rem k (pw p e)) (rem zero (pw p e)) ≐ one := by
  have hg := Euler.gcd_positive_of_right (a := k) (Common.pos_of_one_le hq)
  have d := dvd_trans' (Common.pos_pw (Common.pos_of_two_le hp) e) hg
    (dvd_of_le_val hp h) (gcd_dvd_at hg).andE₁
  exact eqb_of_eq (d.eqTrans (rem_zero _).eqSymm)

theorem test_fail (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] lt (val p (gcd k q)) e) (t : Γ ⊢[PRAAx] le e (val p q)) :
    Γ ⊢[PRAAx] eqb (rem k (pw p e)) (rem zero (pw p e)) ≐ zero := by
  have hg := Euler.gcd_positive_of_right (a := k) (Common.pos_of_one_le hq)
  refine eqb_of_ne (.impI ?_)
  have d : ((rem k (pw p e) ≐ rem zero (pw p e)) :: Γ) ⊢[PRAAx] dvd (pw p e) (gcd k q) :=
    gcd_greatest' (Common.pos_pw (Common.pos_of_two_le hp.wk) e)
      (Prf.hyp0.eqTrans (rem_zero _)) (dvd_of_le_val hp.wk t.wk)
  exact not_succ_le_self _ _ (le_trans h.wk (le_val_of_dvd hp.wk hg.wk d))

theorem local_full (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] val p q ≐ succ e) (t : Γ ⊢[PRAAx] val p (step k q) ≐ zero) :
    Γ ⊢[PRAAx] ramanujanFactor p e k zero ≐ signed (pw p e * pred p) zero := by
  have u := h.eqSymm.eqTrans ((exponent_split k hq hp).eqTrans
    ((congrAdd (.eqRefl _) t).eqTrans (add_zero _)))
  have w := le_congr u.eqSymm (.eqRefl _) (le_refl _)
  unfold ramanujanFactor
  dsimp only
  ipra_rw [test_pass hq hp.andE₁ w,test_pass hq hp.andE₁ (le_trans (le_succ_self _) w),pw_succ]
    using [subst_signed]
  exact signed_congr (by ipra_lc 𝔞 (pw p e)*natEq (Common.pos_of_two_le hp.andE₁))

theorem local_single (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] val p q ≐ succ e) (t : Γ ⊢[PRAAx] val p (step k q) ≐ one) :
    Γ ⊢[PRAAx] ramanujanFactor p e k zero ≐ signed zero (pw p e) := by
  have u := h.eqSymm.eqTrans ((exponent_split k hq hp).eqTrans (congrAdd (.eqRefl _) t))
  have w : Γ ⊢[PRAAx] e ≐ val p (gcd k q) := by ipra_lc natEq u
  unfold ramanujanFactor
  dsimp only
  have f := test_fail hq hp.andE₁ (lt_congr w (.eqRefl _) (le_refl (succ e)))
    (le_congr (.eqRefl _) h.eqSymm (le_refl _))
  ipra_rw [f,test_pass hq hp.andE₁ (le_congr w.eqSymm (.eqRefl _) (le_refl _)),mul_zero,
    Common.mul_one_right] using [subst_signed]

theorem local_square (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] val p q ≐ succ e) (t : Γ ⊢[PRAAx] le two (val p (step k q))) :
    Γ ⊢[PRAAx] ramanujanFactor p e k zero ≐ signed zero zero := by
  have u := h.eqSymm.eqTrans (exponent_split k hq hp)
  have w : Γ ⊢[PRAAx] lt (val p (gcd k q)) e := by
    ipra_le! with [u,t]
  have v := le_congr (.eqRefl _) h.eqSymm (le_refl _)
  unfold ramanujanFactor
  dsimp only
  ipra_rw [test_fail hq hp.andE₁ (lt_of_lt_of_le w (le_succ_self _)) v,
    test_fail hq hp.andE₁ w (le_trans (le_succ_self _) v),mul_zero,mul_zero] using [subst_signed]

#print axioms local_full
#print axioms local_single
#print axioms local_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
