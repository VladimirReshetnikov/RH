import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative

/-! Extract r from the Euler derivative of a polynomial of degree rf
supported at multiples of r. At a supported index i the weight rf−i
is r times f−⌊i/r⌋. At every other index the coefficient is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalEulerDerivative (eulerCoefficients euler_coefficient)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_multiply natScale_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (f r i : PTm n) := monus f (quo i r)

ipra_subst weight

theorem weight_exact (e f r i : PTm n)
    (hd : Γ ⊢[PRAAx] e ≐ r*f) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] le i e) (hit : Γ ⊢[PRAAx] rem i r ≐ zero) :
    Γ ⊢[PRAAx] monus e i ≐ r * weight f r i := by
  have a := (div_mod_at (x := i) (Common.pos_of_one_le hr)).andE₁.eqTrans
    ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
  have b := le_congr a hd hi
  have k : Γ ⊢[PRAAx] le (quo i r) f :=
    .orE (lt_or_le f (quo i r)) (le_lt_absurd _ b.wk (Order.mul_lt_mul_left hr.wk Prf.hyp0)) Prf.hyp0
  apply add_left_cancel (a := i)
  refine (eq_add_of_le hi).eqSymm.eqTrans (hd.eqTrans ?_)
  unfold weight
  exact (congrMul (.eqRefl r) (eq_add_of_le k)).eqTrans
    (Prf.eqTrans (by ipra_ring) (congrAdd a.eqSymm (.eqRefl _)))

theorem scale_vanish (t a : PTm n) (h : Γ ⊢[PRAAx] recode a ≐ qzero) :
    Γ ⊢[PRAAx] natScale t a ≐ qzero :=
  (natScale_as_product _ _).eqTrans ((qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _)))

theorem euler_scale (a e f r i : PTm n)
    (hd : Γ ⊢[PRAAx] e ≐ r*f) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] le i e)
    (support : Γ ⊢[PRAAx] (neg (rem i r ≐ zero) ⟶ recode a ≐ qzero)) :
    Γ ⊢[PRAAx] natScale (monus e i) a ≐ natScale r (natScale (weight f r i) a) := by
  refine Prf.eqTrans ?_ (natScale_multiply _ _ _).eqSymm
  refine Prf.orE (eq_or_ne (rem i r) zero) ?_ ?_
  · exact natScale_congr (weight_exact _ _ _ _ hd.wk hr.wk hi.wk Prf.hyp0) (.eqRefl _)
  · exact (scale_vanish _ _ (support.wk.impE Prf.hyp0)).eqTrans
      (scale_vanish _ _ (support.wk.impE Prf.hyp0)).eqSymm

theorem euler_multiple (W e f r i : PTm n)
    (hd : Γ ⊢[PRAAx] e ≐ r*f) (hr : Γ ⊢[PRAAx] le one r)
    (hi : Γ ⊢[PRAAx] le i e)
    (support : Γ ⊢[PRAAx] (neg (rem i r ≐ zero) ⟶ recode (entry W i) ≐ qzero)) :
    Γ ⊢[PRAAx] entry (eulerCoefficients W e) i ≐ natScale r (natScale (weight f r i) (entry W i)) :=
  (euler_coefficient W e i (Common.lt_succ_of_le hi)).eqTrans
    (euler_scale _ _ _ _ _ hd hr hi support)

#print axioms weight_exact
#print axioms scale_vanish
#print axioms euler_scale
#print axioms euler_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
