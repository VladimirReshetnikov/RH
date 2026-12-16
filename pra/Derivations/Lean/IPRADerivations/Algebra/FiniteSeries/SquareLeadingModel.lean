import IPRADerivations.Algebra.FiniteSeries.CubicSquareOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeadingOrder

/-! # The square of the leading row from a polynomial model

Let `(X, Z)` satisfy the cubic relation, with `Z` vanishing below `m ≥ 1`,
and let `X·Ψ(U)² = Φ(U)` for a series `U` of order two with unit row two,
a polynomial `Φ` of degree at most `m` with unit top coefficient, fixed by
the unit, and `Ψ` with unit constant term. Then `Z_m² = 1`.

`X` vanishes below `2m` with row `2m` equal to `Z_m²`
(`cubic_square_order`), so `Φ(U)` vanishes below `2m`, hence `Φ` below
`m` (`eval_order_vanish`), and row `2m` of the identity reads
`Z_m² = Φ_m = 1`. For the multiplication by `p` of the formal point,
`Φ/Ψ²` is the multiplication map in the `x`-coordinate: this is where the
global degree bound `deg Φ ≤ p²` enters. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_leading_of_model (q F R S N A X Z U Φ Ψ m e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (curve : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z)
    (fixX : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) X ≐ X)
    (X0 : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z m) (hm1 : Γ ⊢[PRAAx] le one m)
    (h2m : Γ ⊢[PRAAx] lt (m+m) N)
    (lowU : Γ ⊢[PRAAx] jetVanish q F N U two) (leadU : Γ ⊢[PRAAx] entry U two ≐ coeffUnit q F R S)
    (fixΦ : Γ ⊢[PRAAx] jetAct q F R S (succ m) (coeffUnit q F R S) Φ ≐ Φ)
    (topΦ : Γ ⊢[PRAAx] entry Φ m ≐ coeffUnit q F R S)
    (constΨ : Γ ⊢[PRAAx] entry Ψ zero ≐ coeffUnit q F R S)
    (model : Γ ⊢[PRAAx] jetMul q F R S N X
      (jetMul q F R S N (evalJet q F R S e N U Ψ) (evalJet q F R S e N U Ψ)) ≐
      evalJet q F R S m N U Φ) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S (entry Z m) (entry Z m)) ≐
      coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  let mul := jetMul q F R S N
  let W := evalJet q F R S e N U Ψ
  have mm : Γ ⊢[PRAAx] two * m ≐ m + m := by ipra_ring
  have h2m' : Γ ⊢[PRAAx] lt (two * m) N := lt_congr mm.eqSymm (.eqRefl _) h2m
  have sq := cubic_square_order q F R S N A X Z m pos curve fixX X0 hZ hm1 h2m
  have any0 : ∀ B : PTm n, ∀ L : PTm n, Γ ⊢[PRAAx] jetVanish q F L B zero := fun B L => by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  have low1 : Γ ⊢[PRAAx] jetVanish q F N U one :=
    jet_vanish_mono _ _ _ _ _ _ lowU Common.one_le_two
  -- row zero of `Ψ(U)` is the unit
  have hN : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) h2m
  have W0 : Γ ⊢[PRAAx] entry W zero ≐ u :=
    (eval_jet_leading_power q F R S e N U Ψ zero pos low1 (any0 Ψ (succ e)) (zero_le e) hN).eqTrans
      ((mul_pair_congr _ _ _ _ constΨ (coeff_power_zero _ _ _ _ _)).eqTrans (unit_square _ _ _ _ hq hF hR))
  have WW0 : Γ ⊢[PRAAx] entry (mul W W) zero ≐ u :=
    (entry_congr (.eqRefl _) (add_zero zero).eqSymm).eqTrans
      ((jet_mul_leading q F R S N W W zero zero pos (any0 W N) (any0 W N)
        (lt_congr (add_zero zero).eqSymm (.eqRefl _) hN)).eqTrans
        ((mul_pair_congr _ _ _ _ W0 W0).eqTrans (unit_square _ _ _ _ hq hF hR)))
  -- `Φ(U)` vanishes below `2m`
  have prodVanish : Γ ⊢[PRAAx] jetVanish q F N (mul X (mul W W)) ((m+m) + zero) :=
    jet_vanish_mul q F R S N X (mul W W) (m+m) zero sq.andE₁ (any0 _ N)
  have hz : Γ ⊢[PRAAx] jetVanish q F N (evalJet q F R S m N U Φ) (two * m) := by
    have h := jet_vanish_mono _ _ _ _ _ _ prodVanish
      (le_congr (.eqRefl _) (add_zero _).eqSymm (le_congr mm.eqSymm (.eqRefl _) (le_refl _)))
    ipra_rw [model] at h using [subst_jetVanish]
    exact h
  have Φlow := eval_order_vanish q F R S m N U Φ m two hq hF hR Common.one_le_two lowU leadU fixΦ hm1
    (le_succ_self m) (le_of_lt h2m') hz
  -- row `2m`
  have rowΦ := eval_jet_leading_order q F R S m N U Φ m two pos Common.one_le_two lowU Φlow (le_refl m) h2m'
  have upow : Γ ⊢[PRAAx] coeffPower q F R S (entry U two) m ≐ u :=
    (coeff_power_congr _ _ _ _ leadU (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)
  have rowRight : Γ ⊢[PRAAx] entry (evalJet q F R S m N U Φ) (m+m) ≐ u :=
    (entry_congr (.eqRefl _) mm.eqSymm).eqTrans (rowΦ.eqTrans
      ((mul_pair_congr _ _ _ _ topΦ upow).eqTrans (unit_square _ _ _ _ hq hF hR)))
  have rowLeft : Γ ⊢[PRAAx] entry (mul X (mul W W)) (m+m) ≐ entry X (m+m) := by
    have h := jet_mul_leading q F R S N X (mul W W) (m+m) zero pos sq.andE₁ (any0 _ N)
      (lt_congr (add_zero _).eqSymm (.eqRefl _) h2m)
    refine (entry_congr (.eqRefl _) (add_zero _).eqSymm).eqTrans (h.eqTrans ?_)
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) WW0).eqTrans ?_
    exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ h2m).eqSymm.eqTrans (entry_congr fixX (.eqRefl _)))
  exact sq.andE₂.eqSymm.eqTrans (rowLeft.eqSymm.eqTrans ((entry_congr model (.eqRefl _)).eqTrans rowRight))

#print axioms square_leading_of_model

end LeanProofs.IPRA.Algebra.FiniteSeries
