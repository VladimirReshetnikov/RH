import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.CubicSquareOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeadingOrder
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff
import IPRADerivations.Foundations.SequencePrefixRules

/-! # The square of the leading row from a polynomial model

The identity `X·Ψ(U)² = Φ(U)` is needed only through row `2m`.
The cubic relation makes `X` vanish below `2m` and identifies that row
with `Z_m²`. As `Ψ(U)` has unit constant term, the same holds for
`Φ(U)`. Since `U` has order two and unit leading row, this gives
`Z_m² = Φ_m = 1`.

In `square_leading_of_rows_at` the degree bound `d` on `Φ` can exceed
`m`. The full model `square_leading_of_model` takes `d = m` and uses
equality of the series to get agreement through row `2m`. For
multiplication by `p` of the formal point, `Φ/Ψ²` is the multiplication
map in the `x`-coordinate. This is where the global degree bound
`deg Φ ≤ p²` enters. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix
  (sameThrough subst_sameThrough same_through_at same_through_of_eq)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Vanishing below `e` moves across rows that agree up to `d ≥ e − 1`. -/
theorem vanish_of_rows (q F N : PTm n) {A B d e : PTm n} (rows : Γ ⊢[PRAAx] sameThrough A B d)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A e) (he : Γ ⊢[PRAAx] le e (succ d)) :
    Γ ⊢[PRAAx] jetVanish q F N B e := by
  unfold jetVanish
  ipra_enter [hi,hlow] with [rows,hA,he] using [subst_sameThrough,subst_jetVanish,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,N,A,B,d,e]
  exact (same_through_at rows (Common.le_of_lt_succ (le_trans hlow he))).eqSymm.eqTrans
    (jet_vanish_at _ _ _ _ _ _ hA hi hlow)

theorem square_leading_of_rows_at (q F R S N A X Z U Φ Ψ m e d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (curve : Γ ⊢[PRAAx] cubicRelation q F R S N A X Z)
    (fixX : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) X ≐ X)
    (X0 : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hZ : Γ ⊢[PRAAx] jetVanish q F N Z m) (hm1 : Γ ⊢[PRAAx] le one m)
    (h2m : Γ ⊢[PRAAx] lt (m+m) N)
    (lowU : Γ ⊢[PRAAx] jetVanish q F N U two) (leadU : Γ ⊢[PRAAx] entry U two ≐ coeffUnit q F R S)
    (hmd : Γ ⊢[PRAAx] le m d) (fixΦ : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Φ ≐ Φ)
    (topΦ : Γ ⊢[PRAAx] entry Φ m ≐ coeffUnit q F R S)
    (constΨ : Γ ⊢[PRAAx] entry Ψ zero ≐ coeffUnit q F R S)
    (rows : Γ ⊢[PRAAx] sameThrough (jetMul q F R S N X
      (jetMul q F R S N (evalJet q F R S e N U Ψ) (evalJet q F R S e N U Ψ)))
      (evalJet q F R S d N U Φ) (m + m)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S (entry Z m) (entry Z m)) ≐
      coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  let u := coeffUnit q F R S
  let mul := jetMul q F R S N
  let W := evalJet q F R S e N U Ψ
  have mm : Γ ⊢[PRAAx] two * m ≐ m + m := by ipra_ring
  have h2m' : Γ ⊢[PRAAx] lt (two * m) N := lt_congr mm.eqSymm (.eqRefl _) h2m
  have sq := cubic_square_order q F R S N A X Z m pos curve fixX X0 hZ hm1 h2m
  have low1 : Γ ⊢[PRAAx] jetVanish q F N U one :=
    jet_vanish_mono _ _ _ _ _ _ lowU Common.one_le_two
  -- row zero of `Ψ(U)` is the unit
  have hN : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) h2m
  have W0 : Γ ⊢[PRAAx] entry W zero ≐ u :=
    (eval_jet_leading_power q F R S e N U Ψ zero pos low1
      (jet_vanish_trivial _ _ _ _) (zero_le e) hN).eqTrans
      ((mul_pair_congr _ _ _ _ constΨ (coeff_power_zero _ _ _ _ _)).eqTrans (unit_square _ _ _ _ hq hF hR))
  have WW0 : Γ ⊢[PRAAx] entry (mul W W) zero ≐ u :=
    jet_mul_unit_at_zero q F R S N W W hq hF hR hN W0 W0
  -- `Φ(U)` vanishes below `2m`
  have prodVanish : Γ ⊢[PRAAx] jetVanish q F N (mul X (mul W W)) ((m+m) + zero) :=
    jet_vanish_mul q F R S N X (mul W W) (m+m) zero sq.andE₁ (jet_vanish_trivial _ _ _ _)
  have hz : Γ ⊢[PRAAx] jetVanish q F N (evalJet q F R S d N U Φ) (two * m) := by
    have h := jet_vanish_mono _ _ _ _ _ _ prodVanish
      (le_congr (.eqRefl _) (add_zero _).eqSymm (le_congr mm.eqSymm (.eqRefl _) (le_refl _)))
    exact vanish_of_rows q F N rows h (le_congr mm.eqSymm (.eqRefl _) (le_succ_self _))
  have Φlow := eval_order_vanish q F R S d N U Φ m two hq hF hR Common.one_le_two lowU leadU fixΦ hm1
    (le_trans hmd (le_succ_self d)) (le_of_lt h2m') hz
  -- row `2m`
  have rowΦ := eval_jet_leading_order q F R S d N U Φ m two pos Common.one_le_two lowU Φlow hmd h2m'
  have upow : Γ ⊢[PRAAx] coeffPower q F R S (entry U two) m ≐ u :=
    (coeff_power_congr _ _ _ _ leadU (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)
  have rowRight : Γ ⊢[PRAAx] entry (evalJet q F R S d N U Φ) (m+m) ≐ u :=
    (entry_congr (.eqRefl _) mm.eqSymm).eqTrans (rowΦ.eqTrans
      ((mul_pair_congr _ _ _ _ topΦ upow).eqTrans (unit_square _ _ _ _ hq hF hR)))
  have rowLeft : Γ ⊢[PRAAx] entry (mul X (mul W W)) (m+m) ≐ entry X (m+m) := by
    have h := jet_mul_leading q F R S N X (mul W W) (m+m) zero pos sq.andE₁ (jet_vanish_trivial _ _ _ _)
      (lt_congr (add_zero _).eqSymm (.eqRefl _) h2m)
    refine (entry_congr (.eqRefl _) (add_zero _).eqSymm).eqTrans (h.eqTrans ?_)
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) WW0).eqTrans ?_
    exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ h2m).eqSymm.eqTrans (entry_congr fixX (.eqRefl _)))
  exact sq.andE₂.eqSymm.eqTrans (rowLeft.eqSymm.eqTrans ((same_through_at rows (le_refl _)).eqTrans rowRight))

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
      coeffUnit q F R S :=
  square_leading_of_rows_at q F R S N A X Z U Φ Ψ m e m hq hF hR curve fixX X0 hZ hm1 h2m
    lowU leadU (le_refl m) fixΦ topΦ constΨ (same_through_of_eq model (m + m))

#print axioms vanish_of_rows
#print axioms square_leading_of_rows_at
#print axioms square_leading_of_model

end LeanProofs.IPRA.Algebra.FiniteSeries
