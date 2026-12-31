import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitOperator
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitPeriod

/-! # Moving a power across a product in a monic quotient

Shift the first factor by s and the whole product by t. When F
divides X^(s+t) − 1 the two shifts cancel. The coefficient rows of
the second factor can be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge (monicList)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values_congr)
open GaussianPolynomialMultiplicationMatrix (slot slot_range stageF)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPowerFactorMonicQuotient (zeroRemainder)
open RationalMonicAction (action product)
open RationalMonicSplitProduct (productRemainder)
open RationalSquareComposition (same sameRow mul trans symm assoc compose refl subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_restart (F G m s t r j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (atPower F (orbitRows F G m s) m t) r j ≐
      cell (atPower F G m (s+t)) r j := by
  have hv := (stage_pair F G m s hm hF hG).andE₁
  refine (power_cell F _ m t r j hm hF hv hr hj).eqTrans ?_
  refine (restart F G m s (t+j) _ hm hF hG (slot_range m r hr)).eqTrans ?_
  refine .eqTrans ?_ (power_cell F G m (s+t) r j hm hF hG hr hj).eqSymm
  exact entry_congr (values_congr (congrAp2 stageF (add_assoc s t j).eqSymm (.eqRefl _))
    (.eqRefl _) (.eqRefl _)) (.eqRefl _)

theorem shift_twice (F G m s t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m t) (atPower F G m s) m)
      (atPower F G m (s+t)) m := by
  refine trans (shift_action F _ m t hm hF (stage_pair F G m s hm hF hG).andE₁) ?_
  unfold same sameRow
  ipra_enter [hr,hj] with [hm,hF,hG] using [subst_atPower,subst_orbitRows,subst_rowShape]
  ipra_scope [r,j] sh Δ
  exact power_restart _ _ _ (sh s) (sh t) r j hm hF hG hr hj

theorem move_left (F G B D m T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (e : Γ ⊢[PRAAx] same (mul T (action F G m) m) (action F B m) m) :
    Γ ⊢[PRAAx] same (mul T (action F (productRemainder F G D m) m) m)
      (action F (productRemainder F B D m) m) m := by
  refine trans (compose (refl T m) (product F G D m hm len hF)) ?_
  refine trans (symm (assoc T _ _ m)) ?_
  exact trans (compose e (refl (action F D m) m)) (symm (product F B D m hm len hF))

theorem shifted_product (F G D m s : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m s) (action F (productRemainder F G D m) m) m)
      (action F (productRemainder F (orbitRows F G m s) D m) m) m :=
  move_left F G _ D m _ hm len hF (shift_action F G m s hm hF hG)

theorem restore_product (F G D m k s t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (sum : Γ ⊢[PRAAx] s+t ≐ succ k)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F m) m k) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m t)
      (action F (productRemainder F (orbitRows F G m s) D m) m) m)
      (action F (productRemainder F G D m) m) m := by
  refine move_left F _ G D m _ hm len hF (trans (shift_twice F G m s t hm hF hG) ?_)
  ipra_rw [sum] using [subst_same,subst_atPower]
  exact period_action F G m k hm hF hG divides

#print axioms power_restart
#print axioms shift_twice
#print axioms move_left
#print axioms shifted_product
#print axioms restore_product

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
