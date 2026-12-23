import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameLeading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction

/-! # Two power divisibility tests after an integral change of basis

For a denominator p^δ, test the entire numerator modulo p^δ and the
first k blocks modulo p^(δ+1). Once the depth is minimal, a single
residue modulo p determines the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m t d s k Z U L R Y δ : PTm n}

def powerBit (Q p m d k s δ Z : PTm n) :=
  let P := pw p (succ δ)
  eqb (changeBase Q (pw p δ) m (d*s) Z) zero *
    eqb (mul P m (d*s) (d*k) (changeBase Q P m (d*s) Z) (headIn P (d*k) (d*monus s k))) zero

ipra_subst powerBit [subst_eqb,subst_mul,subst_headIn,subst_changeBase]

theorem powerBit_zero (Q p m d k s Z : PTm n) :
    Γ ⊢[PRAAx] powerBit Q p m d k s zero Z ≐ leadingBit p m d k s zero (changeBase Q p m (d*s) Z) := by
  dsimp only [powerBit,leadingBit]
  have e : Γ ⊢[PRAAx] pw p (succ zero) ≐ p := Common.pw_one p
  ipra_rw [e,pw_zero,changeBase_one,IPRA.zero_mul] using [subst_eqb,subst_mul,subst_headIn,subst_changeBase]

private theorem reduce_zero (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one δ)
    (z : Γ ⊢[PRAAx] changeBase Q (pw p δ) m t Z ≐ zero) :
    Γ ⊢[PRAAx] changeBase Q p m t Z ≐ zero := by
  have a := changeBase_comp Q m t Z hp (pw_one_le hp δ) (Common.dvd_pw p hd)
  ipra_rw [z] at a using [subst_changeBase]
  exact a.eqSymm.eqTrans (changeBase_zero _ _ hp (pw_one_le hp δ))

theorem powerBit_leading (k : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (minimal : Γ ⊢[PRAAx] (changeBase Q p m (d*s) Z ≐ zero) ⟶ (δ ≐ zero)) :
    Γ ⊢[PRAAx] powerBit Q p m d k s δ Z ≐ leadingBit p m d k s δ (changeBase Q p m (d*s) Z) := by
  ipra_cases (eq_or_ne δ zero) as [z,nz] with [hp,minimal]
  · ipra_rw [z] using [subst_powerBit,subst_leadingBit]
    exact powerBit_zero _ _ _ _ _ _ _
  have hd := OrderTactics.one_le_of_ne_zero nz
  dsimp only [powerBit,leadingBit]
  refine (mul_eq_zero_of_left (eqb_of_ne (.impI ?_))).eqTrans
    (mul_eq_zero_of_left (eqb_of_ne (.impI ?_))).eqSymm
  · exact nz.wk.impE (minimal.wk.impE (reduce_zero hp.wk hd.wk .hyp0))
  exact nz.wk.impE (.orE (zero_or_zero_of_mul Prf.hyp0) .hyp0 (minimal.wk.wk.impE .hyp0))

theorem powerBit_product (k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le one Q)
    (div : Γ ⊢[PRAAx] dvd p Q) (hy : Γ ⊢[PRAAx] lt Y (size p m (d*s)))
    (minimal : Γ ⊢[PRAAx] (Y ≐ zero) ⟶ (δ ≐ zero))
    (basis : Γ ⊢[PRAAx] basisChange p (d*s) L R)
    (a : Γ ⊢[PRAAx] changeBase Q p m (d*s) Z ≐ Y)
    (b : Γ ⊢[PRAAx] changeBase Q p (d*s) (d*s) U ≐ L) :
    Γ ⊢[PRAAx] powerBit Q p m d k s δ (mul Q m (d*s) (d*s) Z U) ≐
      leadingBit p m d k s δ (mul p m (d*s) (d*s) Y L) := by
  have h := le_trans Common.one_le_two hp
  have e := (changeBase_mul m (d*s) (d*s) Z U h hQ div).eqTrans (mul_eq _ _ _ _ a b)
  have minProd : Γ ⊢[PRAAx] (changeBase Q p m (d*s) (mul Q m (d*s) (d*s) Z U) ≐ zero) ⟶
      (δ ≐ zero) := .impI (minimal.wk.impE (zero_of_mul_basis hp.wk basis.wk hy.wk
        (e.wk.eqSymm.eqTrans .hyp0)))
  refine (powerBit_leading k h minProd).eqTrans ?_
  ipra_rw [e] using [subst_leadingBit]

#print axioms powerBit_zero
#print axioms powerBit_leading
#print axioms powerBit_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
