import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionVanish
import IPRADerivations.Core.InductTactics

/-! # A divisibility criterion from one row

In the power basis of an integral monic quotient, multiplication by G
vanishes modulo D exactly when its leading coefficient row does.
For coefficient k, counted from the leading term, follow the diagonal
from column k of that row to column zero of row k. Each step adds an
integral multiple of another entry of the leading row. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10200

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadNeighborIntegralResidue (holds subst_holds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientsZero (G m D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    holds (embed (cell (Syn.shift G) (var 0) zero)) (Syn.shift D) zero)

def leadingRowZero (A m D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    holds (cell (Syn.shift A) (slot (Syn.shift m) zero) (var 0)) (Syn.shift D) zero)

ipra_subst coefficientsZero [Syn.subst_shift,Syn.shift_subst]
ipra_subst leadingRowZero [Syn.subst_shift,Syn.shift_subst]

theorem coefficient_zero_at (G m D b : PTm n)
    (h : Γ ⊢[PRAAx] coefficientsZero G m D) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] holds (embed (cell G b zero)) D zero := by
  ipra_elim h at b with [hb] using [coefficientsZero,subst_holds]

theorem leading_zero_at (A m D j : PTm n)
    (h : Γ ⊢[PRAAx] leadingRowZero A m D) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] holds (cell A (slot m zero) j) D zero := by
  ipra_elim h at j with [hj] using [leadingRowZero,subst_holds]

private theorem recover_step (F G m D k b : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (h : Γ ⊢[PRAAx] leadingRowZero (action F G m) m D)
    (hk : Γ ⊢[PRAAx] lt k m) (hb : Γ ⊢[PRAAx] lt b k)
    (ih : Γ ⊢[PRAAx] holds (cell (action F G m) (slot m b) (monus k b)) D zero) :
    Γ ⊢[PRAAx] holds (cell (action F G m) (slot m (succ b)) (monus k (succ b))) D zero := by
  have hr : Γ ⊢[PRAAx] lt (succ b) m := lt_of_le_of_lt hb hk
  have e := Common.monus_succ_of_lt hb
  have hj := lt_congr e (.eqRefl _) (lt_of_le_of_lt (Common.monus_le_self k b) hk)
  have top := leading_zero_at _ _ _ _ h (le_of_lt hj)
  have prod := SpreadNeighborIntegralResidue.multiply hD top (row_holds D F m b hF (le_of_lt hr))
  ipra_rw [recover_cell F G m _ _ hr hj,← e] using [subst_holds]
  have s := SpreadNeighborIntegralResidue.add hD prod ih
  exact .andI s.andE₁ (s.andE₂.eqTrans (congrAp2 remF
    ((add_zero _).eqTrans (zero_mul _)) (.eqRefl _)))

private theorem recover_diagonal (F G m D k t : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (h : Γ ⊢[PRAAx] leadingRowZero (action F G m) m D)
    (hk : Γ ⊢[PRAAx] lt k m) (ht : Γ ⊢[PRAAx] le t k) :
    Γ ⊢[PRAAx] holds (cell (action F G m) (slot m t) (monus k t)) D zero := by
  ipra_induct_upto t (⟨trivial,trivial⟩) using [subst_holds,subst_cell,subst_slot,subst_action]
  · ipra_rw [monus_zero] using [subst_holds]
    exact leading_zero_at _ _ _ _ h hk
  · ipra_step [ih,hb] with [hD,hF,h,hk,ht] using
      [subst_holds,subst_cell,subst_slot,subst_action,subst_leadingRowZero,subst_integerRows]
    exact recover_step _ _ _ _ _ _ hD hF h hk (lt_of_lt_of_le hb ht) ih

theorem recover_coefficients (F G m D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (h : Γ ⊢[PRAAx] leadingRowZero (action F G m) m D) :
    Γ ⊢[PRAAx] coefficientsZero G m D := by
  unfold coefficientsZero
  ipra_enter [hk] with [hD,hF,h] using
    [subst_holds,subst_embed,subst_cell,subst_leadingRowZero,subst_action,subst_integerRows]
  ipra_scope k sh Δ
  have s := recover_diagonal _ _ _ _ k k hD hF h hk (le_refl k)
  ipra_rw [monus_self,RationalMonicReadback.first_cell _ _ _ _ hk] at s using [subst_holds]
  exact s

theorem leading_row_zero (F G m D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero)
    (h : Γ ⊢[PRAAx] coefficientsZero G m D) :
    Γ ⊢[PRAAx] leadingRowZero (action F G m) m D := by
  unfold leadingRowZero
  ipra_enter [hj] with [hD,hF,h] using
    [subst_holds,subst_slot,subst_action,subst_integerRows,subst_coefficientsZero]
  ipra_scope j sh Δ
  exact action_vanishes _ _ _ _ _ _ hD hF h
    (slot_range _ _ (le_trans (Common.one_le_succ j) hj)) hj

theorem leading_criterion (F G m D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] Fm.iff (leadingRowZero (action F G m) m D) (coefficientsZero G m D) :=
  .andI (.impI (recover_coefficients F G m D hD.wk hF.wk Prf.hyp0))
    (.impI (leading_row_zero F G m D hD.wk hF.wk Prf.hyp0))

theorem leading_criterion_closed :
    let F : PTm 4 := var 0
    let G : PTm 4 := var 1
    let m : PTm 4 := var 2
    let D : PTm 4 := succ (var 3)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (integerRows F m zero ⟶
        Fm.iff (leadingRowZero (action F G m) m D) (coefficientsZero G m D)) :=
  closeUniv 4 (.impI (leading_criterion _ _ _ _ (Common.one_le_succ _) Prf.hyp0))

#print axioms coefficient_zero_at
#print axioms leading_zero_at
#print axioms recover_coefficients
#print axioms leading_row_zero
#print axioms leading_criterion_closed

end LeanProofs.IPRA.Analysis.RationalMonicAction
