import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.LinearCombination

/-! # Vanishing order of rational polynomial products and powers

Includes a bounded decision procedure for the invariant used
in the induction on the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (add add_guard multiply multiply_guard subst_multiply)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarZero subst_scalarZero scalar_zero_represents)
open RationalNormalForm (wellFormed normalize_well_formed denominator_positive)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside)
open RationalPolynomialProductGaussianEmbedding
  (coefficient coefficient_zero coefficient_succ coefficient_well_formed subst_coefficient
   contribution contribution_inside contribution_outside product product_lookup subst_product)
open RationalRepresentations (represents_add represents_multiply represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalDivision (multiply_zero_left multiply_zero_right)

theorem add_zero_right (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add x scalarZero ≐ x :=
  (RationalDivision.add_zero_right x).eqTrans (RationalNormalForm.normalize_fixed_point x hx)

def starts (A N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0) (Syn.shift u) ⟶ entry (Syn.shift A) (var 0) ≐ scalarZero)
ipra_subst starts [Syn.subst_shift,Syn.shift_subst]

theorem starts_at (A N u i : PTm n) (ha : Γ ⊢[PRAAx] starts A N u)
    (hi : Γ ⊢[PRAAx] lt i N) (hu : Γ ⊢[PRAAx] lt i u) :
    Γ ⊢[PRAAx] entry A i ≐ scalarZero := by
  ipra_elim ha at i with [hi,hu] using [starts,subst_entry,subst_scalarZero]

theorem padded_zero (A N u i : PTm n) (ha : Γ ⊢[PRAAx] starts A N u)
    (hu : Γ ⊢[PRAAx] lt i u) : Γ ⊢[PRAAx] padded A N i ≐ scalarZero := by
  ipra_cases (lt_or_le i N) as [inside,outside] with [ha,hu]
  · exact (padded_inside _ _ _ inside).eqTrans (starts_at _ _ _ _ ha inside hu)
  · exact padded_outside _ _ _ outside

private theorem contribution_zero (A B t M u v k i : PTm n)
    (ha : Γ ⊢[PRAAx] starts A t u) (hb : Γ ⊢[PRAAx] starts B (succ M) v)
    (hk : Γ ⊢[PRAAx] lt k (u+v)) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] contribution A B M k i ≐ scalarZero := by
  ipra_cases (lt_or_le k i) as [late,early] with [ha,hb,hk,hi]
  · exact contribution_outside _ _ _ _ _ late
  refine (contribution_inside _ _ _ _ _ early).eqTrans ?_
  ipra_cases (lt_or_le i u) as [left,right] with [ha,hb,hk,hi,early]
  · ipra_rw [starts_at _ _ _ _ ha hi left] using [subst_multiply]
    exact multiply_zero_left _
  · have small : (le u i :: le i k :: Γ) ⊢[PRAAx] lt (monus k i) v := by
      ipra_le sl hk + sl right with natEq (eq_add_of_le early)
    ipra_rw [padded_zero _ _ _ _ hb small] using [subst_multiply]
    exact multiply_zero_right _

theorem coefficient_vanishes (A B t M u v k : PTm n)
    (ha : Γ ⊢[PRAAx] starts A t u) (hb : Γ ⊢[PRAAx] starts B (succ M) v)
    (hk : Γ ⊢[PRAAx] lt k (u+v)) :
    Γ ⊢[PRAAx] coefficient A B M t k ≐ scalarZero := by
  ipra_induct_upto t using [subst_coefficient,subst_scalarZero]
  · exact coefficient_zero _ _ _ _
  · ipra_step [ih,hi] with [ha,hb,hk] using [subst_starts,subst_coefficient,subst_scalarZero]
    have e := contribution_zero _ _ _ _ _ _ _ _ ha hb hk hi
    exact (coefficient_succ _ _ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _) e).eqTrans
      ((add_zero_right _ (coefficient_well_formed _ _ _ _ _)).eqTrans ih))

theorem product_starts (A B N M u v : PTm n)
    (ha : Γ ⊢[PRAAx] starts A (succ N) u) (hb : Γ ⊢[PRAAx] starts B (succ M) v) :
    Γ ⊢[PRAAx] starts (product A B N M) (succ (N+M)) (u+v) := by
  unfold starts
  ipra_enter [hi,hu] with [ha,hb] using [subst_starts,subst_product,subst_scalarZero]
  exact (product_lookup _ _ _ _ _ (Common.le_of_lt_succ hi)).eqTrans
    (coefficient_vanishes _ _ _ _ _ _ _ ha hb hu)

#print axioms coefficient_vanishes
#print axioms product_starts

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialPowers (powerPrefix prefix_succ subst_powerPrefix power)

private def orderSyntax : BFm 3 :=
  .all (var 1) (.imp (.eq (monus (succ (var 0)) (var 3)) zero)
    (.eq (entry (var 1) (var 0)) scalarZero))

def orderBit (A N u : PTm n) := bit orderSyntax ![A,N,u]

@[simp] theorem subst_orderBit {l : ℕ} (σ : Fin n → PTm l) (A N u : PTm n) :
    Syn.subst σ (orderBit A N u) = orderBit (Syn.subst σ A) (Syn.subst σ N) (Syn.subst σ u) := by
  simp only [orderBit,bit_subst]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem order_test (A N u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (orderBit A N u ≐ one) (starts A N u) := by
  have third : Syn.up ![A,N,u] 3 = Syn.shift u := rfl
  simpa only [third,orderBit,orderSyntax,starts,lt,le,formula,Fm.subst_all,
    Fm.subst_imp,Fm.subst_eq,subst_ap2,PTm.subst_monus,subst_entry,subst_scalarZero,
    Syn.subst_var,Syn.shift_var,PTm.subst_zero,PTm.subst_succ,Syn.up_zero,Syn.up_succ,Syn.up_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Fin.succ_zero_eq_one] using bounded_reflection (Γ := Γ) orderSyntax ![A,N,u]

theorem starts_zero (A N : PTm n) : Γ ⊢[PRAAx] starts A N zero := by
  unfold starts
  ipra_enter [_hi,hu]
  exact lt_zero_absurd _ hu

theorem starts_one (A N : PTm n) (h : Γ ⊢[PRAAx] entry A zero ≐ scalarZero) :
    Γ ⊢[PRAAx] starts A N one := by
  unfold starts
  ipra_enter [_hi,hu] with [h] using [subst_entry,subst_scalarZero]
  exact (entry_congr (.eqRefl _) (le_antisymm (Common.le_of_lt_succ hu) (zero_le _))).eqTrans h

private theorem next_order (A N u K j : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (hj : Γ ⊢[PRAAx] lt j K)
    (ih : Γ ⊢[PRAAx] starts (powerPrefix A N K j) (succ (j*N)) (j*u)) :
    Γ ⊢[PRAAx] starts (powerPrefix A N K (succ j)) (succ (succ j*N)) (succ j*u) := by
  ipra_rw [prefix_succ A N K j hj,succ_mul j N,succ_mul j u] using [subst_starts]
  exact product_starts _ _ _ _ _ _ ih ha

theorem prefix_starts (A N u K j : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u)
    (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] starts (powerPrefix A N K j) (succ (j*N)) (j*u) := by
  refine (order_test _ _ _).iffMp ?_
  ipra_induct_upto j using [subst_powerPrefix,subst_orderBit]
  · apply (order_test _ _ _).iffMpr
    ipra_rw [zero_mul u] using [subst_starts]
    exact starts_zero _ _
  · ipra_step [ih,hi] with [ha,hj] using [subst_starts,subst_powerPrefix,subst_orderBit]
    exact (order_test _ _ _).iffMpr (next_order _ _ _ _ _ ha (le_trans hi hj)
      ((order_test _ _ _).iffMp ih))

theorem power_starts (A N u K : PTm n) (ha : Γ ⊢[PRAAx] starts A (succ N) u) :
    Γ ⊢[PRAAx] starts (power A N K) (succ (K*N)) (K*u) :=
  prefix_starts _ _ _ _ _ ha (le_refl _)

#print axioms order_test
#print axioms starts_one
#print axioms power_starts

end LeanProofs.IPRA.Analysis.RationalPolynomialOrder
