import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftKernel
import IPRADerivations.Core.InductTactics

/-! Iterate the squared Weyl estimate on the exact matrix loop.
Each local inequality compares the ideal jet and the actual
matrix on the same incoming vector. There is no prefix bound
among the premises. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra exports
open LeanProofs.IPRA.Analysis
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_guard)
open TerminalGramProducer (ratio)
open TerminalLiftProduct (level lower gain predicted lower_step apply_gain)
open TerminalLiftResidual (norm close error transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def growth (x p j : PTm n) :=
  rationalLE (norm (s.reference x p j) (s.width x (succ j)) zero)
    (multiply (gain s.num s.den j x) (norm (s.value x p j) (s.width x j) zero))

def accuracy (I D x j : PTm n) :=
  le one (inst2 s.den j x) ⋏ le one (inst2 s.prec j x) ⋏
    rationalLE (error (s.width x (succ j)) (inst2 s.err j x) (inst2 s.prec j x))
      (predicted s.num s.den I D j x)

def localError (x p j : PTm n) :=
  close (s.applyAt s.jet x p j (s.value x p j)) (s.reference x p j)
    (s.width x (succ j)) zero zero (inst2 s.err j x) (inst2 s.prec j x)

def law (I D x p j : PTm n) :=
  le one (lower s.den D j x) ⋏ rationalLE (norm (s.value x p j) (s.width x j) zero)
    (level s.num s.den I D j x)

def stages (I D x p m : PTm n) :=
  rationalLE (norm (s.start x p) (s.width x zero) zero) (ratio I D) ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    s.accuracy (Syn.shift I) (Syn.shift D) (Syn.shift x) (var 0) ⋏
    s.growth (Syn.shift x) (Syn.shift p) (var 0) ⋏
    s.localError (Syn.shift x) (Syn.shift p) (var 0))

ipra_subst growth
ipra_subst accuracy
ipra_subst localError
ipra_subst law
ipra_subst stages [Syn.subst_shift,Syn.shift_subst,ratio]

theorem beginning (I D x p : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rationalLE (norm (s.start x p) (s.width x zero) zero) (ratio I D)) :
    Γ ⊢[PRAAx] s.law I D x p zero := by
  have den : Γ ⊢[PRAAx] lower s.den D zero x ≐ D :=
    (congrMul (.eqRefl D) (prod_zero s.den x)).eqTrans (Common.mul_one_right D)
  refine .andI (le_congr (.eqRefl _) den.eqSymm hd) ?_
  ipra_rw [s.initial x p,TerminalLiftProduct.first s.num s.den I D x]
  exact h

theorem propagate (I D x p j : PTm n)
    (ih : Γ ⊢[PRAAx] s.law I D x p j)
    (a : Γ ⊢[PRAAx] s.accuracy I D x j)
    (g : Γ ⊢[PRAAx] s.growth x p j)
    (e : Γ ⊢[PRAAx] s.localError x p j) :
    Γ ⊢[PRAAx] s.law I D x p (succ j) := by
  have hd := a.andE₁
  have den := le_congr (.eqRefl _) (lower_step s.den D j x).eqSymm (positive_product ih.andE₁ hd)
  have bound := transitive g (apply_gain s.num s.den I D j x _ hd ih.andE₂)
  have actual := transfer _ _ _ _ _ _ _ _ a.andE₂.andE₁ e bound a.andE₂.andE₂ (multiply_guard _ _)
  refine .andI den ?_
  ipra_rw [s.advance x p j,TerminalLiftProduct.next s.num s.den I D j x hd ih.andE₁]
  exact actual

theorem iterate (I D x p m : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] s.stages I D x p m) :
    Γ ⊢[PRAAx] s.law I D x p m := by
  ipra_induct_upto m (⟨le_QF _ _,le_QF _ _⟩) using [subst_law]
  · exact s.beginning _ _ _ _ hd h.andE₁
  · ipra_step [ih,hj] with [h] using [subst_law,subst_stages]
    have steps := h.andE₂
    ipra_specialize steps at (var 0) as b with [hj]
    exact s.propagate _ _ _ _ _ ih b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂

#print axioms propagate
#print axioms iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
