import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularChange

/-! Sum the traces over all split places and reduce once modulo p.
Under this pairing, sending Y to AYB has adjoint X ↦ BXA.
The dual variable X need not be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceBody : PTm 2 :=
  let w := var 1
  diagonalSum (fstT (fstT w)) (sndT (fstT w)) (sndT w) (var 0)

def tupleTrace (p N s w : PTm n) := rem (ap2 (sumF traceBody) s (pairT (pairT p N) w)) p

def tracePair (p N s x y : PTm n) := tupleTrace p N s (product p N s x y)

ipra_subst tupleTrace [rem,subst_ap2]
ipra_subst tracePair

theorem trace_at (p N w l : PTm n) :
    Γ ⊢[PRAAx] inst2 traceBody l (pairT (pairT p N) w) ≐ diagonalSum p N w l := by
  ipra_eval [traceBody,subst_diagonalSum]

theorem trace_congr (p N s : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] tupleTrace p N s x ≐ tupleTrace p N s y := by
  ipra_rw [e] using [subst_tupleTrace]

theorem pair_congr (p N s : PTm n) {a b x y : PTm n}
    (e : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] tracePair p N s a x ≐ tracePair p N s b y :=
  trace_congr _ _ _ (product_congr _ _ _ e h)

theorem pair_lt (p N s x y : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (tracePair p N s x y) p := Euler.rem_lt hp _

theorem cyclic (p N s x y : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] tracePair p N s x y ≐ tracePair p N s y x := by
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hl] with [hp] using [subst_product]
  ipra_rw [trace_at,trace_at] using [subst_diagonalSum]
  exact cyclic_at _ _ _ _ _ _ hp hl

theorem transfer (p N s a b x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] tracePair p N s x (twoSided p N s a b y) ≐
      tracePair p N s (twoSided p N s b a x) y := by
  let z := product p N s a y
  refine (trace_congr _ _ _ (product_assoc p N s x z b hp hn).eqSymm).eqTrans ?_
  refine (cyclic _ _ _ _ _ hp).eqTrans ?_
  exact trace_congr _ _ _ ((product_assoc p N s b x z hp hn).eqSymm.eqTrans
    (product_assoc _ _ _ _ _ _ hp hn).eqSymm)

theorem trace_change (p N s a x : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hx : Γ ⊢[PRAAx] lt x (volume p N s)) :
    Γ ⊢[PRAAx] tupleTrace p N s (twoSided p N s a (reciprocal p N s a) x) ≐
      tupleTrace p N s x := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine (cyclic p N s (product p N s a x) _ hp).eqTrans (trace_congr _ _ _ ?_)
  refine (product_assoc _ _ _ _ _ _ hp hn).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ (left_inverse _ _ _ _ hp hn ha.andE₁ ha.andE₂) (.eqRefl _)).eqTrans
    (left_identity _ _ _ _ hp hn hx)

#print axioms pair_lt
#print axioms cyclic
#print axioms transfer
#print axioms trace_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
