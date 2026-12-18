import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Program
import IPRADerivations.Core.SpecializeTactic

/-!
# Local integrality of every matrix in the Horner table
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (integralRect_zeroMat integralRect_matAdd)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Y : PTm 2} {p m N x y t i q : PTm n}

def integral (A : PTm 2) (p m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integralRect (Syn.shift p) (inst2 A (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift m))
ipra_subst integral [subst_integralRect,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem integral_at (a : Γ ⊢[PRAAx] integral A p m N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integralRect p (inst2 A i x) m m := by
  ipra_specialize a at i as e with [hi] using [integral,subst_integralRect,subst_inst2]
  exact e

private def line (A Y : PTm 2) (p m N x y t i : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶
    integralRect (Syn.shift p) (term A Y (Syn.shift m) (Syn.shift N) (Syn.shift x)
      (Syn.shift y) (Syn.shift t) (Syn.shift i) (var 0)) (Syn.shift m) (Syn.shift m))
ipra_subst line [subst_integralRect,subst_term,Syn.subst_shift,Syn.shift_subst]

private theorem line_at (s : Γ ⊢[PRAAx] line A Y p m N x y t i) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] integralRect p (term A Y m N x y t i q) m m := by
  ipra_specialize s at q as e with [Order.lt_succ_of_le hq] using [line,subst_integralRect,subst_term]
  exact e

private theorem index_lt (t : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (pred (monus N t)) N := by
  ipra_cases zero_or_succ (monus N t) as [z,s] with [hN]
  · ipra_rw [z,pred_zero]
    exact hN
  · exact lt_of_lt_of_le (Common.pred_lt s) (Common.monus_le_self _ _)

private theorem next_entry (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le i N)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral A p m N x)
    (b : Γ ⊢[PRAAx] integral Y p m (N+N) y) (s : Γ ⊢[PRAAx] line A Y p m N x y t i)
    (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] integralRect p (term A Y m N x y (succ t) i q) m m := by
  ipra_cases zero_or_succ q as [z,u] with [hp,hi,hN,a,b,s,hq]
  · ipra_rw [z,term_base A Y m x y t hi] using [subst_integralRect,subst_term]
    exact integral_at a (index_lt _ hN)
  · have h : _ ⊢[PRAAx] lt (pred q) N := le_congr u (.eqRefl _) hq
    have r : (q ≐ succ (pred q)) :: Γ ⊢[PRAAx] lt (i + pred q) (N + N) := by ipra_le sl hi + sl h
    ipra_rw [u,term_succ A Y m x y t hi h] using [subst_integralRect,subst_term]
    exact integralRect_matAdd _ _ _ _ _ hp (line_at s (le_of_lt h))
      (integralRect_matMul _ _ _ _ _ _ hp (line_at s h) (integral_at b r))

private theorem next_line (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le i N)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral A p m N x)
    (b : Γ ⊢[PRAAx] integral Y p m (N+N) y) (s : Γ ⊢[PRAAx] line A Y p m N x y t i) :
    Γ ⊢[PRAAx] line A Y p m N x y (succ t) i := by
  unfold line
  ipra_enter [hq] with [hp,hi,hN,a,b,s] using
    [subst_integralRect,subst_term,subst_integral,subst_line,subst_prime]
  exact next_entry hp hi hN a b s (Common.le_of_lt_succ hq)

private theorem all_integral (t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le i N)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integral A p m N x)
    (b : Γ ⊢[PRAAx] integral Y p m (N+N) y) : Γ ⊢[PRAAx] line A Y p m N x y t i := by
  ipra_binduct t using [subst_line]
  · unfold line
    ipra_enter [hq] with [hi,hp] using [subst_integralRect,subst_term,subst_prime]
    ipra_rw [term_zero A Y _ _ _ hi (Common.le_of_lt_succ hq)] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih] with [hp,hi,hN,a,b] using [subst_line,subst_prime,subst_integral]
    exact next_line hp hi hN a b ih

theorem term_integral (t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le i N)
    (hq : Γ ⊢[PRAAx] le q N) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integral A p m N x) (b : Γ ⊢[PRAAx] integral Y p m (N+N) y) :
    Γ ⊢[PRAAx] integralRect p (term A Y m N x y t i q) m m :=
  line_at (all_integral t hp hi hN a b) hq

#print axioms term_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
