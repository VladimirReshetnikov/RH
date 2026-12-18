import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Slices
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Integral

/-!
# Iterating synthetic division of a matrix polynomial

Store coefficients in an ordinary sequence. A division at A returns
another sequence of the same prescribed length, padding the leading
coefficient by zero. This lets later iterations choose a node using
the current polynomial.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence subst_entry)
open RationalBlockTriangular (zeroMat matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m N X A i t : PTm n}

def input : PTm 2 := entry (var 1) (var 0)

theorem input_at (X i : PTm n) : Γ ⊢[PRAAx] inst2 input i X ≐ entry X i := by
  ipra_eval [input,subst_entry]

def point (m N X A t : PTm n) := horner input (var 1) m N X A zero t
ipra_subst point [subst_horner]

private def body : PTm 2 :=
  let a := var (n := 2) 1
  quotient input (var 1) (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) one (var 0)

def deflate (m N X A : PTm n) := sequence body N (args m N X A)
ipra_subst deflate [subst_sequence,subst_args]

theorem deflate_at (m X A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (deflate m N X A) i ≐ quotient input (var 1) m N X A one i := by
  refine (sequence_decode body hi).eqTrans ?_
  ipra_eval [body,args,subst_quotient]

theorem point_zero (m X A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (point m N X A zero) (zeroMat m m) m m :=
  horner_zero _ _ _ _ _ (zero_le _) hN

theorem point_step (m X A t : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] point m N X A (succ t) ≐
      matAdd (entry X (pred (monus N t))) (matMul (point m N X A t) A m m m) m m := by
  refine (horner_step _ _ _ _ _ _ (zero_le _) hN).eqTrans ?_
  ipra_rw [input_at] using [subst_matAdd,subst_matMul]

theorem deflate_step (m X A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] entry (deflate m N X A) (pred (monus N t)) ≐ point m N X A t := by
  have j := Common.monus_succ_lt _ _ ht
  refine (deflate_at m X A (lt_congr (monus_succ _ _) (.eqRefl _) j)).eqTrans ?_
  unfold quotient point horner
  ipra_rw [← monus_succ N t,Common.monus_monus_of_le ht] using [subst_term]

theorem deflate_terminal (m X A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (entry (deflate m N X A) (pred N)) (zeroMat m m) m m := by
  ipra_rw [deflate_at m X A (Common.pred_lt (Common.pos_of_one_le hN))] using [subst_matEq]
  exact quotient_terminal _ _ _ _ _ (r := zero) hN

theorem deflate_next (m X A : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] matEq (entry X (succ i)) (matSub (entry (deflate m N X A) i)
      (matMul (entry (deflate m N X A) (succ i)) A m m m) m m) m m := by
  have e := (quotient_initial input (var 1) m X A hi).eqTrans (input_at _ _)
  ipra_rw [← e,deflate_at m X A (le_of_lt hi),deflate_at m X A hi] using
    [subst_matEq,subst_matSub,subst_matMul]
  exact quotient_next _ _ _ _ _ (r := zero) (le_of_lt hi) (le_trans (Common.one_le_succ _) hi)

theorem deflate_remainder (m X A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (entry X zero) (matSub (point m N X A N)
      (matMul (entry (deflate m N X A) zero) A m m m) m m) m m := by
  have e := (quotient_initial input (var 1) m X A (i := zero) hN).eqTrans (input_at _ _)
  ipra_rw [← e,deflate_at m X A (i := zero) hN] using [subst_matEq,subst_matSub,subst_matMul]
  exact quotient_remainder _ _ _ _ _ (r := zero) hN

private theorem constant_integral (N : PTm n) (a : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integral (var 1) p m N A := by
  unfold integral
  ipra_enter [hi] with [a] using [subst_integralRect,subst_inst2]
  exact a

theorem point_integral (t : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] integral input p m N X) :
    Γ ⊢[PRAAx] integralRect p (point m N X A t) m m :=
  term_integral _ hp (zero_le _) hN hN x (constant_integral _ a)

theorem deflate_integral (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] integral input p m N X) :
    Γ ⊢[PRAAx] integral input p m N (deflate m N X A) := by
  unfold integral
  ipra_enter [hi] with [hp,hN,a,x] using
    [subst_integralRect,subst_inst2,subst_deflate,subst_integral,subst_prime]
  ipra_rw [input_at,deflate_at _ _ _ hi] using [subst_integralRect]
  exact term_integral _ hp (zero_le _) hN hN x (constant_integral _ a)

#print axioms point_zero
#print axioms point_step
#print axioms deflate_step
#print axioms deflate_terminal
#print axioms deflate_next
#print axioms deflate_remainder
#print axioms point_integral
#print axioms deflate_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
