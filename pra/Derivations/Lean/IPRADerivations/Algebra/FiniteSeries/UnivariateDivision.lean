import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.DivisibleDilation

/-! # Recovering a univariate dilation witness

Divide the coordinates of coefficient i by p^i. A successful divisibility
test recovers a witness whose dilation is the given normalized jet.
The converse holds through the exponent of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indexDivisible (p F N A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    vectorMultiple (Syn.shift F) (pw (Syn.shift p) (var 0)) (entry (Syn.shift A) (var 0)))
ipra_subst indexDivisible [subst_vectorMultiple,subst_entry,Syn.subst_shift,Syn.shift_subst,pw]

theorem index_divisible_at {p F N A i : PTm n}
    (div : Γ ⊢[PRAAx] indexDivisible p F N A) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] vectorMultiple F (pw p i) (entry A i) := by
  ipra_elim div at i with [hi] using [indexDivisible,subst_vectorMultiple,subst_entry,pw]

def indexQuotientBody : PTm 2 :=
  let a := fstT (var 1)
  quotientVector (pw (fstT a) (var 0)) (sndT a) (entry (sndT (var 1)) (var 0))

def indexQuotient (p F N A : PTm n) :=
  sequence indexQuotientBody N (pairT (pairT p F) A)
ipra_subst indexQuotient [subst_sequence]

theorem index_quotient_at (p F N A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (indexQuotient p F N A) i ≐ quotientVector (pw p i) F (entry A i) := by
  refine (sequence_decode indexQuotientBody hi).eqTrans ?_
  ipra_eval [indexQuotientBody,subst_quotientVector,pw,subst_entry]

variable [Coefficients] [CoordinateCoefficients]

theorem jet_dilation_quotient (q F N p A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (norm : Γ ⊢[PRAAx] jetScale q F N one A ≐ A)
    (div : Γ ⊢[PRAAx] indexDivisible p F N A) :
    Γ ⊢[PRAAx] jetDilation q F N p (indexQuotient p F N A) ≐ A := by
  refine Prf.eqTrans ?_ norm
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,norm,div] using
    [subst_jetDilation,subst_indexQuotient,subst_jetScale,subst_indexDivisible]
  ipra_scope i sh Δ
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (index_quotient_at _ _ _ _ _ hi)).eqTrans ?_
  have fixed := (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr norm (.eqRefl i))
  exact (exact_quotient _ _ _ _ (pw_one_le hp i) fixed (index_divisible_at div hi)).eqTrans
    (entry_congr norm.eqSymm (.eqRefl i))

theorem index_divisible_dilation (p k F d A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k) :
    Γ ⊢[PRAAx] indexDivisible p F (succ d) (jetDilation (pw p k) F (succ d) p A) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  unfold indexDivisible
  ipra_enter [hi] with [pos,hk] using [subst_jetDilation,pw]
  ipra_rw [jet_dilation_at _ _ _ _ _ _ hi] using [subst_vectorMultiple]
  exact vector_multiple_power _ _ _ _ _ pos (le_trans (Common.le_of_lt_succ hi) hk)

#print axioms index_divisible_at
#print axioms index_quotient_at
#print axioms jet_dilation_quotient
#print axioms index_divisible_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
