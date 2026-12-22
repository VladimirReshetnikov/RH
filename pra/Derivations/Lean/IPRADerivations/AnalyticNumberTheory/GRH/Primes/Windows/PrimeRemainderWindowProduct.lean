import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowMultiplicity
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicLogarithmComparison

/-! # One product over the primes in a twisted progression

The exponent at a prime is its character weight times the integer
part of the reciprocal weight and the totient. The product itself
does not involve a logarithm, a mesh, or a factorial. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalHarmonicInterval (horizon)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open PrimeRemainderHarmonicBound (logNum twistedResidue)
open ReciprocalWindow (allowance pay width)
open TerminalHarmonicProduct (amount mass product sum_of_powers)
open TerminalHarmonicRow (covered close)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A composite index contributes the factor one. -/
def factor : PTm 2 := pw (var 0) exponents

private theorem factor_read (i z : PTm n) :
    inst2 factor i z = pw i (inst2 exponents i z) := by
  simp only [factor,inst2,pw,subst_ap2,Syn.subst_var,Matrix.cons_val_zero]

def primeProduct (d q X Y : PTm n) := ap2 (prodF factor) (succ Y) (args d q X Y)

theorem factor_at (d q X Y j : PTm n) :
    Γ ⊢[PRAAx] inst2 factor j (args d q X Y) ≐ pw j (multiplicity d q X Y j) := by
  rw [factor_read]
  exact congrAp2 powF (exponents_at d q X Y j) (.eqRefl j)

/-- One inequality between positive integers. -/
def productBound (d q X Y a m : PTm n) :=
  le (pw Y (X*Y)) (primeProduct d q X Y*pw X (X*Y)*pw two (allowance m Y a))

private theorem active (d q X Y j M L : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ Y)) (room : Γ ⊢[PRAAx] le (M*succ Y) L) :
    Γ ⊢[PRAAx] covered M L j (one*inst2 exponents j (args d q X Y)) := by
  have read := exponents_at (Γ := Γ) d q X Y j
  unfold covered
  ipra_enter [he] with [read,hj,room]
  have paid := le_congr (.eqRefl _) ((one_mul _).eqTrans read) he
  ipra_cases (isP_01 j) as [off,on] with [paid,hj,room]
  · ipra_rw [off] at paid
    exact lt_zero_absurd _ (le_congr (.eqRefl _) (by ipra_ring) paid)
  have lo := le_trans Common.one_le_two (prime_of_isP on).andE₁
  have upper := Common.le_of_lt_succ hj
  exact .andI lo (le_trans (mul_le_mul_left M (by ipra_le sl upper)) room)

theorem prime_log (d q X Y M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (room : Γ ⊢[PRAAx] le (M*succ Y) L) :
    let z := args d q X Y
    Γ ⊢[PRAAx] close M L (primeProduct d q X Y) (one*amount exponents M L (succ Y) z)
      (one*mass exponents (succ Y) z) := by
  intro z
  refine product factor exponents M L one (succ Y) z z hM ?_
  ipra_enter [hi] with [room]
  ipra_scope j sh Δ shifting [d,q,X,Y,M,L]
  have row := active d' q' X' Y' j M' L' hi room
  simp only [z,subst_args,factor_read]
  exact .andI (congrAp2 powF (one_mul _).eqSymm (.eqRefl j)) row

theorem paid_sum (d q X Y a m M L : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (xy : Γ ⊢[PRAAx] le X Y) (hy : Γ ⊢[PRAAx] le two Y)
    (ha : Γ ⊢[PRAAx] le (num 11) a) (rank : Γ ⊢[PRAAx] le (m*m) (num 4*X))
    (hp : Γ ⊢[PRAAx] le one (phi q))
    (mesh : Γ ⊢[PRAAx] le (num 128*(succ Y*succ Y)) M)
    (room : Γ ⊢[PRAAx] le (M*succ Y) L)
    (bound : Γ ⊢[PRAAx] productBound d q X Y a m) :
    let D := X*Y
    let F := fact L
    let S := amount exponents M L (succ Y) (args d q X Y)
    Γ ⊢[PRAAx] le (m*D*logNum M F Y+phi q*D*F)
      (m*(D*logNum M F X+S)+phi q*D*F*pw a (num 107)) := by
  intro D F S
  have hM := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 127))
    (Common.one_le_mul _ _ (Common.one_le_succ Y) (Common.one_le_succ Y))) mesh
  have raw := sum_of_powers X Y D (allowance m Y a) hM hx xy hy room
    (prime_log d q X Y M L hM room) bound
  exact pay X Y a m (phi q) M _ F _ _ S hx xy ha rank hp mesh (mass_le d q X Y hx)
    (le_congr (.eqRefl _) (by dsimp only [D,F,S]; ipra_ring) raw)

#print axioms factor_at
#print axioms prime_log
#print axioms paid_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity
