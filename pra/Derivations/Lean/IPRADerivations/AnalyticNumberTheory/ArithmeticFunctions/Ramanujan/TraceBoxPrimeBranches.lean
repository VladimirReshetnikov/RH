import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitBranches
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitCoprime
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerConductor
import IPRADerivations.Core.GuardedEquivalence

/-! # Prime-by-prime tests for one trace slot

Only primes of the conductor need the two root evaluations. At all
other primes the different and the power search can both be dropped. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (rank split_coprime split_branches)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (complementZero subst_complementZero)
open GRH.CyclotomicExactDegree (cyclotomic_degree_phi)
open ModularArithmetic.PrimePowerCRT (primePart part_positive part_cases)
open Primes (prime)
open QuadraticRootLift (root)
open Totient (phi)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_conductor (f g : ZB) (T P Q D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd Q D ≐ one) (ht : Γ ⊢[PRAAx] dvd Q (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T Q x η.re η.im)
      (branchesAt f g P Q (root T l) x) := by
  let k := pred P
  ipra_rw [Common.pos_of_one_le hp,pred_succ (pred P)] using [Fm.iff,subst_mixedAt,subst_branchesAt]
  refine (split_branches f g k T Q D l x η hq hn hc ht).iffTrans (.iffAnd (.iffRefl _) ?_)
  unfold rank
  ipra_rw [cyclotomic_degree_phi _ (Common.one_le_succ k)] using [Fm.iff,subst_complementZero]
  exact .iffRefl _

theorem off_conductor (f g : ZB) (T P Q x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (hc : Γ ⊢[PRAAx] gcd P Q ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T Q x η.re η.im)
      (levelAt f g (phi P) T Q x η.re η.im) := by
  have h := (Gcd.congrGcd (Common.pos_of_one_le hp).eqSymm (.eqRefl Q)).eqTrans hc
  ipra_rw [← rank_phi P hp] using [Fm.iff,subst_levelAt]
  exact split_coprime f g (pred P) T Q x η hq h

def primeSlot (f g : ZB) (T P p K x : PTm n) (η : QT n) :=
  let Q := primePart p K
  (dvd p P ⟶ branchesAt f g P Q (root T (val p K)) x) ⋏
  (neg (dvd p P) ⟶ levelAt f g (phi P) T Q x η.re η.im)

theorem prime_slot (f g : ZB) (T P D l p K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T (primePart p K) x η.re η.im)
      (primeSlot f g T P p K x η) := by
  have hq := part_positive p K hr
  ipra_cases (part_cases p K T P D l hr hc ht) as [a,b] with [hp,hq,hn]
  · exact .iffCasesLeft a.andE₁
      (at_conductor f g T P _ D (val p K) x η hp hq hn a.andE₂.andE₁ a.andE₂.andE₂)
  · exact .iffCasesRight b.andE₁ (off_conductor f g T P _ x η hp hq b.andE₂)

#print axioms at_conductor
#print axioms off_conductor
#print axioms prime_slot

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
