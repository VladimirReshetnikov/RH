import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-!
# First introductions of the primes in the correction mask

The prime-divisor bit in the original correction changes precisely
when the chain multiplies by that prime and the prime did not divide
the preceding level. The finite sum of those changes gives the
difference of the original mask bits at the two endpoint moduli.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeMask

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self' eq_of_dvd' pos_of_eq_mul)
open ChangedLevelPrimeChain (edge level level_step level_start level_end subst_edge subst_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (p A : PTm n) : PTm n := inst2 eB p A

/-- This bit is one only when the edge multiplier is prime (p) and
(p) does not yet divide the preceding level. -/
def firstPrimeBit (p A d : PTm n) : PTm n :=
  isP p*eqb p d*monus one (mask p A)

ipra_subst mask
ipra_subst firstPrimeBit [FactorVector.subst_isP,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem mask_congr (p : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] mask p A ≐ mask p B :=
  congrInst2 eB (.eqRefl p) e

private theorem mask_nonprime {p A : PTm n} (h : Γ ⊢[PRAAx] isP p ≐ zero) :
    Γ ⊢[PRAAx] mask p A ≐ zero := by
  unfold mask
  rw [inst2_e]
  exact mul_eq_zero_of_left h

private theorem mask_on {p A : PTm n} (h : Γ ⊢[PRAAx] isP p ≐ one) (hd : Γ ⊢[PRAAx] dvd p A) :
    Γ ⊢[PRAAx] mask p A ≐ one := by
  unfold mask
  rw [inst2_e]
  ipra_rw [h, eqb_of_eq hd, one_mul]

private theorem mask_off {p A : PTm n} (h : Γ ⊢[PRAAx] neg (dvd p A)) :
    Γ ⊢[PRAAx] mask p A ≐ zero := by
  unfold mask
  rw [inst2_e]
  exact mul_eq_zero_of_right (eqb_of_ne h)

private theorem nonmatching_edge {p d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] d ≐ one ⋎ prime d) (hne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] neg (dvd p d) := by
  ipra_rcases hd as h1 | hpd with [hp, hne]
  · exact .impI (.impE (not_dvd_one hp.andE₁.wk) (dvd_congr h1.wk Prf.hyp0))
  · exact .impI (.impE hne.wk (prime_eq_of_dvd hpd.wk hp.andE₁.wk Prf.hyp0))

/-- The exact correction mask grows by the first-introduction bit
when a prime (or the padding value one) multiplies the level. -/
theorem mask_multiply (p A d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ one ⋎ prime d) :
    Γ ⊢[PRAAx] mask p (A*d) ≐ mask p A+firstPrimeBit p A d := by
  ipra_rcases isP_01 p as hp0 | hP with [hd]
  · dsimp only [firstPrimeBit]
    ipra_rw [mask_nonprime (A := A*d) hp0, mask_nonprime (A := A) hp0, hp0, zero_mul, zero_mul, add_zero]
  · have hp := prime_of_isP hP
    have pp := Common.pos_of_two_le hp.andE₁
    ipra_rcases eq_or_ne (rem A p) zero as divA | ndA with [hd, hP, hp, pp]
    · dsimp only [firstPrimeBit]
      ipra_rw [mask_on hP (dvd_mul' pp d divA), mask_on hP divA, monus_self, mul_zero, add_zero]
    · ipra_rcases eq_or_ne p d as hpd | hne with [hd, hP, hp, pp, ndA]
      · have de := dvd_congr hpd (dvd_self' pp)
        have b := mask_on hP (dvd_congr (mul_comm d A) (dvd_mul' pp A de))
        dsimp only [firstPrimeBit]
        ipra_rw [b, mask_off ndA, hP, eqb_of_eq hpd, monus_zero, one_mul, one_mul, zero_add]
      · let Θ := neg (p ≐ d) :: neg (rem A p ≐ zero) :: (isP p ≐ one) :: Γ
        have off : Θ ⊢[PRAAx] neg (dvd p (A*d)) := by
          refine .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) ?_ ?_)
          · exact .impE ndA.wk.wk Prf.hyp0
          · exact .impE (nonmatching_edge hp hd hne).wk.wk Prf.hyp0
        dsimp only [firstPrimeBit]
        ipra_rw [mask_off off, mask_off ndA, eqb_of_ne hne, mul_zero, zero_mul, zero_add]

theorem mask_edge (p q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] mask p (level q m (succ i)) ≐
      mask p (level q m i)+firstPrimeBit p (level q m i) (edge m i) := by
  have step := level_step q m i hm
  exact (mask_congr p step.andE₂).eqTrans (mask_multiply p (level q m i) (edge m i) step.andE₁)

private def introductionBody : PTm 2 :=
  firstPrimeBit (sndT (sndT (var 1)))
    (level (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (edge (fstT (sndT (var 1))) (var 0))

/-- The multiplicity with which a prime is introduced through the
first (i) scheduled edges. -/
def introductions (p q m i : PTm n) : PTm n :=
  ap2 (sumF introductionBody) i (pairT q (pairT m p))

ipra_subst introductions

theorem introduction_at (p q m i : PTm n) :
    Γ ⊢[PRAAx] inst2 introductionBody i (pairT q (pairT m p)) ≐
      firstPrimeBit p (level q m i) (edge m i) := by
  have r := snd_pair (Γ := Γ) q (pairT m p)
  ipra_congr (firstPrimeBit (var 0) (level (var 1) (var 2) (var 3)) (edge (var 2) (var 3)) : PTm 4)
    with [r.sndE, fst_pair q (pairT m p), r.fstE, .eqRefl i] using
      [introductionBody,inst2,subst_firstPrimeBit,subst_level,subst_edge]

theorem introductions_succ (p q m i : PTm n) :
    Γ ⊢[PRAAx] introductions p q m (succ i) ≐
      introductions p q m i+firstPrimeBit p (level q m i) (edge m i) :=
  (sum_succ' introductionBody i (pairT q (pairT m p))).eqTrans
    (congrAdd (.eqRefl _) (introduction_at p q m i))

private def countLaw (p q m i : PTm n) : Fm PTm n :=
  (mask p q+introductions p q m i ≐ mask p (level q m i))

ipra_subst countLaw

theorem mask_count (p q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] mask p q+introductions p q m i ≐ mask p (level q m i) := by
  change Γ ⊢[PRAAx] countLaw p q m i
  ipra_qfind_upto i with (countLaw (Syn.shift p) (Syn.shift q) (Syn.shift m) (var 0))
    (by simp [countLaw, Fm.QF]) [subst_countLaw]
  · dsimp only [countLaw, introductions]
    ipra_rw [sum_zero introductionBody (pairT q (pairT m p)), add_zero, level_start q m hm]
  · ipra_step [prev, hi] with [hm' := hm]
      using [subst_countLaw, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    dsimp only [countLaw] at prev ⊢
    ipra_rw [introductions_succ (Syn.shift p) (Syn.shift q) (Syn.shift m) (var 0),
      mask_edge (Syn.shift p) (Syn.shift q) (Syn.shift m) (var 0) hm']
    dsimp only [Syn.shift]
    ipra_rw [← prev]
    ipra_ring

/-- The quotient chain introduces each prime exactly as many times as
its correction mask changes between the source and target moduli. -/
theorem introduction_count (p q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] introductions p q m m ≐ monus (mask p (q*m)) (mask p q) := by
  ipra_rw [← mask_congr p (level_end q m hm), ← mask_count p q m m hm, add_monus']

theorem introduction_count_at_quotient (p q Q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q) :
    let m := quo Q q
    Γ ⊢[PRAAx] introductions p q m m ≐ monus (inst2 eB p Q) (inst2 eB p q) := by
  let m := quo Q q
  have e := eq_of_dvd' hq hd
  have hm := Common.one_le_of_pos (pos_of_eq_mul hQ e)
  exact (introduction_count p q m hm).eqTrans (congrMonus (mask_congr p e.eqSymm) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeMask
