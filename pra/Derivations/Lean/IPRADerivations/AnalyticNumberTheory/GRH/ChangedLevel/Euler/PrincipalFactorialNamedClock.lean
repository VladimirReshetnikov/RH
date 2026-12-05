import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalFactorialEulerAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalEulerRealFactorReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCorrectionCap

/-! Bound the principal Euler correction on the same prime mask and
the same root-weight clock as both named character corrections. At
ordinate zero the principal phase can be fixed before the final
precision of the named factors is chosen. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialNamedClock

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP isP_of_prime)
open ChangedLevelPrimeMask (mask)
open GaussianRationalLowerBounds (lower)
open GaussianEulerCorrection (correction)
open PrincipalFactorialEulerProduct (minimum phaseFloor target scheduled_lower)
open PrincipalPrimeFactorTable (table subst_table clocks)
open PrincipalEulerRealFactorReadback (dividing_entry fresh_entry)
open FactorialLevelEulerProduct (modulus)
open NonrealEulerCorrectionCap (commonWeightClock principalRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem active (d Q : PTm n) (h : Γ ⊢[PRAAx] mask d Q ≐ one) :
    Γ ⊢[PRAAx] prime d ⋏ dvd d Q := by
  have e : Γ ⊢[PRAAx] isP d*eqb (rem Q d) zero ≐ one := by simpa only [mask,inst2_e] using h
  have hp : Γ ⊢[PRAAx] isP d ≐ one := (isP_01 d).orE
    (succ_ne_zero' _ (e.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))) Prf.hyp0
  exact .andI (prime_of_isP hp) (Common.eq_of_eqb (((congrMul hp (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans e))

theorem rows (q m K p a b den : PTm n) (hn : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] principalRows q (q*m) (table q m K p a b zero zero den) K a b := by
  refine .allI (.impI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let d : PTm (n+1) := var 0
  let Q := s q*s m
  let Δ := (mask d Q ≐ one)::lt d (succ Q)::Γ.map Fm.shift
  have hp := (active d Q (Prf.hyp0 : Δ ⊢[PRAAx] _)).andE₁
  have hd := Order.le_of_lt_succ (Prf.hyp1 : Δ ⊢[PRAAx] lt d (succ Q))
  simp only [Syn.shift,ConciseIPRA.PTm.subst_succ,PTm.subst_mul,subst_table,ConciseIPRA.PTm.subst_zero]
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ' := (mask d (s q) ≐ one)::Δ
    have div := (active d (s q) (Prf.hyp0 : Δ' ⊢[PRAAx] _)).andE₂
    exact dividing_entry (s q) (s m) (s K) (s p) (s a) (s b) (s den) d hd.wk hp.wk div
  · let Δ' := (mask d (s q) ≐ zero)::Δ
    have fresh : Δ' ⊢[PRAAx] neg (dvd d (s q)) := by
      apply Prf.impI
      have on : dvd d (s q)::Δ' ⊢[PRAAx] mask d (s q) ≐ one := by
        unfold mask
        rw [inst2_e]
        exact (congrMul (isP_of_prime hp.wk.wk) (eqb_of_eq Prf.hyp0)).eqTrans (one_mul one)
      exact succ_ne_zero' _ (on.eqSymm.eqTrans Prf.hyp1)
    exact fresh_entry (s q) (s m) (s K) (s p) (s a) (s b) (s den) d
      (Order.shift_one_le hn).wk.wk.wk hd.wk hp.wk fresh

def clockFloor (q M b den : PTm n) : PTm n :=
  clocks (modulus q M) (PrincipalFactorialEulerProduct.length M b) (phaseFloor M b) (b+one) b zero zero den

theorem common_clock_later (P b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le P (commonWeightClock P b) := by
  let u := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost P
  have hu : Γ ⊢[PRAAx] le P u := le_add_right _ _
  have h : Γ ⊢[PRAAx] le u (u*b) := le_congr (Common.mul_one_right u) (.eqRefl _) (mul_le_mul_left u hb)
  exact le_trans hu (le_trans h (le_trans (le_succ_self _) (le_add_right _ _)))

/-- The principal table meets the product cap's row hypothesis and
has modulus at least 1/(24b), uniformly in every later named clock. -/
theorem named_lower (q M P b den : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (minimum b) M) (hP : Γ ⊢[PRAAx] le (clockFloor q M b den) P) :
    let Q := modulus q M
    let K := commonWeightClock P b
    let A := table q (fact M) K (phaseFloor M b) (b+one) b zero zero den
    Γ ⊢[PRAAx] principalRows q Q A K (b+one) b ⋏ lower (correction Q A) one (num 24*b) := by
  intro Q K A
  exact .andI (rows q (fact M) K (phaseFloor M b) (b+one) b den hn)
    (scheduled_lower q M K (phaseFloor M b) b zero zero den hq hb hn hM (le_refl _)
      (le_trans hP (common_clock_later P b hb)))

open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (qone)
open GaussianCoefficientNameBounds (unit unit_positive)
open GeneratedExponentTables (count)
open GeneratedCharacterSquare (squareSourceDigit squareIndex)
open PrincipalTaylorCommonRowError (rawHead)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerCorrectionCap (correction_cap rowStage row_stage_pays)

/-- Pay the common named clock and all local perturbations, after M has
paid the requested principal accuracy. -/
def jointFloor (r q M b den : PTm n) : PTm n :=
  let h := PrincipalFactorialEulerAccuracy.phase r M b
  let X := PrincipalFactorialEulerAccuracy.length r M b
  let s := rowStage q (fact M)
  clocks (modulus q M) X h (b+one) b zero zero den + (s+s+num 14)

/-- Both Euler premises on the real axis for the principal and the two
character factors. They hold at every sufficiently late common named
sample, and the principal prefix keeps the original center constant 6. -/
theorem joint_cap_and_unit (r q M P b d₀ den o j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd₀ : Γ ⊢[PRAAx] le one d₀) (hn : Γ ⊢[PRAAx] le one den)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hj : Γ ⊢[PRAAx] lt j q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o j))
    (hM : Γ ⊢[PRAAx] le (PrincipalFactorialEulerAccuracy.minimum r b) M)
    (hP : Γ ⊢[PRAAx] le (jointFloor r q M b d₀) P) :
    let m := fact M
    let Q := modulus q M
    let X := PrincipalFactorialEulerAccuracy.length r M b
    let h := PrincipalFactorialEulerAccuracy.phase r M b
    let K := commonWeightClock P b
    let u₀ := target q M K h (b+one) b zero zero d₀
    let u₁ := correction Q (ChangedLevelNamedFactorTable.table P q m o (b+one) b zero zero den)
    let u₂ := correction Q (ChangedLevelNamedFactorTable.table P q m (squareIndex q o) (b+one) b zero zero den)
    Γ ⊢[PRAAx] distanceBounded (qmul (rawHead X q K h (b+one) b zero zero d₀) u₀) qone (num 7) (unit r) ⋏
      bounded (eulerCombination u₀ u₁ u₂) (num 3) two := by
  intro m Q X h K u₀ u₁ u₂
  let s := rowStage q m
  let A := table q m K h (b+one) b zero zero d₀
  have hc : Γ ⊢[PRAAx] le (clocks Q X h (b+one) b zero zero d₀) K :=
    le_trans (le_trans (le_add_right _ _) hP) (common_clock_later P b hb)
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b (b+one) b :=
    .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by ipra_ring))
  have near := PrincipalFactorialEulerAccuracy.product_near r q M K h (b+one) b zero zero d₀ b
    hq hb hd₀ hb gap hM (le_refl _) hc
  have e : Γ ⊢[PRAAx] le (two*unit r) (num 7*unit r) :=
    mul_le_mul_right (unit r) (le_of_eq_add (d := num 5) (by ipra_ring))
  have budget : Γ ⊢[PRAAx] le (s+s+num 14) P := le_trans (le_add_left _ _) hP
  exact .andI (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive r) e near)
    (correction_cap q m o j P A (b+one) b den s (Common.pos_of_one_le hq) ho hj hw hn budget
      (rows q m K h (b+one) b d₀ hd₀) (row_stage_pays q m))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialNamedClock
