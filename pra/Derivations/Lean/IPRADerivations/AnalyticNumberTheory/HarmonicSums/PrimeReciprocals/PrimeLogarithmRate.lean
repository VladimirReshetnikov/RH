import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmTable
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.SumTactics

/-! # Price a signed product from the prime rows on its support

Apply the harmonic bound separately to `log p` and `log (1/p)`. The
main terms cancel with their signs, and the error is at most the
unsigned exponent mass divided by the mesh. Rows outside the support
require no harmonic comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open Harmonic (S hB)
open PrimeRemainderHarmonicBound (logNum subst_logNum)
open Products (fact)
open RationalHarmonicInterval (numerator horizon)
open RationalLogarithmRate (under under_congr under_one under_harmonic harmonicCap power product
  under_product_sum)
open RationalPrimeProductHeight (finitePrice signedCap powerCaps subst_powerCaps capNumerator
  capDenominator subst_capNumerator subst_capDenominator)
open TerminalHarmonicProduct (amount mass body body_at)
open Valuation (isP isP_01 prime_of_isP)
open private numeratorBody denominatorBody cap_power_num cap_power_den from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

variable {n : ℕ} {Γ : List (Fm PTm n)} {T C M L m i : PTm n}

private def charge (M L m i u v : PTm n) : ZT n :=
  ⟨m*(M*(u*logNum M (fact L) i)+fact L*(u+v)),m*(M*(v*logNum M (fact L) i))⟩

private theorem at_power (m u v : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le one i) (hl : Γ ⊢[PRAAx] le (horizon i one M) L) :
    Γ ⊢[PRAAx] under (pw i (m*u)) (pw i (m*v)) (M*fact L) (charge M L m i u v) := by
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have rev : Γ ⊢[PRAAx] le (horizon one i M) L := le_congr (congrMul (.eqRefl _) (add_comm _ _)) (.eqRefl _) hl
  have pay := product hd (power (m*u) hd (under_harmonic hi (le_refl one) hm hl))
    (power (m*v) hd (under_harmonic (le_refl one) hi hm rev))
  refine under_congr hd ((congrMul (.eqRefl _) (pw_base_one _)).eqTrans (Common.mul_one_right _))
    ((congrMul (pw_base_one _) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _) ?_ pay
  have inc := SumReindex.sum_le_bound (Γ := Γ) (x := fact L) hB
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left M hi))
  have oneEq := congrAp2 (Γ := Γ) (sumF hB) (Common.mul_one_right M) (.eqRefl (fact L))
  apply ZT.derive
  simp only [harmonicCap,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [numerator,charge,ZT.toZ,logNum,S]
  ipra_simps
  rw [natEq oneEq, natEq (eq_add_of_le inc)]
  ipra_simps
  ring

private theorem rate_row (m : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] ready T M L i) :
    Γ ⊢[PRAAx] under (pw i (m*up T i)) (pw i (m*down T i)) (M*fact L)
      (charge M L m i (up T i) (down T i)) := by
  ipra_cases (zero_or_succ (up T i + down T i)) as [off,on] with [hm,h]
  · have hu := Common.add_eq_zero_left off
    have hv := Common.add_eq_zero_right off
    have hd := Common.one_le_mul _ _ hm (factorial_positive L)
    refine under_congr hd ((congrAp2 powF (mul_eq_zero_of_right hu) (.eqRefl i)).eqTrans (pw_zero i)).eqSymm
      ((congrAp2 powF (mul_eq_zero_of_right hv) (.eqRefl i)).eqTrans (pw_zero i)).eqSymm
      (.eqRefl _) ?_ (under_one _ hd)
    apply ZT.derive
    rw [ZT.toZ_ofNat]
    simp only [charge,ZT.toZ]
    ipra_simps
    rw [natEq hu,natEq hv]
    ipra_simps
    ring
  have e := Order.zero_lt_of_eq_succ on
  ipra_cases (isP_01 i) as [hz,hp] with [hm,h,e]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _)
      ((congrAdd (mul_eq_zero_of_left hz) (mul_eq_zero_of_left hz)).eqTrans (zero_add _)) e)
  have prime := prime_of_isP hp
  have eq (a : PTm n) := (congrMul hp (.eqRefl a)).eqTrans (one_mul _)
  exact at_power m _ _ hm (le_trans Common.one_le_two prime.andE₁)
    ((h.impE prime).impE (le_congr (.eqRefl _) (congrAdd (eq _) (eq _)) e))

private def component (b : Bool) (T M L m i : PTm n) :=
  let a := charge M L m i (up T i) (down T i)
  if b then a.pos else a.neg

private theorem subst_component {k : ℕ} (σ : Fin n → PTm k) (b : Bool) (T M L m i : PTm n) :
    Syn.subst σ (component b T M L m i) =
      component b (Syn.subst σ T) (Syn.subst σ M) (Syn.subst σ L) (Syn.subst σ m) (Syn.subst σ i) := by
  cases b <;> simp [component,charge,subst_logNum,subst_up,subst_down,fact]

private def program (b : Bool) : PTm 2 :=
  component b (fstT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
    (sndT (fstT (var 1))) (var 0)

private def rows : ZB := ⟨program true,program false⟩

private theorem program_at (b : Bool) (T M L m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (program b) i (pairT (pairT T m) (pairT M L)) ≐ component b T M L m i := by
  have x := fst_pair (Γ := Γ) (pairT T m) (pairT M L)
  have y := snd_pair (Γ := Γ) (pairT T m) (pairT M L)
  ipra_congr (component b (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [x.fstE,y.fstE,y.sndE,x.sndE,.eqRefl i] using [inst2,program,subst_component]

private theorem rows_sum (T C M L m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (rows.sum C (pairT (pairT T m) (pairT M L)))
      (ZT.ofNat m*(ZT.ofNat M*weight T C M L + ZT.ofNat (fact L*total T C))) := by
  have pos : Γ ⊢[PRAAx] ap2 (sumF (program true)) C (pairT (pairT T m) (pairT M L)) ≐
      m*(M*amount positive M L C T + fact L*total T C) := by
    unfold amount total mass
    ipra_sum_lin on C [hi] using [fact,subst_ap2]
    refine (program_at true _ _ _ _ _).eqTrans ?_
    ipra_rw [body_at positive _ _ _ _]
    simp only [component,charge,positive,negative,inst2,subst_up,subst_down,Syn.subst_var,
      Matrix.cons_val_one,Matrix.cons_val_zero,TerminalHarmonicRow.weight]
    exact .eqRefl _
  have neg : Γ ⊢[PRAAx] ap2 (sumF (program false)) C (pairT (pairT T m) (pairT M L)) ≐
      m*(M*amount negative M L C T) := by
    unfold amount
    ipra_sum_lin on C [hi] using [fact,subst_ap2]
    refine (program_at false _ _ _ _ _).eqTrans ?_
    ipra_rw [body_at negative _ _ _ _]
    simp only [component,charge,negative,inst2,subst_down,Syn.subst_var,
      Matrix.cons_val_one,Matrix.cons_val_zero,TerminalHarmonicRow.weight]
    exact .eqRefl _
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_sum]
  simp only [weight,ZT.toZ,rows,natEq pos,natEq neg]
  ipra_simps
  ring

theorem finite_price (m : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] support T C M L) :
    Γ ⊢[PRAAx] finitePrice T C m (M*fact L)
      (ZT.ofNat m*(ZT.ofNat M*weight T C M L + ZT.ofNat (fact L*total T C))) := by
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) (rows_sum _ _ _ _ _)
    (under_product_sum numeratorBody denominatorBody rows (powerCaps T C m) (powerCaps T C m)
      (pairT (pairT T m) (pairT M L)) C (M*fact L) hd ?_)
  ipra_enter [hi] with [hm,hd] using [numeratorBody,denominatorBody,inst2,subst_powerCaps,
    subst_capNumerator,subst_capDenominator,fact,subst_ap2]
  ipra_scope i sh Δ shifting [T,C,M,L,m]
  refine under_congr hd ?_ ?_ (.eqRefl _) (ZT.eq_of_parts
    (program_at true T' M' L' m' i).eqSymm (program_at false T' M' L' m' i).eqSymm)
    (rate_row m' hm (h.allOpen.wk.impE hi))
  · refine .eqSymm ((cap_power_num T' C' i m' hi).eqTrans ?_)
    exact congrAp2 powF (by unfold up; ipra_ring) (.eqRefl _)
  · refine .eqSymm ((cap_power_den T' C' i m' hi).eqTrans ?_)
    exact congrAp2 powF (by unfold down; ipra_ring) (.eqRefl _)

#print axioms finite_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog
