import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSliceFactors
import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftExceptional

/-! # Integral basis comparison for the moving order

At 2, 3, 5, 7 and 11 use the slice provided when the corresponding
cyclotomic factor enters the tower. At d use the quadratic factor
on the right of the first extension. Each smaller prime then acts
by a factor with good reduction at the prime being tested. -/

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 3500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt)
open OrdinaryMovingTrace (atLevel dimension moving_data)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient_spec)
open PrimeNumerals (p2 p3 p5 p7 p11)
open Primes (prime)
open RationalIntegralRepresentation (OrderProgram)
open RationalMetricGraph.TraceOrder (Tower HasSlice cyclotomic cyclotomic_num cyclotomic_good)
open RationalQuadratic (certificate certificate_valid)

namespace OrdinaryTraceExtension

theorem conductor_slices {n : ℕ} {Γ : List (Fm PTm n)} {c d : PTm n} (a b : PTm n)
    (hd : Γ ⊢[PRAAx] prime d) (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (big : Γ ⊢[PRAAx] lt (num 11) d) :
    let A := tables (certificate c d) a b
    HasSlice Γ A two ∧ HasSlice Γ A (num 3) ∧ HasSlice Γ A (num 5) ∧ HasSlice Γ A (num 7) ∧
      HasSlice Γ A (num 11) ∧ HasSlice Γ A d := by
  intro A
  let Q := certificate c d
  let U11 := (cyclotomic (num 11) (num 10) one).tensor Q
  let U7 := (cyclotomic (num 7) (num 6) one).tensor U11
  let U5 := (cyclotomic (num 5) (num 4) one).tensor U7
  have h23 := num_lt (Γ := Γ) (a := 2) (b := 3) (by decide)
  have h35 := num_lt (Γ := Γ) (a := 3) (b := 5) (by decide)
  have h57 := num_lt (Γ := Γ) (a := 5) (b := 7) (by decide)
  have h711 := num_lt (Γ := Γ) (a := 7) (b := 11) (by decide)
  -- Record a slice at the step where each odd prime first ramifies.
  have base : Tower Γ Q d := Tower.quadratic hd (certificate_valid disc)
  obtain ⟨t11,r11⟩ := base.adjoin_with_slice p11 big
    (num_le (a := 2) (b := 10) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  obtain ⟨t7,r7⟩ := t11.adjoin_with_slice p7 h711
    (num_le (a := 2) (b := 6) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  obtain ⟨t5,r5⟩ := t7.adjoin_with_slice p5 h57
    (num_le (a := 2) (b := 4) (by decide)) (.eqRefl _) (pw_zero _).eqSymm
  obtain ⟨t3,r3⟩ := t5.adjoin_with_slice (e := b) p3 h35 (le_refl two) (.eqRefl _) (.eqRefl _)
  have rd : HasSlice Γ U11 d := HasSlice.quadratic_right hd disc
    (cyclotomic_num 10 (by decide) (le_refl one))
    (cyclotomic_good _ hd (Common.not_dvd_of_lt (le_trans Common.one_le_two p11.andE₁) big))
  -- Share the remaining extensions among all slices already obtained.
  have add2 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt two p)
      (r : HasSlice Γ (oddPart Q b) p) : HasSlice Γ A p :=
    r.adjoin_binary a hp gt
  have add3 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt (num 3) p)
      (r : HasSlice Γ U5 p) : HasSlice Γ A p :=
    add2 hp (Order.lt_trans h23 gt) (r.adjoin_smaller (e := b) two hp p3 gt (.eqRefl _) (.eqRefl _))
  have add5 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt (num 5) p)
      (r : HasSlice Γ U7 p) : HasSlice Γ A p :=
    add3 hp (Order.lt_trans h35 gt) (r.adjoin_smaller (num 4) hp p5 gt (.eqRefl _) (pw_zero _).eqSymm)
  have add7 {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (gt : Γ ⊢[PRAAx] lt (num 7) p)
      (r : HasSlice Γ U11 p) : HasSlice Γ A p :=
    add5 hp (Order.lt_trans h57 gt) (r.adjoin_smaller (num 6) hp p7 gt (.eqRefl _) (pw_zero _).eqSymm)
  exact ⟨t3.binary_slice a p2 h23, add2 p3 h23 r3, add3 p5 h35 r5, add5 p7 h57 r7, add7 p11 h711 r11,
    add7 hd (Order.lt_trans h711 big) rd⟩

#print axioms conductor_slices

end OrdinaryTraceExtension

namespace TerminalLiftLevel

variable {Γ : List (Fm PTm 1)} {d : PTm 1}

theorem moving_exceptional (X : PTm 1) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] exceptionalTests d X := by
  have h := coefficient_spec res
  obtain ⟨r2,r3,r5,r7,r11,rd⟩ := OrdinaryTraceExtension.conductor_slices
    (binaryIndex X) (ternaryIndex X) hd h.andE₁ h.andE₂.andE₂.andE₂
  have same {p : PTm 1} (hp : Γ ⊢[PRAAx] prime p) (r : HasSlice Γ (atLevel d X) p) :
      Γ ⊢[PRAAx] (movingOrder d X).sameAt p := by
    obtain ⟨_,_,args⟩ := r.radical_at_rank hp (dimension d X)
    exact OrderProgram.same_of_radical (s := movingOrder d X) (moving_data X hd res) hp
      args.andE₁ args.andE₂.andE₁ args.andE₂.andE₂
  exact ipra_and [same p2 r2,same p3 r3,same p5 r5,same p7 r7,same p11 r11,same hd rd]

theorem moving_integral (X : PTm 1) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] (movingOrder d X).sameIntegral :=
  moving_integral_of_exceptional X hd res (moving_exceptional X hd res)

theorem moving_integral_closed (d X : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (prime d ⟶ rem d (num 18480) ≐ num 9239 ⟶ (movingOrder d X).sameIntegral) := by
  refine closeUniv 1 ?_
  ipra_enter [hd,res]
  exact moving_integral X hd res

#print axioms moving_exceptional
#print axioms moving_integral
#print axioms moving_integral_closed

end TerminalLiftLevel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
