import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelMaximum
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # The two reflected weights of a translated Newton test

In odd degree the weights at 1 and −1 agree. In even degree the
second weight changes sign, cancelling the sign of the second
factor. The other factor may be any rational code. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BellPascalInversion (ev od)
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_succ)
open RationalAlgebra (multiply_congr multiply_associative negative_minus_multiply
  multiply_negative negative_congr negative_involution minusOne)
open RationalArithmetic (multiply multiply_guard negative)
open RationalDivision (multiply_one_left)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (integerCode integerCode_congr)
open RationalNormalForm (normalize_fixed_point)
open RationalSignedInteger (normalize_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N j t x : PTm n} {f : PTm 2}

theorem one_ne_monus (large : Γ ⊢[PRAAx] le (num 6) N) :
    Γ ⊢[PRAAx] neg (one ≐ monus N one) := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 5) large
  apply Common.ne_of_lt
  ipra_le sl large + 3 with -natEq (eq_add_of_le hn)

theorem weight_one (f : PTm 2) (x A : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] multiply (inst2 f (rem (t*one) N) x) A ≐ multiply (inst2 f t x) A :=
  multiply_congr (translated_one f x ht) (.eqRefl A)

private theorem sign_odd (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign (succ (one + two*j))) (ZT.ofNat one) := by
  have d : Γ ⊢[PRAAx] succ (one + two*j) ≐ two * succ j := by ipra_ring
  have o : Γ ⊢[PRAAx] od (succ (one + two*j)) ≐ zero :=
    (congrAp1 parF d).eqTrans (par_double _)
  have e : Γ ⊢[PRAAx] ev (succ (one + two*j)) ≐ one :=
    (congrMonus (.eqRefl one) o).eqTrans (monus_zero one)
  ipra_lc [sign] natEq e - natEq o

theorem weight_odd (A : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (ht : Γ ⊢[PRAAx] lt t N) (ut : Γ ⊢[PRAAx] gcd t N ≐ one)
    (h : Γ ⊢[PRAAx] tests f N (one + two*j) x) :
    Γ ⊢[PRAAx] multiply (inst2 f (rem (t*monus N one) N) x) A ≐
      multiply (inst2 f t x) A := by
  have s : Γ ⊢[PRAAx] integerCode (sign (succ (one + two*j))) ≐ scalarOne :=
    (integerCode_congr (sign_odd j)).eqTrans (normalize_one _).eqSymm
  exact ipra_chain [multiply_congr (translated_reflection hn ht ut h) (.eqRefl A),
    multiply_associative _ _ _, multiply_congr s (.eqRefl _),
    multiply_one_left _, normalize_fixed_point _ (multiply_guard _ _)]

theorem weight_even (A : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (ht : Γ ⊢[PRAAx] lt t N) (ut : Γ ⊢[PRAAx] gcd t N ≐ one)
    (h : Γ ⊢[PRAAx] tests f N (succ (one + two*j)) x) :
    Γ ⊢[PRAAx] multiply (inst2 f (rem (t*monus N one) N) x) (negative A) ≐
      multiply (inst2 f t x) A := by
  have e : Γ ⊢[PRAAx] ZT.eq (sign (succ (succ (one + two*j)))) (-ZT.ofNat one) := by
    ipra_lc ZT.toZ_eq (sign_succ (Γ := Γ) (succ (one + two*j))) -
      ZT.toZ_eq (sign_odd (Γ := Γ) j)
  have s : Γ ⊢[PRAAx] integerCode (sign (succ (succ (one + two*j)))) ≐ minusOne :=
    (integerCode_congr e).eqTrans (normalize_one _).eqSymm
  exact ipra_chain [multiply_congr (translated_reflection hn ht ut h) (.eqRefl (negative A)),
    multiply_associative _ _ _, multiply_congr s (.eqRefl _), ← negative_minus_multiply _,
    negative_congr (multiply_negative _ _), negative_involution _,
    normalize_fixed_point _ (multiply_guard _ _)]

#print axioms one_ne_monus
#print axioms weight_one
#print axioms weight_odd
#print axioms weight_even

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
