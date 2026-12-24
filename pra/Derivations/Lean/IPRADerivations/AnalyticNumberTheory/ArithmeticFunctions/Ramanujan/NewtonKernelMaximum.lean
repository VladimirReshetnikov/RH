import IPRADerivations.Analysis.Optimization.RationalSquareMaximum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelCriterion

/-! # A unit attaining the largest squared coefficient in a Newton test

A maximum at any nonunit forces all weights to vanish. Otherwise
one can translate the test by the maximizing unit. Its two special
indices then read the maximum coefficient and its signed reflection. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalSquareMaximum (argmax in_range positive_or_zero all_zero)
open NewtonWeightedKernel (supported_at subst_kernel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e x t : PTm n} {f : PTm 2}

theorem test_guard (h : Γ ⊢[PRAAx] tests f N e x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ wellFormed (inst2 f (var 0) (Syn.shift x))) := by
  ipra_enter [hi]
  exact (h.andE₂.allOpen.wk.impE hi).andE₁

theorem maximum_unit (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] tests f N e x) :
    let t := argmax f N x
    let X := inst2 f t x
    Γ ⊢[PRAAx] (lt t N ⋏ (gcd t N ≐ one) ⋏ positive (multiply X X)) ⋎ trivialWeights f N x := by
  intro t X
  have guard := test_guard h
  have hi := in_range f x hn
  ipra_cases eq_or_ne (gcd t N) one as [unit,off] with [hi,h,guard]
  · ipra_rcases positive_or_zero f x guard as hp | hz with [hi,unit]
    · exact .orI₁ (.andI hi (.andI unit hp.andE₂))
    · exact .orI₂ hz
  · exact .orI₂ (all_zero f x guard (supported_at h.andE₁ hi off))

theorem translated_one (f : PTm 2) (x : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] inst2 f (rem (t*one) N) x ≐ inst2 f t x := by
  have hp := Common.pos_of_one_le (le_trans (Common.one_le_succ t) ht)
  exact congrInst2 f ((congrAp2 remF (Common.mul_one_right t) (.eqRefl N)).eqTrans
    (Division.div_mod_of_lt hp ht).andE₂) (.eqRefl _)

theorem translated_reflection (hn : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] lt t N)
    (ut : Γ ⊢[PRAAx] gcd t N ≐ one) (h : Γ ⊢[PRAAx] tests f N e x) :
    Γ ⊢[PRAAx] inst2 f (rem (t*monus N one) N) x ≐
      multiply (integerCode (sign (succ e))) (inst2 f t x) := by
  have r := (congrAp2 remF (one_mul t) (.eqRefl N)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le hn) ht).andE₂
  have u : Γ ⊢[PRAAx] gcd one N ≐ one := Gcd.coprime_symm (DiophantineNumberTheory.Coprime.coprime_one N)
  have idx := ipra_chain [congrAp2 remF (mul_comm t (monus N one)) (.eqRefl N),
    UnitReflection.product hn (s := one) hn u ut, congrMonus (.eqRefl N) r]
  refine (congrInst2 f idx (.eqRefl x)).eqTrans ?_
  have testsAt := h.andE₂
  have spec : Γ ⊢[PRAAx] wellFormed (inst2 f t x) ⋏
      (NewtonWeightedKernel.kernel f N e t x ≐ RationalGaussianEmbedding.scalarZero) ⋏
      ((gcd t N ≐ one) ⟶ inst2 f (monus N t) x ≐
        multiply (integerCode (sign (succ e))) (inst2 f t x)) := by
    ipra_elim testsAt at t with [ht] using [subst_wellFormed,subst_kernel,subst_scalarZero,
      ↓Gcd.subst_gcd,subst_inst2,subst_multiply,subst_integerCode,subst_sign]
  exact spec.andE₂.andE₂.impE ut

#print axioms test_guard
#print axioms maximum_unit
#print axioms translated_one
#print axioms translated_reflection

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
