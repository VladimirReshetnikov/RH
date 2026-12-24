import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonShiftedPairing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedTranslationComposition

/-! # The two point masses under repeated translation

Encode the scaled test at each residue as one signed body. Composing
two translations multiplies their indices modulo N. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open SignedUnitPermutation (params subst_params pull pull_comp pull_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def tests (y : ZB) : ZB := ZB.bundle (k := 3)
  (ZT.ofNat (var 4) * test (pull y) (var 1) (var 2) (params (var 1) (var 0) (var 3)))

def testData (N e z d : PTm n) := pairT N (params e z d)
ipra_subst testData [subst_pairT,subst_params]

theorem tests_at (y : ZB) (N e z d r : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((tests y).val r (testData N e z d))
      (ZT.ofNat d * test (pull y) N e (params N r z)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 3)
    (ZT.ofNat (var 4) * test (pull y) (var 1) (var 2) (params (var 1) (var 0) (var 3)))
    r ![N,e,z,d]
  rw [ZT.subst_mul,ZT.subst_ofNat,subst_test,subst_params] at h
  exact h

theorem tests_one (y : ZB) (e z d : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq ((tests y).val one (testData N e z d)) (ZT.ofNat d * test y N e z) := by
  have hm := Common.monus_succ_lt N zero (le_trans Common.one_le_two hn)
  ipra_zlc [test] tests_at (Γ := Γ) y N e z d one + 𝔞 d *
    (pull_one y z hn hn - ZT.toZ Γ (sign e) * pull_one y z hn hm)

theorem tests_next (y : ZB) (e z d p r : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq ((tests y).val (rem (p*r) N) (testData N e z d))
      (ZT.ofNat d * test (pull (pull y)) N e (params N p (params N r z))) := by
  ipra_zlc [test] tests_at (Γ := Γ) y N e z d (rem (p*r) N) - 𝔞 d *
    (pull_comp y z r p one hn - ZT.toZ Γ (sign e) * pull_comp y z r p (monus N one) hn)

#print axioms subst_testData
#print axioms tests_at
#print axioms tests_one
#print axioms tests_next

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
