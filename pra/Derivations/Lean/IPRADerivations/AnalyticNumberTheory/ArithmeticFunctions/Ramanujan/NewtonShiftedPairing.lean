import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonParitySum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiEulerFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation

/-! # Pairing the shifted parity delta with a translated array

A common unit translation cancels in the first dot product.
The second term tests the translated array at the original two indices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open NewtonUnitMatrix (parityDelta subst_parityDelta sum_parity_delta)
open SignedUnitPermutation (params subst_params pull pull_at pull_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p : PTm n}

def deltaRows : ZB := ZB.bundle (k := 1) (parityDelta (var 1) (var 2) (var 0))
def shiftedRows : ZB := ZB.bundle (k := 2) (shiftedDelta (var 1) (var 3) (var 2) (var 0))

theorem delta_at (N e i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (deltaRows.val i (pairT N e)) (parityDelta N e i) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1) (parityDelta (var 1) (var 2) (var 0)) i ![N,e]
  rw [subst_parityDelta] at h
  exact h

theorem shifted_at (N e p i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (shiftedRows.val i (params N p e)) (shiftedDelta N e p i) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    (shiftedDelta (var 1) (var 3) (var 2) (var 0)) i ![N,p,e]
  rw [subst_shiftedDelta] at h
  exact h

def test (y : ZB) (N e z : PTm n) :=
  y.val one z - sign e * y.val (monus N one) z
ipra_subst test [ZB.subst_val,ZT.subst_sub,ZT.subst_mul,subst_sign]

theorem dot_delta (y : ZB) (e z : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot deltaRows y N (pairT N e) z) (test y N e z) := by
  refine sum_parity_delta (ZB.dotBody deltaRows y) y e (pairT (pairT N e) z) z hn (.allImpI ?_)
  rw [shift_pairT,shift_pairT]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB.dot_at _ _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (delta_at _ _ _),ZT.toZ_mul]

private theorem shifted_term (y : ZB) (N e p i z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * shiftedRows.val i (params N p e) * y.val i z)
      (ZT.ofNat one * (pull deltaRows).val i (params N p (pairT N e)) * y.val i z +
        -(ZT.ofNat (pw p e)) * deltaRows.val i (pairT N e) * y.val i z) := by
  ipra_zlc [shiftedDelta] ZT.toZ Γ (y.val i z) *
    (shifted_at (Γ := Γ) N e p i - pull_at (Γ := Γ) deltaRows N p (pairT N e) i -
      delta_at (Γ := Γ) N e (rem (p*i) N) + 𝔞 (pw p e) * delta_at (Γ := Γ) N e i)

theorem dot_shifted (y : ZB) (e z : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (up : Γ ⊢[PRAAx] gcd p N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZB.dot shiftedRows (pull y) N (params N p e) (params N p z))
      (test y N e z - ZT.ofNat (pw p e) * test (pull y) N e (params N p z)) := by
  have split := ZB.dot_linear (Γ := Γ) shiftedRows (pull deltaRows) deltaRows (pull y)
    N (params N p e) (params N p (pairT N e)) (pairT N e) (params N p z)
    (ZT.ofNat one) (ZT.ofNat one) (-(ZT.ofNat (pw p e))) (by
      ipra_enter [_hi] using [subst_params,subst_pairT,ZT.subst_ofNat,ZT.subst_neg,pw,subst_ap2]
      exact shifted_term (pull y) _ _ _ _ _)
  have common := pull_dot deltaRows y (pairT N e) z (le_trans Common.one_le_two hn) up
  ipra_zlc split + common + dot_delta y e z hn -
    𝔞 (pw p e) * dot_delta (pull y) e (params N p z) hn

#print axioms delta_at
#print axioms shifted_at
#print axioms subst_test
#print axioms dot_delta
#print axioms dot_shifted

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
