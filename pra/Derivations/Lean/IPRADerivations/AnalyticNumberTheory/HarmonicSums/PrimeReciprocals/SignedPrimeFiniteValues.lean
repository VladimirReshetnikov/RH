import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDominance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! # Finite heights from prime-wise bounds

A rational program has no archimedean charge in this family. A common
bound on its negative valuations suffices, independently of the operator
or arithmetic calculation used to obtain the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)
open Primes (prime)
open PolynomialBisection (zle_congr zle_refl)
open RationalPrimeValuation (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Archimedean cost zero, finite cost the negative valuation of
`q(i,(p,x))` at the prime p. -/
def finiteValues (q : PTm 2) : Family :=
  let h := value (fstT (var 1)) q
  ⟨0,⟨h.neg,h.pos⟩,one⟩

theorem finiteValues_at (q : PTm 2) (i p x : PTm n) :
    let A := finiteValues q
    Γ ⊢[PRAAx] ZT.eq ((weighted A.finite A.weight).val i (pairT p x))
      (-(value p (inst2 q i (pairT p x)))) := by
  intro A
  have e : A.finite.val i (pairT p x) = -(value (fstT (pairT p x)) (inst2 q i (pairT p x))) := by
    change (-(value (fstT (var 1)) q)).subst ![i,pairT p x] = _
    simp only [ZT.subst_neg,subst_value,subst_fstT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst2]
  apply ZT.derive
  rw [weighted_value,e]
  have oneEq : inst2 A.weight i (pairT p x) = one := by simp [A,finiteValues,inst2]
  rw [oneEq,ZT.toZ_mul,ZT.toZ_ofNat]
  have read : Γ ⊢[PRAAx] ZT.eq (value (fstT (pairT p x)) (inst2 q i (pairT p x)))
      (value p (inst2 q i (pairT p x))) := by
    ipra_rw [fst_pair p x] using [ZT.subst_eq,subst_value]
    exact ZT.derive rfl
  simp only [ZT.toZ_neg,ZT.toZ_eq read,Q.mk_one,map_one,_root_.one_mul]

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L : PTm 1} {β : ZT 1} {P : ZB}

/-- The parameter common to a row and its prime has crossed two binders. -/
theorem scalarAt_two_shifts (u : PTm 1) : scalarAt u (var 2 : PTm 3) = Syn.shift (Syn.shift u) := by
  have h := congrArg Syn.shift (GRH.TerminalGainPrice.at_shift u)
  simp only [Syn.shift,subst_scalarAt,Syn.subst_var] at h
  exact h

/-- Carry a numerical lower bound past the row index and into the prime binder.
Use `wk2` to add the prime range and primality assumptions. -/
theorem row_lower (m : PTm 1) (k : ℕ) {u : PTm 1} (h : Δ ⊢[PRAAx] le (num k) u) :
    (lt (var 0) (Syn.shift m) :: Δ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      le (num k) (scalarAt u (var 2)) := by
  rw [scalarAt_two_shifts]
  simpa only [Fm.shift,Syn.shift,subst_le,PTm.subst_num] using
    (h.shift.wk (ψ := lt (var 0) (Syn.shift m))).shift

/-- A common price for a purely finite family only needs bounds on the
negative valuations at the row and prime currently under consideration. -/
theorem finiteValues_each (q : PTm 2) (m : PTm 1) (hw : s.w = column M L)
    (price : Δ ⊢[PRAAx] bound s (ZT.ofNat zero) P β)
    (h : prime (var 0) :: lt (var 0) (Syn.shift (Syn.shift s.N)) ::
      (lt (var 0) (Syn.shift m) :: Δ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      zle (-value (var 0) (inst2 q (var 1) (pairT (var 0) (var 2)))) (P.val (var 0) (var 2))) :
    Δ ⊢[PRAAx] (finiteValues q).each s m β := by
  apply Family.each_of_bound _ hw price
  unfold Family.dominated Family.below
  ipra_enter [_hi]
  refine .andI ?_ ?_
  · have zero_at : (finiteValues q).arch.val (var 0 : PTm 2) (var 1) = ZT.ofNat zero := by
      change (⟨inst2 zero _ _,inst2 zero _ _⟩ : ZT 2) = _
      simp [inst2,ZT.ofNat]
    rw [zero_at]
    exact zle_refl _
  refine .allI (.impI (.impI ?_))
  exact zle_congr (ZT.toZ_eq (finiteValues_at q (var 1) (var 0) (var 2))).symm rfl h

#print axioms finiteValues_each

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
