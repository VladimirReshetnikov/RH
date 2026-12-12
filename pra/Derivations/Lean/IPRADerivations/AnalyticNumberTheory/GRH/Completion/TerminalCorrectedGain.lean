import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain

/-! Repeat the original prime gains and debit a separate signed
correction at each prime. The correction pays for the index,
auxiliary denominators and the change of volume. Its sign is
unrestricted. The same rows determine the finite place tests
and the logarithmic sum. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalPrimeProductHeight (signedCap signedBounds)
open RationalPrimeValuation (value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainCopies (copies repeated)
open TerminalGainFold (weighted)
open TerminalGainTable (table initial padding subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def net (a E : ZB) (c : PTm 1) := copies a c + -E

def tests (a E : ZB) (c : PTm 1) (q S m N C x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    ((lt (var 0) (Syn.shift N) ⟶
      zle (-(ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))
        (ZT.ofNat (Syn.shift m)*(E.val (var 0) (Syn.shift x)-
          ZT.ofNat (scalarAt c (Syn.shift x))*a.val (var 0) (Syn.shift x)))) ⋏
     (le (Syn.shift N) (var 0) ⟶
      zle (ZT.ofNat zero) (value (var 0) (Syn.shift q)))))

private theorem at_row (a E : ZB) (c : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((net a E c).val p x)
      (ZT.ofNat (scalarAt c x)*a.val p x-E.val p x) := by
  apply ZT.derive
  change ZT.toZ Γ ⟨inst2 (addBody (a.pos*scalarAt c (var 1)) E.neg) p x,
    inst2 (addBody (a.neg*scalarAt c (var 1)) E.pos) p x⟩ = _
  rw [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,inst2_addBody,inst2_addBody,inst2_mul,inst2_mul]
  have read : inst2 (scalarAt c (var 1)) p x = scalarAt c x := by
    simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  simp only [read,ZB.val,ZT.toZ,Q.mk_mul,Q.mk_add,map_mul,map_add]
  ring

theorem aggregate (a E : ZB) (c : PTm 1) (w : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (net a E c) w).sum N x)
      (ZT.ofNat (scalarAt c x)*(weighted a w).sum N x-(weighted E w).sum N x) := by
  let t := weighted (copies a c) w + -weighted E w
  apply ZT.derive
  rw [ZT.toZ_sub,← ZT.toZ_eq (repeated a w c N x)]
  suffices ZT.toZ Γ ((weighted (net a E c) w).sum N x) = ZT.toZ Γ (t.sum N x) by
    rw [this]
    unfold t
    rw [ZB.toZ_sum_add,ZB.toZ_sum_neg,sub_eq_add_neg]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  ipra_scope p sh Δ
  apply ZT.derive
  let d := copies a c
  let y := Syn.shift x
  change ZT.toZ Δ ⟨inst2 (addBody d.pos E.neg*w) p y,inst2 (addBody d.neg E.pos*w) p y⟩ =
    ZT.toZ Δ ⟨inst2 (addBody (d.pos*w) (E.neg*w)) p y,inst2 (addBody (d.neg*w) (E.pos*w)) p y⟩
  simp only [ZT.toZ,inst2_mul,inst2_addBody,Q.mk_mul,Q.mk_add,map_mul,map_add]
  ring

theorem active (a E : ZB) (c : PTm 1) (p N C x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p N) (h : Γ ⊢[PRAAx] le N C) :
    Γ ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N C x) p)
      (E.val p x-ZT.ofNat (scalarAt c x)*a.val p x) := by
  have r := initial (net a E c) N C p x hi h
  apply ZT.derive
  rw [ZT.toZ_sub]
  have f := ZT.toZ_eq (at_row (Γ := Γ) a E c p x)
  rw [ZT.toZ_sub] at f
  simp only [ZT.toZ,ZB.val] at f ⊢
  rw [natEq r.andE₁,natEq r.andE₂]
  linear_combination -f

theorem signed (a E : ZB) (c : PTm 1) (q S m N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (h : Γ ⊢[PRAAx] tests a E c q S m N C x) :
    Γ ⊢[PRAAx] signedBounds (table (net a E c) N C x) C q S m := by
  unfold signedBounds
  ipra_enter [hi,hp] with [hN] using [subst_table]
  ipra_scope p sh Δ shifting [q,S,m,N,C,x]
  have test := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_cases (lt_or_le p N') as [early,late] with [hi,hN,test]
  · have eq := active a E c p N' C' x' early hN
    exact zle_congr rfl (by
      rw [ZT.toZ_mul,ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq eq).symm) (test.andE₁.impE early)
  · have eq := padding (net a E c) N' C' p x' hi late
    have pos := test.andE₂.impE late
    have zeroCap : (le N' p :: Δ) ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N' C' x') p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq eq.andE₁,natEq eq.andE₂]
      rfl
    have v : (le N' p :: Δ) ⊢[PRAAx] zle (-(ZT.ofNat S'*value p q')) (ZT.ofNat m'*ZT.ofNat zero) := by
      ipra_zle 𝔞 S'*zsl pos
    exact zle_congr rfl (by
      rw [ZT.toZ_mul,ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm) v

#print axioms aggregate
#print axioms signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain
