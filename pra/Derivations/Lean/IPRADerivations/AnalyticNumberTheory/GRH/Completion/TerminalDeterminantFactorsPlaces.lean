import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGain

/-! Merge the prime tests for a determinant with those for a height multiplier.
Only the determinant contributes the gain. Each rational pays its own signed row. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalPrimeValuation (nonzero subst_nonzero value value_multiply)
open TerminalCorrectedGain (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row_sum (R E : ZB) (p x : PTm n) :
    ZT.toZ Γ ((R+E).val p x) = ZT.toZ Γ (R.val p x + E.val p x) := by
  change ZT.toZ Γ ⟨inst2 (addBody R.pos E.pos) p x,inst2 (addBody R.neg E.neg) p x⟩ = _
  rw [ZT.toZ_add,inst2_addBody,inst2_addBody]
  simp only [ZT.toZ,ZB.val,Q.mk_add,map_add]
  ring

private theorem row_zero (p x : PTm n) : ZT.toZ Γ ((0 : ZB).val p x) = 0 := by
  rw [ZB.toZ_val]
  exact sub_self _

private theorem join_at (a R E : ZB) (p q z S m c x : PTm n)
    (v : Γ ⊢[PRAAx] ZT.eq (value p (multiply q z)) (value p q+value p z))
    (left : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p q))
      (ZT.ofNat m*(R.val p x-ZT.ofNat c*a.val p x)))
    (right : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p z))
      (ZT.ofNat m*(E.val p x-ZT.ofNat c*(0 : ZB).val p x))) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiply q z)))
      (ZT.ofNat m*((R+E).val p x-ZT.ofNat c*a.val p x)) := by
  refine zle_of_comb (zsl left+zsl right) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_eq v,row_sum,row_zero,ZT.toZ_add]
  ipra_close

private theorem join_outside (p q z : PTm n)
    (v : Γ ⊢[PRAAx] ZT.eq (value p (multiply q z)) (value p q+value p z))
    (left : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p q))
    (right : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p z)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply q z)) := by
  refine zle_of_comb (zsl left+zsl right) ?_ (by znn)
  simp only [zsl_def,ZT.toZ_eq v,ZT.toZ_add]
  ipra_close

theorem tests_of_factors (a R E : ZB) (c : PTm 1) (q z S m N C x : PTm n)
    (hq : Γ ⊢[PRAAx] nonzero q) (hz : Γ ⊢[PRAAx] nonzero z)
    (gram : Γ ⊢[PRAAx] tests a R c q S m N C x)
    (volume : Γ ⊢[PRAAx] tests 0 E c z S m N C x) :
    Γ ⊢[PRAAx] tests a (R+E) c (multiply q z) S m N C x := by
  unfold tests
  ipra_enter [hi,hp] with [hq,hz] using [subst_nonzero,subst_multiply]
  have f := value_multiply _ _ _ hp hq hz
  have l := (gram.allOpen.wk2.impE hi).impE hp
  have r := (volume.allOpen.wk2.impE hi).impE hp
  refine .andI (.impI (join_at a R E _ _ _ _ _ _ _ f.andE₂.wk
    (l.andE₁.wk.impE Prf.hyp0) (r.andE₁.wk.impE Prf.hyp0))) (.impI ?_)
  exact join_outside _ _ _ f.andE₂.wk (l.andE₂.wk.impE Prf.hyp0) (r.andE₂.wk.impE Prf.hyp0)

#print axioms tests_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
