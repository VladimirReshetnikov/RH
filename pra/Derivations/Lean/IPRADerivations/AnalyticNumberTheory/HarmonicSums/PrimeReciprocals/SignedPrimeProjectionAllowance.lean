import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerMixed
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionMaximum

/-! # Local determinant bounds for a family of projected rows

The source and operator can vary with the row and the prime. The
integer inputs A and B and the coefficient of the dyadic loss are
shared. The resulting bound pays for the least integer that clears
all of the projected rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open PrimePowerDyadic (mixed mixed_pos mixed_value mixed_small subst_mixed cap)
open Primes (prime)

variable {Γ : List (Fm PTm 1)} {P : Projection 2} {s : Scale}
  {m d g S N A B L k u c X Y Z : PTm 1} {a f C W : PTm 2}

def cappedOperators (P : Projection 2) (N A B L k u c : PTm 1) (C W : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let Q := P.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
    let h := cap (var 0) (Syn.shift A) (Syn.shift B) (Syn.shift L)
      (Syn.shift k) (Syn.shift u) (Syn.shift c)
    Q.setup (var 0) ⋏ Q.clearsAt (var 0) h C W)

theorem sources_of_capped (op : Γ ⊢[PRAAx] P.cappedOperators N A B L k u c C W) :
    Γ ⊢[PRAAx] P.sources N := by
  refine .allI (.impI (.impI ?_))
  exact ((op.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0).andE₁

theorem operators_of_capped (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (op : Γ ⊢[PRAAx] P.cappedOperators N A B L k u c C W) :
    Γ ⊢[PRAAx] P.operators N (mixed N A B L k u c) C W := by
  unfold operators
  ipra_enter [hn,hp] with [ha,hb] using [subst_mixed]
  have r := (op.allOpen.wk.wk.impE hn).impE hp
  exact .andI r.andE₁ (clears_of_limit r.andE₂ (mixed_value _ _ _ _ hp hn ha hb))

theorem minimum_of_capped (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (xa : Γ ⊢[PRAAx] le A (pw two X)) (yb : Γ ⊢[PRAAx] le B (pw two Y))
    (bits : Γ ⊢[PRAAx] le (L*X+k*(Y+two*u)) (k*Z))
    (op : indexed Γ m ⊢[PRAAx] P.cappedOperators s.index.N (atIndex A) (atIndex B)
      (atIndex L) (atIndex k) (atIndex u) (atIndex c) C W)
    (pair : indexed Γ m ⊢[PRAAx] pairedTests s.index P a f d g S) :
    Γ ⊢[PRAAx] le (P.minimum m s.N (var 0)) (pw two (c*Z)) ⋏
      P.tests m s.N (P.minimum m s.N (var 0)) := by
  have ai : indexed Γ m ⊢[PRAAx] le one (atIndex A) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m ha
  have bi : indexed Γ m ⊢[PRAAx] le one (atIndex B) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m hb
  have ops : indexed Γ m ⊢[PRAAx] P.operators s.index.N (atIndex (mixed s.N A B L k u c)) C W := by
    simp only [atIndex,scalarAt,subst_mixed]
    exact operators_of_capped ai bi op
  have pos := mixed_pos (Γ := Γ) s.N A B L k u c
  have div := P.minimum_dvd pos (tests_of_operators ops pair)
  have small := dvd_le' (Common.pos_of_one_le (P.minimum_pos _ _ _))
    div (Common.pos_of_one_le pos)
  exact .andI (le_trans small (mixed_small _ _ _ _ hk ha hb xa yb bits))
    (P.tests_of_sources (sources_of_capped op) pair)

#print axioms operators_of_capped
#print axioms minimum_of_capped

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
