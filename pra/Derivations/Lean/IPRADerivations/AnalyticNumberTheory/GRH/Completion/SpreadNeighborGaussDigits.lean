import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussComplete
import IPRADerivations.Foundations.RadixUniqueness

/-! The group of translations of a complete residue box acts
digitwise. Multiplication by q−1 implements subtraction even when
the conductor is composite. The inverse uses only the bounded
digits of the input word. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def move (q s h i j : PTm n) := rem (digit q h j+s*digit q i j) q

def moveBody : PTm 2 :=
  let v := sndT (var 1)
  move (fstT (var 1)) (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0)

def vector (q d s h i : PTm n) :=
  packed moveBody d (pairT q (pairT s (pairT h i))) q

ipra_subst move [subst_digit]
ipra_subst vector [subst_packed]

theorem move_at (q s h i j : PTm n) :
    Γ ⊢[PRAAx] inst2 moveBody j (pairT q (pairT s (pairT h i))) ≐ move q s h i j := by
  ipra_eval [moveBody,subst_move]

private theorem digits (q d s h i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 moveBody (var 0) (Syn.shift (pairT q (pairT s (pairT h i))))) (Syn.shift q)) := by
  ipra_enter [_hj] with [hq]
  ipra_rw [move_at]
  exact (div_mod_at (Common.pos_of_two_le hq)).andE₂

theorem vector_lt (q d s h i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (vector q d s h i) (pw q d) :=
  packed_lt _ _ _ _ (digits q d s h i hq)

theorem vector_digit (q d s h i j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (vector q d s h i) j ≐ move q s h i j :=
  (packed_digit _ _ _ _ _ (digits q d s h i hq) hj).eqTrans (move_at _ _ _ _ _)

theorem plus_digit (q d h i j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (vector q d one h i) j ≐ rem (digit q h j+digit q i j) q :=
  (vector_digit _ _ _ _ _ _ hq hj).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) (one_mul _)) (.eqRefl _))

theorem undo_digit (q d h i j : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (vector q d (pred q) (vector q d one h i) i) j ≐ digit q h j := by
  have p := Common.pos_of_two_le hq
  have r := plus_digit q d h i j hq hj
  have e := (Euler.rem_small hq (show Γ ⊢[PRAAx] lt (digit q (vector q d one h i) j) q from
    (div_mod_at p).andE₂)).eqTrans r
  refine (vector_digit _ _ _ _ _ _ hq hj).eqTrans ((rem_add_congr p e (.eqRefl _)).eqTrans ?_)
  refine (congrAp2 remF ?_ (.eqRefl _)).eqTrans ((rem_add_mul' (q := digit q i j) p).eqTrans
    (Euler.rem_small hq (show Γ ⊢[PRAAx] lt (digit q h j) q from (div_mod_at p).andE₂)))
  ipra_rw [p,pred_succ] using [subst_digit]
  ipra_ring

theorem undo (q d h i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hh : Γ ⊢[PRAAx] lt h (pw q d)) :
    Γ ⊢[PRAAx] vector q d (pred q) (vector q d one h i) i ≐ h := by
  refine eq_of_digits q d _ _ (le_trans Common.one_le_two hq)
    (vector_lt _ _ _ _ _ hq) hh ?_
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      digit (Syn.shift q) (Syn.shift (vector q d (pred q) (vector q d one h i) i)) (var 0) ≐
        digit (Syn.shift q) (Syn.shift h) (var 0)) := by
    ipra_enter [hj] with [hq] using [subst_vector,subst_digit]
    exact undo_digit _ _ _ _ _ hq hj
  exact e.allOpen.wk.impE Prf.hyp0

#print axioms undo

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
