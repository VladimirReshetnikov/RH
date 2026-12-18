import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselChainSection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselFactorization
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport

/-! # The retained group preserves the pure subgroup and its phase

Split g as the lift t of the middle block times a pure rank u.
Conjugation by t fixes the pairing with the chain, while conjugation
by u preserves the additive phase by cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension)
open SpreadSingular (field product_congr slice_lt left_identity pair_lt)
open ModularArithmetic (rem_add_cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j g t u : PTm n}

theorem transport_pure (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (tr : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g j ≐ Tuple.move false q (dimension r k) f i g)
    (b : Γ ⊢[PRAAx] pure q r k f i) : Γ ⊢[PRAAx] pure q r k f j := by
  have hq := e.andE₁
  have v := accepted_of_pure hq hi b
  have m := (middle_mul hq hk v a).eqTrans ((product_congr _ _ _ (middle_of_pure hq hk b)
    (.eqRefl _)).eqTrans (left_identity _ _ _ _ hq hk (slice_lt _ _ _ _ hq hk)))
  have z := relative_pure e hk a (accepted_move false hq v a) m.eqSymm
  ipra_rw [← tr,Tuple.undo_move false hq a.andE₁ hj] at z using [subst_pure,Tuple.subst_move]
  exact z

theorem pure_transport_phase (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (tr : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g j ≐ Tuple.move false q (dimension r k) f i g)
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f i)
    (c : Γ ⊢[PRAAx] pure q r k f j) :
    Γ ⊢[PRAAx] rankPhase q r k f j ≐ rankPhase q r k f i := by
  have e : Γ ⊢[PRAAx] rankPhase q r k f (Tuple.move false q (dimension r k) f g j) ≐
      rankPhase q r k f (Tuple.move false q (dimension r k) f i g) := by
    ipra_rw [tr] using [subst_rankPhase]
  have eq := (phase_mul hq hg hj a c).eqTrans
    (congrAp2 remF (add_comm _ _) (.eqRefl _))
  exact rem_add_cancel_right (Common.pos_of_two_le hq)
    (lt_congr (phase_pair hq hj c).eqSymm (.eqRefl _) (pair_lt _ _ _ _ _ hq))
    (lt_congr (phase_pair hq hi b).eqSymm (.eqRefl _) (pair_lt _ _ _ _ _ hq))
    (eq.eqSymm.eqTrans (e.eqTrans (phase_mul hq hi hg b a)))

private theorem peel (hq : Γ ⊢[PRAAx] le two q)
    (ht : Γ ⊢[PRAAx] lt t (Tuple.total q (dimension r k) f))
    (hu : Γ ⊢[PRAAx] lt u (Tuple.total q (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (decomp : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f t u ≐ g)
    (tr : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g j ≐ Tuple.move false q (dimension r k) f i g) :
    let mul := Tuple.move false q (dimension r k) f
    let x := Tuple.move true q (dimension r k) f t (mul i t)
    Γ ⊢[PRAAx] mul u j ≐ mul x u := by
  dsimp only
  apply Tuple.move_cancel hq ht (Tuple.move_lt false hq hu hj)
    (Tuple.move_lt false hq (Tuple.move_lt true hq ht (Tuple.move_lt false hq hi ht)) hu)
  refine (Tuple.move_assoc hq ht hu hj).eqSymm.eqTrans (Prf.eqTrans ?_ (Tuple.move_assoc hq ht
    (Tuple.move_lt true hq ht (Tuple.move_lt false hq hi ht)) hu))
  have back : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f t
      (Tuple.move true q (dimension r k) f t (Tuple.move false q (dimension r k) f i t)) ≐
      Tuple.move false q (dimension r k) f i t := Tuple.undo_move true hq ht (Tuple.move_lt false hq hi ht)
  refine (Tuple.move_congr false q _ f decomp (.eqRefl j)).eqTrans (tr.eqTrans (Prf.eqSymm ?_))
  exact (Tuple.move_congr false q _ f back (.eqRefl u)).eqTrans ((Tuple.move_assoc hq hi ht hu).eqTrans
    (Tuple.move_congr false q _ f (.eqRefl i) decomp))

theorem transport_phase (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (tr : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g j ≐ Tuple.move false q (dimension r k) f i g)
    (b : Γ ⊢[PRAAx] pure q r k f i) :
    Γ ⊢[PRAAx] rankPhase q r k f j ≐ rankPhase q r k f i := by
  have hq := e.andE₁
  have parts := decompose e hk a
  let t := liftRank q r k f (middleRank q r k f g)
  let m := Tuple.move false q (dimension r k) f i t
  let x := Tuple.move true q (dimension r k) f t m
  have at₀ := lift_accepted r hq hk parts.andE₁
  have ht := at₀.andE₁
  have hu := pureIndex_spec e parts.andE₂.andE₁
  have hm := Tuple.move_lt false hq hi ht
  have hx := Tuple.move_lt true hq ht hm
  have back : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f t x ≐ m := Tuple.undo_move true hq ht hm
  have pure := transport_pure e hk at₀ hi hx back b
  have lower := peel hq ht hu.andE₁ hi hj parts.andE₂.andE₂ tr
  exact (pure_transport_phase hq hu.andE₁ hx hj lower hu.andE₂.andE₁ pure (transport_pure e hk a hi hj tr b)).eqTrans
    (phase_section hq hk parts.andE₁ hx hi pure b back)

#print axioms transport_pure
#print axioms transport_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
