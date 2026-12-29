import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMarkedTurns

/-! # Count reversal for a whole list of marked frames

Every ordered pair uses the same two-sided outside test and the
same global code bound. The test on a retained decoration gives
a reverse move and proves equality of the two frame degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


namespace MarkedList

open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMatrixAlgebra
open ArrowList (index)
open RationalBoundedArrowCode (width)

variable (s : MarkedList) {n : ℕ} {Γ : List (Fm PTm n)} {r i j x u k : PTm n}

def count := ArrowList.count s.rule.side

def frames (r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ s.frame (var 0) (Syn.shift x))

ipra_subst frames [Syn.shift_subst,Syn.subst_shift,subst_frame]

theorem frame_at (v : Γ ⊢[PRAAx] s.frames r x) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] s.frame i x := by
  ipra_elim v at i with [hi] using [frames,subst_frame]

theorem reversals (hp : Γ ⊢[PRAAx] prime (inst2 s.p zero x))
    (he : Γ ⊢[PRAAx] le (inst2 s.a zero x + inst2 s.a zero x) (inst2 s.e zero x))
    (v : Γ ⊢[PRAAx] s.frames r x) :
    Γ ⊢[PRAAx] decoratedReversal s.count index s.degree index
      (ArrowList.bound s.rule.side) s.rule.side r x x := by
  apply s.rule.reversals_of_turns
  dsimp only [ArrowRule.turns,ArrowRule.turnsRow,ArrowRule.turnsAt,ArrowRule.turnsFor]
  ipra_enter [hi,hj,hu,_hk] with [hp,he,v] using [Fermat.subst_prime,subst_frames,
    subst_inst2,subst_pairT,ArrowRule.subst_turn]
  exact s.turn hp he (s.frame_at v hi) (s.frame_at v hj) hu _

theorem positive (i : PTm n) (hp : Γ ⊢[PRAAx] prime (inst2 s.p zero x)) :
    Γ ⊢[PRAAx] le one (inst2 s.degree i x) := by
  ipra_rw [s.degree_at i x]
  exact frameDegree_positive _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)

theorem first (nz : Γ ⊢[PRAAx] neg (inst2 s.count j (inst2 index u (inst2 index i x)) ≐ zero)) :
    let k := ArrowList.first s.rule.side i j u x
    Γ ⊢[PRAAx] lt k (width (inst2 s.cap zero x)) ⋏ s.retained i j x u k := by
  have a := ArrowList.first_spec s.rule.side nz
  have test := s.rule.flat_at u (.eqRefl _) a.andE₁
  exact .andI (lt_congr (.eqRefl _) (s.width_at i j x) a.andE₁)
    (s.retain ((Common.congrSg test).eqSymm.eqTrans a.andE₂))

theorem same_degree (hp : Γ ⊢[PRAAx] prime (inst2 s.p zero x))
    (he : Γ ⊢[PRAAx] le (inst2 s.a zero x + inst2 s.a zero x) (inst2 s.e zero x))
    (f : Γ ⊢[PRAAx] s.frame i x) (g : Γ ⊢[PRAAx] s.frame j x)
    (nz : Γ ⊢[PRAAx] neg (inst2 s.count j (inst2 index u (inst2 index i x)) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 s.degree j x ≐ inst2 s.degree i x := by
  have h := (s.first nz).andE₂
  unfold retained localTest at h
  have edge := (markedBit_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).iffMp h.andE₁
  exact ipra_chain [s.degree_at j x, ← markedCode_degree hp he f g edge, ← s.degree_at i x]

#print axioms frame_at
#print axioms reversals
#print axioms positive
#print axioms first
#print axioms same_degree

end MarkedList

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
