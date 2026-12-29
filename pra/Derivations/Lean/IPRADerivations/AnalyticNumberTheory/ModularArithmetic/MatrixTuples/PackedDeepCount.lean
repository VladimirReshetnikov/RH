import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepSelection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCount
import IPRADerivations.Core.SumLemmas

/-! # Record multiplicities depend only on the deep matrix code

Every successful piece test supplies its own frame. In that frame
a deep congruence transfers the scaled integrality test and the code,
so it preserves every record even before checking table coverage. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect subst_integralRect)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (bits_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m K H L x i w : PTm n}

theorem deepCode.splitBit_transfer (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H)
    (on : Γ ⊢[PRAAx] splitBit F G B p a m L x K i w ≐ one) :
    Γ ⊢[PRAAx] splitBit F G B p a m L x H i w ≐ one := by
  ipra_obtain ⟨pass,unit⟩ := (splitBit_iff F G B p a m L x K i w).iffMp on
  ipra_obtain ⟨mark,scaled,hit,key⟩ := pass
  have e := deepCode.scaled_at hp ik ih eq hit
  let j := pieceCode p a m (fstT w) K
  have sel := (cellSelection_iff p a m (fstT w) j K).iffMpr (.andI scaled (.eqRefl j))
  ipra_obtain ⟨scaled',code⟩ := (cellSelection_iff p a m (fstT w) j H).iffMp
    (cellSelection.transfer hp e sel)
  refine (splitBit_iff F G B p a m L x H i w).iffMpr ?_
  dsimp only [splitPass]
  ipra_rw [code] using [subst_pieceBit,subst_liftedSignature,subst_frameTest]
  exact .andI (ipra_and [mark,scaled',hit,key]) unit

theorem deepCode.splitBit_eq (F G B : PTm 2) (L x i w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H) :
    Γ ⊢[PRAAx] splitBit F G B p a m L x K i w ≐ splitBit F G B p a m L x H i w :=
  bits_equal _ _ (splitBit_cases F G B p a m L x K i w) (splitBit_cases F G B p a m L x H i w)
    (.andI (.impI (deepCode.splitBit_transfer hp.wk ik.wk ih.wk eq.wk .hyp0))
      (.impI (deepCode.splitBit_transfer hp.wk ih.wk ik.wk eq.eqSymm.wk .hyp0)))

theorem deepCode.splitCount_eq (F G B : PTm 2) (L x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ splitCount F G B p a m L x H := by
  unfold splitCount
  apply sum_congr_bounded
  ipra_enter [_hv] with [hp,ik,ih,eq] using [Fermat.subst_prime,subst_integralRect,subst_deepCode,
    subst_pieceLimit,subst_inst2,subst_indicatorArgs]
  ipra_scope v _ _ shifting [p,a,m,L,x,K,H]
  exact ipra_chain [splitIndicator_at F G B p' a' m' L' x' K' v,
    deepCode.splitBit_eq F G B L' x' _ _ hp ik ih eq,
    ← splitIndicator_at F G B p' a' m' L' x' H' v]

#print axioms deepCode.splitBit_transfer
#print axioms deepCode.splitBit_eq
#print axioms deepCode.splitCount_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
