import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMarkedList
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowTurns

/-! # Reversal of every retained marked shear

A valid frame at each endpoint is enough. The code itself supplies
the congruences and the two marked tests. Swapping its coordinates
also exchanges the two factors of the outside test. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


namespace MarkedList

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedFormulas (and_zero_left clash)
open LeanProofs.IPRA.Signum (sg sg_zero)
open Primes (prime)
open RationalBoundedArrowCode (width subst_width swap subst_swap)
open RationalMatrixAlgebra

variable (s : MarkedList) {n : ℕ} {Γ : List (Fm PTm n)} {i j x u k r : PTm n}

def retained (i j x u k : PTm n) :=
  s.localTest i j x u k ≐ one ⋏ sg (s.screen i j x k) ≐ one

ipra_subst retained [subst_localTest,subst_screen,sg]

private theorem split {a b : PTm n} (bit : Γ ⊢[PRAAx] Bit a) (h : Γ ⊢[PRAAx] sg (a*b) ≐ one) :
    Γ ⊢[PRAAx] a ≐ one ⋏ sg b ≐ one := by
  refine .orE bit ?_ (.andI Prf.hyp0 ?_)
  · exact clash _ ((Common.congrSg (and_zero_left Prf.hyp0)).eqTrans sg_zero) h.wk
  · exact (Common.congrSg ((congrMul Prf.hyp0 (.eqRefl b)).eqTrans (one_mul b))).eqSymm.eqTrans h.wk

theorem retain (h : Γ ⊢[PRAAx] sg (inst3 s.rule.test u k (pairT i (pairT j x))) ≐ one) :
    Γ ⊢[PRAAx] s.retained i j x u k := by
  have eq := (Common.congrSg (s.test_at i j x u k)).eqSymm.eqTrans h
  exact split (markedBit_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) eq

theorem accept (h : Γ ⊢[PRAAx] s.retained i j x u k) :
    Γ ⊢[PRAAx] sg (inst3 s.rule.test u k (pairT i (pairT j x))) ≐ one := by
  unfold retained at h
  exact (Common.congrSg ((s.test_at i j x u k).eqTrans
    ((congrMul h.andE₁ (.eqRefl _)).eqTrans (one_mul _)))).eqTrans h.andE₂

theorem turn (hp : Γ ⊢[PRAAx] prime (inst2 s.p zero x))
    (he : Γ ⊢[PRAAx] le (inst2 s.a zero x + inst2 s.a zero x) (inst2 s.e zero x))
    (f : Γ ⊢[PRAAx] s.frame i x) (g : Γ ⊢[PRAAx] s.frame j x)
    (hu : Γ ⊢[PRAAx] lt u (inst2 s.degree i x)) (k : PTm n) :
    Γ ⊢[PRAAx] s.rule.turn i j x u k (inst2 s.degree j x)
      (inst2 s.rule.width zero (pairT j (pairT i x))) := by
  have hi : Γ ⊢[PRAAx] lt u (s.degreeAt i x) := by
    ipra_rw [(s.degree_at i x).eqSymm]
    exact hu
  unfold ArrowRule.turn
  ipra_enter [on] with [hp,he,f,g,hi]
  have h := s.retain on
  unfold retained localTest at h
  have edge := (markedBit_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).iffMp h.andE₁
  have rev := markedCode_reverse hp he f g hi edge
  dsimp only at rev
  ipra_obtain ⟨hj,hw,back,ret,sw⟩ := rev
  dsimp only [ArrowRule.returns]
  ipra_rw [s.move_at i j x u k,s.degree_at j x,s.width_at j i x]
    using [subst_inst3,sg]
  refine .andI hj (.andI hw (.andI (s.accept ?_) (.andI ?_ sw)))
  · unfold retained localTest
    exact .andI ((markedBit_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).iffMpr back)
      ((Common.congrSg (s.screen_swap i j x k)).eqTrans h.andE₂)
  · exact (s.move_at j i x _ _).eqTrans ret

#print axioms retain
#print axioms accept
#print axioms turn

end MarkedList

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
