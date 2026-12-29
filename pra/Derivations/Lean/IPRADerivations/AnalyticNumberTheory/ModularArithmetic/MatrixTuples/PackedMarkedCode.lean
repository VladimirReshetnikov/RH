import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIndexedMark
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBoundedArrowCode

/-! # Marked shear edges with a bounded pair of arrow codes

A decoration retains both directions of the original arithmetic
map. The local matrices are read from those codes in the two
respective directions and need not
determine them uniquely. Reversal swaps the original codes and
computes a new move index from the local readings. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 30400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBoundedArrowCode (valid subst_valid width swap subst_swap swap_valid swap_swap)
open RationalSlicedFrame (arrowPair subst_arrowPair arrowPair_swap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ρ : PTm 2}
  {p a e m b c A P K B C D U L X Y Z V G F i k N cap x y : PTm n}

def markedCode (ρ : PTm 2) (p a e m b A P K B C D U L G F N cap x y i k : PTm n) :=
  let S := inst2 ρ (fstT k) x
  let T := inst2 ρ (sndT k) y
  valid k N cap ⋏ arrowPair p a e (a+one) m A P K L S T ⋏
    markedArrow p a m b (monus m b) K B C D U S T i G F

def reverseCodeIndex (ρ : PTm 2) (p a m b c K B C D U L X Y Z V x y i k : PTm n) :=
  reverseArrowIndex p a m b (monus m b) c (monus m c) K B C D U L X Y Z V
    (inst2 ρ (fstT k) x) (inst2 ρ (sndT k) y) i

ipra_subst markedCode [subst_valid,subst_arrowPair,subst_markedArrow,subst_inst2,subst_fstT,
  subst_sndT,subst_ap2]
ipra_subst reverseCodeIndex [subst_reverseArrowIndex,subst_inst2,subst_fstT,subst_sndT,subst_ap2]

theorem markedCode_degree (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (u : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (v : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (h : Γ ⊢[PRAAx] markedCode ρ p a e m b A P K B C D U L G F N cap x y i k) :
    Γ ⊢[PRAAx] frameDegree p a m b (monus m b) K B C D U ≐
      frameDegree p a m c (monus m c) L X Y Z V := by
  dsimp only [markedCode] at h
  exact arrowMove_degree hp he u v h.andE₂.andE₁ h.andE₂.andE₂.andE₁

theorem markedCode_reverse (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (a+a) e)
    (u : Γ ⊢[PRAAx] shearFrame p a e A m b K B C D U)
    (v : Γ ⊢[PRAAx] shearFrame p a e P m c L X Y Z V)
    (hi : Γ ⊢[PRAAx] lt i (frameDegree p a m b (monus m b) K B C D U))
    (h : Γ ⊢[PRAAx] markedCode ρ p a e m b A P K B C D U L G F N cap x y i k) :
    let j := reverseCodeIndex ρ p a m b c K B C D U L X Y Z V x y i k
    Γ ⊢[PRAAx] lt j (frameDegree p a m c (monus m c) L X Y Z V) ⋏ lt (swap k) (width cap) ⋏
      markedCode ρ p a e m c P A L X Y Z V K F G N cap y x j (swap k) ⋏
      reverseCodeIndex ρ p a m c b L X Y Z V K B C D U y x j (swap k) ≐ i ⋏
      swap (swap k) ≐ k := by
  intro j
  dsimp only [markedCode] at h
  ipra_obtain ⟨code,pair,edge⟩ := h
  ipra_obtain ⟨hj,rev,back⟩ := markedArrow_reverse hp he u v pair hi edge
  have s := swap_valid code
  refine .andI hj (.andI (valid.bound s) (.andI ?_ (.andI ?_ (swap_swap code))))
  · dsimp only [markedCode]
    refine .andI s ?_
    unfold swap
    ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_arrowPair,subst_markedArrow,subst_inst2]
    exact .andI (arrowPair_swap pair) rev
  · dsimp only [reverseCodeIndex,swap]
    ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_reverseArrowIndex,subst_inst2]
    exact back

#print axioms markedCode_degree
#print axioms markedCode_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
