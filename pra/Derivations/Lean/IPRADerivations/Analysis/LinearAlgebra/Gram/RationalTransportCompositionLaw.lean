import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoFullMarks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTransport

/-! # The transport computed on a pair composes across a third point

The three searches use different support bounds. Move both given
matrices to the same larger support for multiplication. Uniqueness
at a free level then identifies the result with the matrix computed
by searching the two outer supports alone. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalMatrixAlgebra (matMul matEq matEq_trans matMul_congr_left matMul_id_left)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalNormRows (levelData)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L V : PTm 2}

section Uniqueness

variable {E a C U h p q N A B F D d γ t : PTm n}

theorem full_unique {R δ u : PTm n}
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D R) (cap : Γ ⊢[PRAAx] le U R)
    (left : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (right : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d u)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (fullData p q U h B) γ t u)
    (g : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (fullData p q U h B) δ t u) :
    Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h) := by
  have back := marked_inv s.andE₁ left right g
  have loop := marked_mul s.andE₁.andE₂.andE₁.andE₁ (valid_point right) f back
  have rows := (full_rows L U h B d _ t t s.andE₂.andE₁ s.andE₂.andE₂.andE₁).iffMp loop.andE₂
  have eq := two_mark_stabilizer_at s cap left loop.andE₁ rows.andE₁ rows.andE₂
  refine matEq_trans ?_ (matEq_trans (matMul_congr_left δ _ _ _ eq) (matMul_id_left _ _ _))
  ipra_mat_mul [ratInv_mul_left δ _ g.andE₁.andE₁.andE₁.andE₂]

theorem marked_unique {R δ u : PTm n}
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B F D R) (cap : Γ ⊢[PRAAx] le U R)
    (left : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d t)
    (right : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h d u)
    (f : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (levelData p q N U h B D) γ t u)
    (g : Γ ⊢[PRAAx] markedSend L threeMarks E a (basisTraceGram E C h) U h d
      (levelData p q N U h B D) δ t u) :
    Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h) := by
  have hp := s.andE₂.andE₁
  have hq := s.andE₂.andE₂.andE₁
  have hn := s.andE₂.andE₂.andE₂.andE₂.andE₁
  exact full_unique s cap left right (forget_rows hp hq hn f) (forget_rows hp hq hn g)

end Uniqueness

variable {F : TransportLevel}
variable {E a C U h K c w z i j k γ δ D : PTm n}

theorem pair_at_cutoff (F : TransportLevel) (L V : PTm 2) (E a C U h K c γ : PTm n)
    (hi : Γ ⊢[PRAAx] le (fstT (inst2 V i z)) D)
    (hj : Γ ⊢[PRAAx] le (fstT (inst2 V j z)) D) :
    let t := paddedArg E C U h K z D
    Γ ⊢[PRAAx] Fm.iff (pairAccepts F L V E a C U h K c γ i j z)
      (accepts F (paddedRows L V) E a (basisTraceGram E C h) U h D c γ (t i) (t j)) := by
  have both := pair_same (Γ := Γ) L V E C U h K i j z
  have x := same_point_trans both.andE₁ (same_point_symm (padded_same L V E C U h K z D i hi))
  have y := same_point_trans both.andE₂ (same_point_symm (padded_same L V E C U h K z D j hj))
  exact .iffI (.impI (same_point_accepts x.wk y.wk .hyp0))
    (.impI (same_point_accepts (same_point_symm x.wk) (same_point_symm y.wk) .hyp0))

theorem pair_mul (basis : Γ ⊢[PRAAx] traceBasis E a C h)
    (ok : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero)
    (f : Γ ⊢[PRAAx] pairAccepts F L V E a C U h K c γ i j z)
    (g : Γ ⊢[PRAAx] pairAccepts F L V E a C U h K c δ j k z) :
    Γ ⊢[PRAAx] pairAccepts F L V E a C U h K c (matMul γ δ (U*h) (U*h) (U*h)) i k z := by
  let d := fun r => fstT (inst2 V r z)
  let B := d i + d j + d k
  have hi : Γ ⊢[PRAAx] le (d i) B := le_trans (le_add_right _ _) (le_add_right _ _)
  have hj : Γ ⊢[PRAAx] le (d j) B := le_trans (le_add_left _ _) (le_add_right _ _)
  have hk : Γ ⊢[PRAAx] le (d k) B := le_add_left _ _
  have alg := basis.andE₂.andE₁.andE₁
  have mid := padded_isometric L V C K z B j alg
    ((isometricPointTest_iff L E a _ U h _ _).iffMp ok)
  apply (pair_at_cutoff F L V E a C U h K c _ hi hk).iffMpr
  exact accepts_mul alg (valid_point mid)
    ((pair_at_cutoff F L V E a C U h K c γ hi hj).iffMp f)
    ((pair_at_cutoff F L V E a C U h K c δ hj hk).iffMp g)

variable {p q N A B J T R : PTm n}

theorem witness_with_rows {l r Y : PTm n} (hl : Γ ⊢[PRAAx] prime l)
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (fi : Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero)
    (fj : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero)
    (act : Γ ⊢[PRAAx] pairAccepts (.rows threeMarks) L V E a C U h K
      (threeData p q l (U*h) r (blockMetric B U h) Y) γ i j z) :
    let c := threeData p q l (U*h) r (blockMetric B U h) Y
    Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K c w i j z ≐ zero ⋏
      matEq γ (pairWitness (.rows threeMarks) L V E a C U h K c w i j z) (U*h) (U*h) := by
  intro c
  have hit := (pairTest_iff (.rows threeMarks) K c s.andE₁ tr fi fj).iffMpr
    (equivalent_of_accepts act)
  have ok := pair_isometric L V C K i j z s.andE₁.andE₂.andE₁.andE₁
    ((isometricPointTest_iff L E a _ U h _ _).iffMp fi)
    ((isometricPointTest_iff L E a _ U h _ _).iffMp fj)
  have hp := s.andE₂.andE₁
  have hq := s.andE₂.andE₂.andE₁
  exact .andI hit (full_unique s cap ok.andE₁ ok.andE₂ (forget_rows hp hq hl act)
    (forget_rows hp hq hl (pairTest_accepts hit)))

theorem witness_of_accepted (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (fi : Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero)
    (fj : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero)
    (act : Γ ⊢[PRAAx] pairAccepts (.rows threeMarks) L V E a C U h K
      (levelData p q N U h B T) γ i j z) :
    let c := levelData p q N U h B T
    Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K c w i j z ≐ zero ⋏
      matEq γ (pairWitness (.rows threeMarks) L V E a C U h K c w i j z) (U*h) (U*h) :=
  witness_with_rows s.andE₂.andE₂.andE₂.andE₂.andE₁ s cap tr fi fj act

theorem witness_mul (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (f : Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K
      (levelData p q N U h B T) w i j z ≐ zero)
    (g : Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K
      (levelData p q N U h B T) w j k z ≐ zero) :
    let c := levelData p q N U h B T
    let W := fun x y => pairWitness (.rows threeMarks) L V E a C U h K c w x y z
    let m := U*h
    Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K c w i k z ≐ zero ⋏
      matEq (matMul (W i j) (W j k) m m m) (W i k) m m := by
  intro c W m
  have rows := pairTest_rows f
  have last := (pairTest_rows g).andE₂
  have comp := pair_mul s.andE₁ rows.andE₂ (pairTest_accepts f) (pairTest_accepts g)
  exact witness_of_accepted s cap tr rows.andE₁ last comp

#print axioms full_unique
#print axioms marked_unique
#print axioms pair_at_cutoff
#print axioms pair_mul
#print axioms witness_with_rows
#print axioms witness_of_accepted
#print axioms witness_mul

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
