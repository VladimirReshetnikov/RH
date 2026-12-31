import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.BinaryPhase
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxUnitaryDigit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxWordLayout

/-! # The binary trace character for a variable quadratic order

A signed Gram identity modulo twice the squared denominator preserves
the bit of an exact trace pairing. For words, admissibility gives both
exactness and the identification with the pairing program. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.GaussianBinaryAverage (binaryReadback binary_readback)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterHalfTurnReadback (halfTurnClock)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (binary_phase remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binaryCharacter (A G : QBody) (f h : ZB) (M L N P T d C u g x y bit p n₀ : PTm n) :=
  let D := traceDenominator d C P
  let z := movedTrace A G f h M L N T u g x y
  (lt bit two ⋏ remainder (-z) (D*two) ≐ D*bit ⋏ remainder z (D*two) ≐ D*bit) ⋏
    (le (halfTurnClock (D*two) n₀) p ⟶ binaryReadback p D bit n₀ z)

theorem binary_character_of_gram (A G : QBody) (f h w : ZB)
    (M L N P T d C u g x y z bit p n₀ : PTm n)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le one C) (hp : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] exactExponents f h L N P T x y)
    (read : Γ ⊢[PRAAx] bit ≐ character f h L N P T x y)
    (hw : Γ ⊢[PRAAx] ZB.unitWeights w L z two)
    (gram : Γ ⊢[PRAAx] signedGram A G w M L N P T C u g z two) :
    Γ ⊢[PRAAx] binaryCharacter A G f h M L N P T d C u g x y bit p n₀ := by
  let D := traceDenominator d C P
  have hcp := Common.one_le_mul C P hc hp
  have pos : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hcp hcp)
  have s := read.eqTrans (signed_character f h w L N P T x y z hp hw e)
  have v := (moved_trace_digit A G f h w M L N P T d C u g x y z two
    disc hd hc hp Common.one_le_two gram e).eqTrans s.eqSymm
  have r := moved_trace_exact A G f h w M L N P T d C u g x y z two
    disc hd hc hp Common.one_le_two gram e
  exact .andI (binary_phase D bit _ pos r v)
    (.impI (binary_readback p D bit n₀ _ pos.wk r.wk v.wk .hyp0))

theorem character_on_words (L N P T k s w t v : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k))
    (even : Γ ⊢[PRAAx] dvd two T)
    (hx : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w))
    (hy : Γ ⊢[PRAAx] le one (accepts L N P (root T k) t v)) :
    let x := wordData L N P (root T k) s w
    let y := wordData L N P (root T k) t v
    Γ ⊢[PRAAx] exactExponents integralA integralB L N P T x y ⋏
      pairing L N P (root T k) s w t v ≐ character integralA integralB L N P T x y := by
  have ex := word_represents (Γ := Γ) L N P (root T k) s w
  have ey := word_represents (Γ := Γ) L N P (root T k) t v
  have bx := word_layout L N P _ s w hp hx
  have by' := word_layout L N P _ t v hp hy
  exact .andI (exact_on_arrays rawWord integralA integralB L N P T k s w t v _ _
    hp hd hx hy ex ey bx by')
    (pairing_on_arrays rawWord integralA integralB L N P T k s w t v _ _
      hp hd even hx hy ex ey bx by')

#print axioms binary_character_of_gram
#print axioms character_on_words

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
