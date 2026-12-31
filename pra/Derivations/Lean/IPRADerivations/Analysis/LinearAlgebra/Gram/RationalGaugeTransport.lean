import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslateTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCompositionLaw

/-! # Translating a coded representative at a prescribed level

The enlarged support is a convenient common cutoff for the source and
its translate. Transfer the resulting principal transport back to the
cutoff used by comparison. The old row index may be noncanonical.
The auxiliary scale S in the comparison is independent of the
principal modulus K used to enlarge the support. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalStarAlgebraTraceForm (isCommRatAlg basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : TransportLevel} {L : PTm 2}
variable {E a C U h K S c t γ D B p j : PTm n}

theorem translated_pair (z : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c)
    (iso : Γ ⊢[PRAAx] isometry E a (basisTraceGram E C h) U h γ)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (src : Γ ⊢[PRAAx] samePoint codeRows L (U*h) (fstT j) D (sndT j) t)
    (old : Γ ⊢[PRAAx] le (fstT j) B) (size : Γ ⊢[PRAAx] le (succ γ) B)
    (level : Γ ⊢[PRAAx] le K B) :
    Γ ⊢[PRAAx] pairAccepts F codeRows codeIndex E a C U h S c γ
      (translatedCode L (U*h) D B γ t) j z := by
  let i := translatedCode L (U*h) D B γ t
  have hi : Γ ⊢[PRAAx] le (fstT (inst2 codeIndex i z)) B := by
    rw [codeIndex_at]
    exact Order.le_of_eq (pointCode_fst (translateRows L) B (translateArgs (U*h) D γ t))
  have hj : Γ ⊢[PRAAx] le (fstT (inst2 codeIndex j z)) B := by
    rw [codeIndex_at]
    exact old
  have x := padded_same codeRows codeIndex E C U h S z B i hi
  have y := padded_same codeRows codeIndex E C U h S z B j hj
  rw [codeIndex_at] at x y
  have target := same_point_trans x (same_point_symm
    (pointCode_same (translateRows L) (U*h) B (translateArgs (U*h) D γ t)))
  have source := same_point_trans y src
  exact (pair_at_cutoff F codeRows codeIndex E a C U h S c γ hi hj).iffMpr
    (accepts_of_sends inc (sends_of_translate alg iso f size level target source))

theorem gauge_pair (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t) :
    Γ ⊢[PRAAx] pairAccepts F codeRows codeIndex E a C U h S c (gaugeMatrix L p (U*h) D t)
      (gaugeCode L p (U*h) D K t) (pointCode L D t) z := by
  let γ := gaugeMatrix L p (U*h) D t
  let B := gaugeCutoff D K p γ
  have lo : Γ ⊢[PRAAx] le (D+K) B := le_trans (le_add_right _ _) (le_add_right _ _)
  have old := le_trans (Order.le_of_eq (pointCode_fst (Γ := Γ) L D t)) (le_add_right D K)
  exact translated_pair z alg inc (gauge_isometry hp alg f) f
    (same_point_symm (pointCode_same L (U*h) D t)) (le_trans old lo) (le_add_left _ _)
    (le_trans (le_add_left _ _) lo)

/-- Translate an existing row j without replacing it by a canonical sequence. -/
theorem gauge_pair_row (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c)
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a (basisTraceGram E C h) U h (fstT j) (sndT j)) :
    let γ := gaugeMatrix codeRows p (U*h) (fstT j) (sndT j)
    let i := gaugeCode codeRows p (U*h) (fstT j) K (sndT j)
    Γ ⊢[PRAAx] pairAccepts F codeRows codeIndex E a C U h S c γ i j z := by
  intro γ i
  let B := gaugeCutoff (fstT j) K p γ
  have lo : Γ ⊢[PRAAx] le (fstT j+K) B := le_trans (le_add_right _ _) (le_add_right _ _)
  have same : Γ ⊢[PRAAx] samePoint codeRows codeRows (U*h) (fstT j) (fstT j) (sndT j) (sndT j) := by
    unfold samePoint
    ipra_enter [_hp] using [subst_prime,subst_point]
    exact .eqRefl _
  exact translated_pair z alg inc (gauge_isometry hp alg f) f same
    (le_trans (le_add_right _ _) lo) (le_add_left _ _) (le_trans (le_add_left _ _) lo)

#print axioms translated_pair
#print axioms gauge_pair
#print axioms gauge_pair_row

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
