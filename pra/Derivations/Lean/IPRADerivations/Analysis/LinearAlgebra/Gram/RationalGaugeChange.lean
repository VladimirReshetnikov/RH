import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGaugeTransport

/-! # Exact local changes for a translated row

Through the enlarged support the change of frame is the identity.
At larger primes the new and old representatives are both the identity,
so the change is the global left multiplier. The witness may have a
different rational coding from that multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L V : PTm 2}
variable {m E a H U h B j p l γ δ : PTm n}

theorem pair_change_congr (L V : PTm 2) (l i j z : PTm n)
    (eq : Γ ⊢[PRAAx] matEq δ γ m m) :
    Γ ⊢[PRAAx] matEq (pairChange L V l m δ i j z) (pairChange L V l m γ i j z) m m :=
  matMul_congr_left _ m m m (matMul_congr_right _ m m m eq)

theorem translated_change_at (z : PTm n) (hl : Γ ⊢[PRAAx] prime l)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a H U h (fstT j) (sndT j))
    (lo : Γ ⊢[PRAAx] le l B) :
    let k := U*h
    let i := translatedCode codeRows k (fstT j) B γ (sndT j)
    Γ ⊢[PRAAx] matEq (pairChange codeRows codeIndex l k γ i j z) (identityMat k) k k := by
  dsimp only [pairChange]
  rw [codeIndex_at,codeIndex_at]
  ipra_rw [translated_code_at codeRows (U*h) (fstT j) γ (sndT j) lo] using
    [subst_matEq,subst_transport]
  have g := isometry_mul alg.andE₁ iso (isometric_at hl alg f)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (ratInv_mul_left _ _ g.andE₁.andE₂)

theorem pair_change_away (L V : PTm 2) (m γ : PTm n) {i z : PTm n}
    (hi : Γ ⊢[PRAAx] lt (fstT (inst2 V i z)) l)
    (hj : Γ ⊢[PRAAx] lt (fstT (inst2 V j z)) l) :
    Γ ⊢[PRAAx] matEq (pairChange L V l m γ i j z) γ m m := by
  dsimp only [pairChange]
  ipra_rw [point_gt L l _ m (sndT (inst2 V i z)) hi,point_gt L l _ m (sndT (inst2 V j z)) hj]
    using [subst_matEq,subst_transport]
  exact transport_identity _ _

theorem gauge_change_at (K z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint codeRows E a H U h (fstT j) (sndT j))
    (eq : Γ ⊢[PRAAx] matEq δ (gaugeMatrix codeRows p (U*h) (fstT j) (sndT j)) (U*h) (U*h)) :
    let k := U*h
    let i := gaugeCode codeRows p k (fstT j) K (sndT j)
    Γ ⊢[PRAAx] matEq (pairChange codeRows codeIndex p k δ i j z) (identityMat k) k k := by
  intro k i
  let G := gaugeMatrix codeRows p k (fstT j) (sndT j)
  have lo : Γ ⊢[PRAAx] le p (gaugeCutoff (fstT j) K p G) :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  exact matEq_trans (pair_change_congr codeRows codeIndex p i j z eq)
    (translated_change_at z hp alg (gauge_isometry hp alg f) f lo)

#print axioms pair_change_congr
#print axioms translated_change_at
#print axioms pair_change_away
#print axioms gauge_change_at

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
