import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCodes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct

/-! # A rational left translate on a finite set of primes

The original support D and the support B on which to apply the left
translation are separate. Tabulate through B inclusive and extend
by the identity afterwards. Taking the inverse at a chosen prime gives
a rational identity matrix there, in the sense of matEq. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
variable {p E a H U h D B t γ : PTm n}

def translateArgs (m D γ t : PTm n) := pairT m (pairT D (pairT γ t))

ipra_subst translateArgs [subst_pairT]

def translateRows (L : PTm 2) : PTm 2 :=
  let m := fstT (var 1)
  let x := sndT (var 1)
  let y := sndT x
  matMul (fstT y) (point L (var 0) (fstT x) m (sndT y)) m m m

theorem translate_at (L : PTm 2) (p m D γ t : PTm n) :
    Γ ⊢[PRAAx] inst2 (translateRows L) p (translateArgs m D γ t) ≐
      matMul γ (point L p D m t) m m m := by
  ipra_eval! [translateRows,translateArgs,subst_matMul,subst_point]

theorem translate_isometric (B : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint (translateRows L) E a H U h B (translateArgs (U*h) D γ t) := by
  unfold isometricPoint
  ipra_enter [_low,hp] with [alg,iso,f] using [subst_prime,subst_isCommRatAlg,subst_isometry,
    subst_isometricPoint,subst_inst2,subst_translateArgs]
  ipra_scope p _ _ shifting [U,h,D,γ,t]
  ipra_rw [translate_at L p (U'*h') D' γ' t'] using [subst_isometry]
  exact isometry_mul alg.andE₁ iso (isometric_at hp alg f)

def translatedCode (L : PTm 2) (m D B γ t : PTm n) :=
  pointCode (translateRows L) B (translateArgs m D γ t)

ipra_subst translatedCode [subst_pointCode,subst_translateArgs]

theorem translated_code_at (L : PTm 2) (m D γ t : PTm n) (low : Γ ⊢[PRAAx] le p B) :
    let i := translatedCode L m D B γ t
    Γ ⊢[PRAAx] point codeRows p (fstT i) m (sndT i) ≐ matMul γ (point L p D m t) m m m :=
  (pointCode_point (translateRows L) p m B (translateArgs m D γ t)).eqSymm.eqTrans
    ((point_le (translateRows L) _ _ _ _ low).eqTrans (translate_at L p m D γ t))

theorem translated_code_isometric (B : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    let i := translatedCode L (U*h) D B γ t
    Γ ⊢[PRAAx] isometricPoint codeRows E a H U h (fstT i) (sndT i) :=
  (pointCode_isometric_iff (translateRows L) E a H U h B _).iffMp (translate_isometric B alg iso f)

def gaugeMatrix (L : PTm 2) (p m D t : PTm n) := ratInv (point L p D m t) m
def gaugeCutoff (D K p γ : PTm n) := D + K + p + succ γ
def gaugeCode (L : PTm 2) (p m D K t : PTm n) :=
  let γ := gaugeMatrix L p m D t
  translatedCode L m D (gaugeCutoff D K p γ) γ t

ipra_subst gaugeMatrix [subst_ratInv,subst_point]
ipra_subst gaugeCutoff
ipra_subst gaugeCode [subst_translatedCode,subst_gaugeMatrix,subst_gaugeCutoff]

theorem gauge_isometry (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometry E a H U h (gaugeMatrix L p (U*h) D t) :=
  isometry_inv alg (isometric_at hp alg f)

theorem gauge_normalized (K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    let m := U*h
    let i := gaugeCode L p m D K t
    Γ ⊢[PRAAx] isometricPoint codeRows E a H U h (fstT i) (sndT i) ⋏
      matEq (point codeRows p (fstT i) m (sndT i)) (identityMat m) m m := by
  intro m i
  let γ := gaugeMatrix L p m D t
  let B := gaugeCutoff D K p γ
  have low : Γ ⊢[PRAAx] le p B := le_trans (le_add_left _ _) (le_add_right _ _)
  exact .andI (translated_code_isometric B alg (gauge_isometry hp alg f) f)
    (matEq_trans (matEq_of_eq (translated_code_at L m D γ t low))
      (ratInv_mul_left _ m (valid_at hp (valid_point f))))

#print axioms translate_at
#print axioms translate_isometric
#print axioms translated_code_at
#print axioms translated_code_isometric
#print axioms gauge_isometry
#print axioms gauge_normalized

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
