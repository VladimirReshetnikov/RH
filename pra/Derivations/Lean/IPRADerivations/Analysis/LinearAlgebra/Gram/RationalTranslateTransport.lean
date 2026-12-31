import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTranslate

/-! # A finite left translate gives a principal transport

Only the translated support must contain the level and the successor
of the matrix code. At larger primes the change of frame is the
rational matrix itself, which is integral there. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalIntegralBlocks (integral_above_equal_code)
open RationalMatrixAlgebra
open RationalMatrixValuation (eqAt subst_modAt)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R : PTm 2}
variable {p m E a H U h D B K t γ w v : PTm n}

/-- At primes through B the target w is the left translate of v by γ. -/
def actsThrough (R : PTm 2) (m B γ w v : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  let g := fun x => point R (var 0) (s B) (s m) (s x)
  Fm.all (le (var 0) (s B) ⟶ prime (var 0) ⟶
    matEq (g w) (matMul (s γ) (g v) (s m) (s m) (s m)) (s m) (s m))

ipra_subst actsThrough [subst_prime,subst_matEq,subst_matMul,subst_point]

theorem action_change_identity (act : Γ ⊢[PRAAx] actsThrough R m B γ w v)
    (ok : Γ ⊢[PRAAx] validPoint R m B w)
    (hp : Γ ⊢[PRAAx] prime p) (lo : Γ ⊢[PRAAx] le p B) :
    Γ ⊢[PRAAx] matEq (changeAt R p m B γ w v) (identityMat m) m m := by
  let g := point R p B m w
  have atp : Γ ⊢[PRAAx] matEq g (matMul γ (point R p B m v) m m m) m m := by
    ipra_elim act at p with [lo,hp] using [actsThrough,subst_prime,subst_matEq,subst_matMul,subst_point]
  exact matEq_trans (matMul_replace_right (ratInv g m) m (matEq_symm atp))
    (ratInv_mul_left g m (valid_at hp ok))

theorem action_integral (act : Γ ⊢[PRAAx] actsThrough R m B γ w v)
    (ok : Γ ⊢[PRAAx] validPoint R m B w)
    (size : Γ ⊢[PRAAx] le (succ γ) B) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (changeAt R p m B γ w v) m m := by
  ipra_rcases lt_or_le B p as gt | lo with [act,ok,size,hp]
  · exact integral_above_equal_code m m hp (lt_of_le_of_lt size gt)
      (wellFormedRect_matMul _ _ _ _ _) (change_away R γ m w v gt)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (action_change_identity act ok hp lo) (integralRect_identityMat _ _ hp)

theorem sends_of_action (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (ok : Γ ⊢[PRAAx] validPoint R (U*h) B w)
    (size : Γ ⊢[PRAAx] le (succ γ) B) (level : Γ ⊢[PRAAx] le K B)
    (act : Γ ⊢[PRAAx] actsThrough R (U*h) B γ w v) :
    Γ ⊢[PRAAx] sends R E a H U h B K γ w v := by
  refine .andI iso (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_bound,hp] with [act,ok,size] using [subst_actsThrough,subst_validPoint,
      subst_prime,subst_integralRect,subst_changeAt]
    exact action_integral act ok size hp
  unfold principalChange
  ipra_enter [lo,hp] with [act,ok,level] using [subst_actsThrough,subst_validPoint,
    subst_prime,subst_val,subst_modAt,subst_changeAt,subst_identityMat]
  exact eqAt hp (action_change_identity act ok hp (le_trans lo level))

theorem translated_action
    (target : Γ ⊢[PRAAx] samePoint R (translateRows L) m B B w (translateArgs m D γ t))
    (source : Γ ⊢[PRAAx] samePoint R L m B D v t) :
    Γ ⊢[PRAAx] actsThrough R m B γ w v := by
  unfold actsThrough
  ipra_enter [lo,hp] with [target,source] using [subst_samePoint,subst_translateArgs,
    subst_prime,subst_matEq,subst_matMul,subst_point]
  ipra_scope p _ _ shifting [m,D,B,γ,t]
  apply matEq_of_eq
  exact (same_point_at target hp).eqTrans
    ((point_le (translateRows L) p B' m' (translateArgs m' D' γ' t') lo).eqTrans
      ((translate_at L p m' D' γ' t').eqTrans
        (matMul_congr (.eqRefl _) (same_point_at source hp).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _))))

theorem sends_of_translate (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (iso : Γ ⊢[PRAAx] isometry E a H U h γ)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (size : Γ ⊢[PRAAx] le (succ γ) B) (level : Γ ⊢[PRAAx] le K B)
    (target : Γ ⊢[PRAAx] samePoint R (translateRows L) (U*h) B B w (translateArgs (U*h) D γ t))
    (source : Γ ⊢[PRAAx] samePoint R L (U*h) B D v t) :
    Γ ⊢[PRAAx] sends R E a H U h B K γ w v :=
  sends_of_action iso (valid_point (same_point_isometric alg (same_point_symm target)
    (translate_isometric B alg iso f))) size level (translated_action target source)

#print axioms action_change_identity
#print axioms action_integral
#print axioms sends_of_action
#print axioms translated_action
#print axioms sends_of_translate

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
