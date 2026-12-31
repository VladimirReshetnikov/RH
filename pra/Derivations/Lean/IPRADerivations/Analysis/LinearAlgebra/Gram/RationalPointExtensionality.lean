import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportEquivalence

/-! # Local points given by different programs and support bounds

Two presentations may use different row codes, decoders and cutoffs.
Compare the extended matrices at primes. The finite integrality test
for a rational witness uses its own cutoff in each presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalMatrixAlgebra (subst_integralRect subst_identityMat)
open RationalMatrixValuation (subst_modAt subst_fixesRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def samePoint (L R : PTm 2) (m D B t v : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  Fm.all (prime (var 0) ⟶
    point L (var 0) (s D) (s m) (s t) ≐ point R (var 0) (s B) (s m) (s v))

ipra_subst samePoint [subst_prime,subst_point]

variable {L R : PTm 2} {m D B t u v w p γ E a H U h K : PTm n}

theorem same_point_at (e : Γ ⊢[PRAAx] samePoint L R m D B t v) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] point L p D m t ≐ point R p B m v := by
  ipra_elim e at p with [hp] using [samePoint,subst_prime,subst_point]

theorem same_point_symm (e : Γ ⊢[PRAAx] samePoint L R m D B t v) :
    Γ ⊢[PRAAx] samePoint R L m B D v t := by
  unfold samePoint
  ipra_enter [hp] with [e] using [subst_prime,subst_point,subst_samePoint]
  exact (same_point_at e hp).eqSymm

theorem same_point_isometric (alg : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg E a h)
    (e : Γ ⊢[PRAAx] samePoint L R (U*h) D B t v)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) :
    Γ ⊢[PRAAx] isometricPoint R E a H U h B v := by
  unfold isometricPoint
  ipra_enter [hb,hp] with [e,f,alg] using [subst_prime,subst_inst2,subst_isometry,subst_samePoint,
    subst_isometricPoint,RationalStarAlgebraTraceForm.subst_isCommRatAlg]
  have iso := isometric_at hp alg f
  ipra_rw [same_point_at e hp,point_le R _ _ _ _ hb] at iso using [subst_isometry]
  exact iso

theorem same_point_change (γ : PTm n) (l : Γ ⊢[PRAAx] samePoint L R m D B t v)
    (r : Γ ⊢[PRAAx] samePoint L R m D B u w) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] changeAt L p m D γ t u ≐ changeAt R p m B γ v w := by
  unfold changeAt
  ipra_rw [same_point_at l hp,same_point_at r hp] using [subst_transport]

theorem same_point_sends (l : Γ ⊢[PRAAx] samePoint L R (U*h) D B t v)
    (r : Γ ⊢[PRAAx] samePoint L R (U*h) D B u w)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] sends R E a H U h B K γ v w := by
  refine .andI f.andE₁ (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_bound,hp] with [l,r,f] using [subst_prime,subst_integralRect,
      subst_changeAt,subst_samePoint,subst_sends]
    have cur := change_integral f.andE₂.andE₁ hp
    ipra_rw [same_point_change (Syn.shift γ) l r hp] at cur using [subst_integralRect]
    exact cur
  unfold principalChange
  ipra_enter [hk,hp] with [l,r,f] using [subst_prime,subst_val,subst_modAt,
    subst_changeAt,subst_identityMat,subst_samePoint,subst_sends]
  have cur := principal_change_at f.andE₂.andE₂ hp hk
  ipra_rw [same_point_change (Syn.shift γ) l r hp] at cur using [subst_modAt]
  exact cur

theorem same_point_accepts {F : TransportLevel}
    (l : Γ ⊢[PRAAx] samePoint L R (U*h) D B t v)
    (r : Γ ⊢[PRAAx] samePoint L R (U*h) D B u w)
    (f : Γ ⊢[PRAAx] accepts F L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] accepts F R E a H U h B K γ v w := by
  cases F with
  | principal => exact same_point_sends l r f
  | rows V =>
    change _ ⊢[PRAAx] markedSend L V E a H U h D K γ t u at f
    refine .andI (same_point_sends l r f.andE₁) ?_
    unfold rowMarks
    ipra_enter [hi,hp] with [l,r,f] using [subst_inst2,subst_prime,subst_fixesRows,
      subst_changeAt,subst_samePoint,subst_markedSend]
    have mark := row_mark_at f.andE₂ hi hp
    ipra_rw [same_point_change (Syn.shift γ) l r hp] at mark using [subst_fixesRows]
    exact mark

theorem same_point_equivalent (F : TransportLevel) (E a H K : PTm n)
    (l : Γ ⊢[PRAAx] samePoint L R (U*h) D B t v)
    (r : Γ ⊢[PRAAx] samePoint L R (U*h) D B u w) :
    Γ ⊢[PRAAx] Fm.iff (equivalentAt F L E a H U h D K t u)
      (equivalentAt F R E a H U h B K v w) := by
  unfold equivalentAt
  refine .iffEx (.allOpen ?_)
  ipra_enter [] with [l,r] using [subst_samePoint]
  exact .iffI (.impI (same_point_accepts l.wk r.wk .hyp0))
    (.impI (same_point_accepts (same_point_symm l.wk) (same_point_symm r.wk) .hyp0))

#print axioms same_point_at
#print axioms same_point_symm
#print axioms same_point_isometric
#print axioms same_point_change
#print axioms same_point_sends
#print axioms same_point_accepts
#print axioms same_point_equivalent

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
