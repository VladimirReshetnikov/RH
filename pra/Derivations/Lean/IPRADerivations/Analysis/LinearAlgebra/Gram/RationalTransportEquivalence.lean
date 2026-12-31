import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportDenominator
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportInverse

/-! # Principal equivalence of rational local points

The witness is a single rational isometry. Every witness has a
denominator computed from the two points. The existential quantifier
over matrix codes is still unbounded. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg basisTraceGram subst_basisTraceGram)

open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixDenominator (pointDen)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equivalentAt (L : PTm 2) (E a H U h D K t u : PTm n) :=
  let s := fun x : PTm n => Syn.shift x
  Fm.ex (sends L (s E) (s a) (s H) (s U) (s h) (s D) (s K) (var 0) (s t) (s u))

ipra_subst equivalentAt [subst_sends]

variable {L : PTm 2} {E a C H U h D K γ t u v : PTm n}

theorem equivalent_of_sends (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] equivalentAt L E a H U h D K t u := by
  unfold equivalentAt
  ipra_witness γ using [subst_sends]
  exact f

theorem equivalent_refl (H K : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t) :
    Γ ⊢[PRAAx] equivalentAt L E a H U h D K t t :=
  equivalent_of_sends (sends_refl H K alg vt)

theorem equivalent_symm
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (f : Γ ⊢[PRAAx] equivalentAt L E a (basisTraceGram E C h) U h D K t u) :
    Γ ⊢[PRAAx] equivalentAt L E a (basisTraceGram E C h) U h D K u t := by
  unfold equivalentAt at f
  ipra_obtain g := f with [b,l,r] using [subst_traceBasis,subst_isometricPoint,subst_equivalentAt,
    subst_basisTraceGram,subst_sends]
  exact equivalent_of_sends (sends_inv b l r g)

theorem equivalent_trans (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (mid : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (l : Γ ⊢[PRAAx] equivalentAt L E a H U h D K t u)
    (r : Γ ⊢[PRAAx] equivalentAt L E a H U h D K u v) :
    Γ ⊢[PRAAx] equivalentAt L E a H U h D K t v := by
  unfold equivalentAt at l
  ipra_obtain g := l with [alg,mid,r] using [subst_isCommRatAlg,subst_validPoint,subst_equivalentAt,
    subst_sends]
  unfold equivalentAt at r
  ipra_obtain f := r with [alg,mid,g] using [subst_isCommRatAlg,subst_validPoint,subst_equivalentAt,
    subst_sends]
  exact equivalent_of_sends (sends_mul alg mid g f)

theorem equivalent_congr {w : PTm n}
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (pt : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (pu : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (pv : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D v)
    (pw' : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D w)
    (l : Γ ⊢[PRAAx] equivalentAt L E a (basisTraceGram E C h) U h D K t v)
    (r : Γ ⊢[PRAAx] equivalentAt L E a (basisTraceGram E C h) U h D K u w) :
    let same := equivalentAt L E a (basisTraceGram E C h) U h D K
    Γ ⊢[PRAAx] Fm.iff (same t u) (same v w) := by
  have alg := b.andE₂.andE₁.andE₁
  have lv := equivalent_symm b pt pv l
  have rev := equivalent_symm b pu pw' r
  exact .iffI
    (.impI (equivalent_trans alg.wk (valid_point pt).wk lv.wk
      (equivalent_trans alg.wk (valid_point pu).wk .hyp0 r.wk)))
    (.impI (equivalent_trans alg.wk (valid_point pv).wk l.wk
      (equivalent_trans alg.wk (valid_point pw').wk .hyp0 rev.wk)))

theorem sends_denominator (vt : Γ ⊢[PRAAx] validPoint L (U*h) D t)
    (vu : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    let m := U*h
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (pointDen L m D t u)) γ m m) m m :=
  transport_denominator vt vu f.andE₂.andE₁

#print axioms subst_equivalentAt
#print axioms equivalent_of_sends
#print axioms equivalent_refl
#print axioms equivalent_symm
#print axioms equivalent_trans
#print axioms equivalent_congr
#print axioms sends_denominator

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
