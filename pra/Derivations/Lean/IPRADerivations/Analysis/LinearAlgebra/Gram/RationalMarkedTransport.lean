import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMaximalTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowMarks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportInverse

/-! # Rational transports fixing a list of rows

Keep the global isometry and everywhere integral change. Replace
the principal congruences by simultaneous stabilizers, one per
specified array of rows, all using the same rational witness. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_fixesRows fixesRows_id fixesRows_congr fixesRows_mul fixesRows_inverse)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedSend (L V : PTm 2) (E a H U h D z γ t u : PTm n) :=
  sends L E a H U h D zero γ t u ⋏ rowMarks L V (U*h) D z γ t u

ipra_subst markedSend [subst_sends,subst_rowMarks]

variable {L V : PTm 2} {E a H C U h D K z γ δ t u v : PTm n}

theorem marked_of_sends (mk : Γ ⊢[PRAAx] marksAtLevel V (U*h) K z) (hk : Γ ⊢[PRAAx] le one K)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u :=
  .andI (sends_maximal f) (marks_of_principal mk hk f.andE₂.andE₂)

theorem marked_refl (V : PTm 2) (H z : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] validPoint L (U*h) D t) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z (identityMat (U*h)) t t := by
  refine .andI (sends_refl H zero alg f) ?_
  unfold rowMarks
  ipra_enter [_hi,hp] with [f] using [subst_validPoint,subst_inst2,subst_prime,subst_fixesRows,
    subst_changeAt,subst_identityMat]
  exact fixesRows_congr hp (matEq_symm (change_refl hp f)) (fixesRows_id _ _ _ _ hp)

theorem marked_congr (eq : Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h))
    (f : Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z δ t u := by
  refine .andI (sends_congr eq f.andE₁) ?_
  unfold rowMarks
  ipra_enter [hi,hp] with [eq,f] using [subst_matEq,subst_markedSend,subst_inst2,subst_prime,
    subst_fixesRows,subst_changeAt]
  exact fixesRows_congr hp (change_congr eq) (row_mark_at f.andE₂ hi hp)

theorem marked_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (mid : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (l : Γ ⊢[PRAAx] markedSend L V E a H U h D z γ t u)
    (r : Γ ⊢[PRAAx] markedSend L V E a H U h D z δ u v) :
    Γ ⊢[PRAAx] markedSend L V E a H U h D z (matMul γ δ (U*h) (U*h) (U*h)) t v := by
  refine .andI (sends_mul alg mid l.andE₁ r.andE₁) ?_
  unfold rowMarks
  ipra_enter [hi,hp] with [mid,l,r] using [subst_validPoint,subst_markedSend,subst_inst2,subst_prime,
    subst_fixesRows,subst_changeAt,subst_matMul]
  ipra_scope i _ _ shifting [γ,δ,t,v]
  exact fixesRows_congr hp (matEq_symm (change_mul γ' δ' t' v' hp mid))
    (fixesRows_mul hp (change_integral r.andE₁.andE₂.andE₁ hp)
      (row_mark_at l.andE₂ hi hp) (row_mark_at r.andE₂ hi hp))

theorem marked_inv
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (f : Γ ⊢[PRAAx] markedSend L V E a (basisTraceGram E C h) U h D z γ t u) :
    Γ ⊢[PRAAx] markedSend L V E a (basisTraceGram E C h) U h D z (ratInv γ (U*h)) u t := by
  refine .andI (sends_inv b l r f.andE₁) ?_
  unfold rowMarks
  ipra_enter [hi,hp] with [b,l,r,f] using [subst_traceBasis,subst_isometricPoint,subst_markedSend,
    subst_basisTraceGram,subst_inst2,subst_prime,subst_fixesRows,subst_changeAt,subst_ratInv]
  have c := inverse_change hp b l r f.andE₁
  exact fixesRows_inverse hp c.andE₁ c.andE₂ (row_mark_at f.andE₂ hi hp)

#print axioms marked_of_sends
#print axioms marked_refl
#print axioms marked_congr
#print axioms marked_mul
#print axioms marked_inv

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
