import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlanePairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmithFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression

/-! # Pairing local planes across a change of coordinates

An integral map S intertwining two cleared projectors carries the source
columns into the target plane up to the loss of e digits. Reversing the
intertwining equation using T with ST and TS equal to p^(2a) times
the identity costs another 2a digits. Only T needs to be integral for
this reversal. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scalarMat)
open RationalMatrixValuation
open RationalRadicalConjugacy (compress)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p e a k s A A' S T U B m d b r B' C C' D D' U' b' r' : PTm n}

/-- The reversed congruence can have lower precision than either plane. -/
theorem transition_corner (hp : Γ ⊢[PRAAx] prime p) (iS : Γ ⊢[PRAAx] integralRect p S m m)
    (tgt : Γ ⊢[PRAAx] plane p e s A m b r B C D U)
    (src : Γ ⊢[PRAAx] plane p e s A' m b' r' B' C' D' U')
    (h : Γ ⊢[PRAAx] le (e+k) (e+(e+s)))
    (comm : Γ ⊢[PRAAx] modAt p (e+k) (matMul A S m m m) (matMul S A' m m m) m m) :
    Γ ⊢[PRAAx] bound p (compress U B' S m r b') r b' (ZT.ofNat k) := by
  unfold plane at tgt src
  ipra_obtain ⟨_,_,_,iu,_,_,_,_,_,_,ua⟩ := tgt
  ipra_obtain ⟨ib,_,_,_,_,_,_,_,_,ab,_⟩ := src
  refine of_equal hp (matMul_assoc U S B' r m m b') (transition_pairing hp iS iu ib comm ?_ (lowerAt h ab))
  exact bound_mono (le_congr (add_zero _).eqSymm (add_zero _).eqSymm h) ua

theorem reverse_transition (hp : Γ ⊢[PRAAx] prime p) (it : Γ ⊢[PRAAx] integralRect p T d m)
    (st : Γ ⊢[PRAAx] matEq (matMul S T m d m) (scalarMat (natCode (pw p a * pw p a)) m) m m)
    (ts : Γ ⊢[PRAAx] matEq (matMul T S d m d) (scalarMat (natCode (pw p a * pw p a)) d) d d)
    (comm : Γ ⊢[PRAAx] modAt p (a+(a+k)) (matMul A S m m d) (matMul S A' m d d) m d) :
    Γ ⊢[PRAAx] modAt p k (matMul A' T d d m) (matMul T A d m m) d m := by
  have h := leftAt hp it (rightAt hp (symmAt hp comm) it)
  refine cancelPowerAt (e := a) hp (cancelPowerAt (e := a) hp (congrAt hp h ?_ ?_))
  · refine matEq_trans (nat_scale_mul _ _ _ _ _) ?_
    ipra_mat_expr [ts]
  · refine matEq_trans ?_ (matEq_symm (nat_scale_mul _ _ _ _ _))
    ipra_mat_expr [st]

#print axioms transition_corner
#print axioms reverse_transition

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
