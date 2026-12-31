import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedTransport

/-! # Local level of a transport test

The same matrix search works at a principal level and at a
simultaneous row stabilizer. A comparison with a principal
cover only requires inclusion in the specified direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram isCommRatAlg)

inductive TransportLevel where
  | principal
  | rows (V : PTm 2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accepts (F : TransportLevel) (L : PTm 2) (E a H U h D z γ t u : PTm n) :=
  match F with
  | .principal => sends L E a H U h D z γ t u
  | .rows V => markedSend L V E a H U h D z γ t u

def containsPrincipal (F : TransportLevel) (m K z : PTm n) :=
  match F with
  | .principal => z ≐ K
  | .rows V => le one K ⋏ marksAtLevel V m K z

theorem subst_accepts {m : ℕ} (σ : Fin n → PTm m) (F : TransportLevel) (L : PTm 2)
    (E a H U h D z γ t u : PTm n) :
    (accepts F L E a H U h D z γ t u).subst σ =
      accepts F L (Syn.subst σ E) (Syn.subst σ a) (Syn.subst σ H) (Syn.subst σ U) (Syn.subst σ h)
        (Syn.subst σ D) (Syn.subst σ z) (Syn.subst σ γ) (Syn.subst σ t) (Syn.subst σ u) := by
  cases F <;> simp only [accepts,subst_sends,subst_markedSend]

theorem subst_containsPrincipal {m : ℕ} (σ : Fin n → PTm m) (F : TransportLevel) (r K z : PTm n) :
    (containsPrincipal F r K z).subst σ =
      containsPrincipal F (Syn.subst σ r) (Syn.subst σ K) (Syn.subst σ z) := by
  cases F <;> simp only [containsPrincipal,Fm.subst_eq,Fm.subst_and,subst_le,one,PTm.subst_succ,PTm.subst_zero,subst_marksAtLevel]

variable {F : TransportLevel} {L : PTm 2} {E a C H U h D K z γ δ t u v : PTm n}

theorem accepts_of_sends (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K z)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] accepts F L E a H U h D z γ t u := by
  cases F with
  | principal =>
    change Γ ⊢[PRAAx] sends L E a H U h D z γ t u
    change Γ ⊢[PRAAx] z ≐ K at inc
    ipra_rw [inc] using [subst_sends]
    exact f
  | rows _ => exact marked_of_sends inc.andE₂ inc.andE₁ f

theorem accepts_maximal (f : Γ ⊢[PRAAx] accepts F L E a H U h D z γ t u) :
    Γ ⊢[PRAAx] sends L E a H U h D zero γ t u := by
  cases F with
  | principal => exact sends_maximal f
  | rows _ => exact f.andE₁

theorem accepts_refl (F : TransportLevel) (H z : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] validPoint L (U*h) D t) :
    Γ ⊢[PRAAx] accepts F L E a H U h D z (identityMat (U*h)) t t := by
  cases F with
  | principal => exact sends_refl H z alg f
  | rows V => exact marked_refl V H z alg f

theorem accepts_congr (eq : Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h))
    (f : Γ ⊢[PRAAx] accepts F L E a H U h D z γ t u) :
    Γ ⊢[PRAAx] accepts F L E a H U h D z δ t u := by
  cases F with
  | principal => exact sends_congr eq f
  | rows _ => exact marked_congr eq f

theorem accepts_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (mid : Γ ⊢[PRAAx] validPoint L (U*h) D u)
    (l : Γ ⊢[PRAAx] accepts F L E a H U h D z γ t u)
    (r : Γ ⊢[PRAAx] accepts F L E a H U h D z δ u v) :
    Γ ⊢[PRAAx] accepts F L E a H U h D z (matMul γ δ (U*h) (U*h) (U*h)) t v := by
  cases F with
  | principal => exact sends_mul alg mid l r
  | rows _ => exact marked_mul alg mid l r

theorem accepts_inv (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (f : Γ ⊢[PRAAx] accepts F L E a (basisTraceGram E C h) U h D z γ t u) :
    Γ ⊢[PRAAx] accepts F L E a (basisTraceGram E C h) U h D z (ratInv γ (U*h)) u t := by
  cases F with
  | principal => exact sends_inv b l r f
  | rows _ => exact marked_inv b l r f

#print axioms subst_accepts
#print axioms subst_containsPrincipal
#print axioms accepts_of_sends
#print axioms accepts_maximal
#print axioms accepts_refl
#print axioms accepts_congr
#print axioms accepts_mul
#print axioms accepts_inv

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
