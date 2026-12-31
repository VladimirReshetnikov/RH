import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrincipalRefinement

/-! # Principal labels on a table with repetitions

The first part encodes two integral matrices. The second part
records the regular action modulo K. Within the coefficient box,
two labels agree exactly when the integral matrices coincide and
the transition is principal. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open LeanProofs.IPRA.QBody (agrees subst_agrees)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalKey (G R A : QBody) (F : PTm 2) := actionKey A F (shortTag G R)

def principalArgs (x P U K b : PTm n) := actionArgs x P U K (shortArgs x P U b)

def principalCapacity (P U K b : PTm n) :=
  pw (succ (b+b)) (num 4*phi P*(U*U)) * pw K (two*phi P*(U*U))

ipra_subst principalArgs [subst_actionArgs,subst_shortArgs]
ipra_subst principalCapacity [pw,phi]

def samePrincipal (G R A B : QBody) (F : PTm 2) (T P U K x i j : PTm n) :=
  let l := pairT i x
  let r := pairT j x
  (agrees G G (U*U) (phi P) l r ⋏ agrees R R (U*U) (phi P) l r) ⋏
    principal B A F T P U K x i j

ipra_subst samePrincipal [subst_agrees,subst_pairT,phi,subst_principal]

theorem principal_key_iff (G R A B : QBody) (F : PTm 2) (T P U K b x i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (l : Γ ⊢[PRAAx] shortPair G R P U b x i) (r : Γ ⊢[PRAAx] shortPair G R P U b x j)
    (h : Γ ⊢[PRAAx] invertibleAction A B F T P U K x i) :
    let key := principalKey G R A F
    let u := principalArgs x P U K b
    Γ ⊢[PRAAx] Fm.iff (inst2 key i u ≐ inst2 key j u) (samePrincipal G R A B F T P U K x i j) :=
  (action_key_iff A F (shortTag G R) x P U K (shortArgs x P U b) i j hp hk).iffTrans
    (.iffAnd (short_tag_iff G R P U x b i j l r) (principal_iff A B F T P U K x i j h).iffSymm)

theorem principal_key_bounded (G R A : QBody) (F mask : PTm 2) (N P U K b x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] boundedVia mask (principalKey G R A F) N (principalCapacity P U K b) x
      (principalArgs x P U K b) :=
  action_key_bounded A F mask (shortTag G R) N _ P U K x _ hk (short_tag_bounded G R mask N P U b x)

#print axioms principal_key_iff
#print axioms principal_key_bounded

end LeanProofs.IPRA.Analysis.CyclotomicFrame
