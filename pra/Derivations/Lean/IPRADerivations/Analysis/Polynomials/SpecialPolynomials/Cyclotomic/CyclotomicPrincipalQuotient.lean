import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrincipalLabel
import IPRADerivations.Foundations.FilteredRepresentativeIndex

/-! # Indexing a finite table modulo principal transitions

The number of labels bounds the quotient even when an input table
repeats the same class arbitrarily often. Each index selects the
first retained row of its class. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration

open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalCount (G R A : QBody) (F mask : PTm 2) (N P U K b x : PTm n) :=
  repCount mask (principalKey G R A F) N x (principalArgs x P U K b)

def principalIndex (G R A : QBody) (F mask : PTm 2) (N P U K b x i : PTm n) :=
  repIndex mask (principalKey G R A F) N x (principalArgs x P U K b) i

def principalRow (G R A : QBody) (F mask : PTm 2) (N P U K b x r : PTm n) :=
  repRow mask (principalKey G R A F) N x (principalArgs x P U K b) r

ipra_subst principalCount [subst_repCount,subst_principalArgs]
ipra_subst principalIndex [subst_repIndex,subst_principalArgs]
ipra_subst principalRow [subst_repRow,subst_principalArgs]

theorem principal_count (G R A : QBody) (F mask : PTm 2) (N P U K b x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (principalCount G R A F mask N P U K b x) (principalCapacity P U K b) :=
  representative_count mask _ N _ x _ (principal_key_bounded G R A F mask N P U K b x hk)

theorem principal_index_iff (G R A B : QBody) (F mask : PTm 2) (N T P U K b x i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (s : Γ ⊢[PRAAx] shortPairs G R mask N P U b x)
    (a : Γ ⊢[PRAAx] invertibleActions A B F mask N T P U K x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j x ≐ zero)) :
    let idx := principalIndex G R A F mask N P U K b x
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j) (samePrincipal G R A B F T P U K x i j) := by
  refine (rep_index_iff mask (principalKey G R A F) N x (principalArgs x P U K b)
    i j hi ai hj aj).iffTrans (principal_key_iff G R A B F T P U K b x i j hp hk ?_ ?_ ?_)
  · ipra_elim s at i with [hi,ai] using [shortPairs,onRows,subst_shortPair,subst_inst2]
  · ipra_elim s at j with [hj,aj] using [shortPairs,onRows,subst_shortPair,subst_inst2]
  · ipra_elim a at i with [hi,ai] using [invertibleActions,onRows,subst_invertibleAction,subst_inst2]

def principalQuotient (G R A B : QBody) (F mask : PTm 2) (N T P U K b x i r : PTm n) :=
  let count := principalCount G R A F mask N P U K b x
  let idx := principalIndex G R A F mask N P U K b x
  let j := principalRow G R A F mask N P U K b x r
  (lt i N ⟶ neg (inst2 mask i x ≐ zero) ⟶ lt (idx i) count) ⋏
    (lt r count ⟶ lt j N ⋏ neg (inst2 mask j x ≐ zero) ⋏ idx j ≐ r ⋏
      (lt i N ⟶ neg (inst2 mask i x ≐ zero) ⟶
        Fm.iff (idx i ≐ r) (samePrincipal G R A B F T P U K x i j)))

theorem principal_quotient (G R A B : QBody) (F mask : PTm 2) (N T P U K b x i r : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (s : Γ ⊢[PRAAx] shortPairs G R mask N P U b x)
    (a : Γ ⊢[PRAAx] invertibleActions A B F mask N T P U K x) :
    Γ ⊢[PRAAx] principalQuotient G R A B F mask N T P U K b x i r := by
  let key := principalKey G R A F
  let u := principalArgs x P U K b
  unfold principalQuotient
  refine .andI ?_ ?_
  · ipra_enter [hi,ai]
    exact (rep_index mask key N x u i hi ai).andE₁
  ipra_enter [hr] with [hp,hk,s,a]
  ipra_rcases rep_row mask key N x u r hr as ⟨hj,aj,e⟩
  refine .andI hj (.andI aj (.andI e ?_))
  ipra_enter [hi,ai] with [hp,hk,s,a,hj,aj,e]
  have m := principal_index_iff G R A B F mask N T P U K b x i _ hp hk s a hi ai hj aj
  refine .iffI ?_ ?_
  · ipra_enter [h] with [e,m]
    exact m.iffMp (h.eqTrans e.eqSymm)
  · ipra_enter [h] with [e,m]
    exact (m.iffMpr h).eqTrans e

#print axioms principal_count
#print axioms principal_index_iff
#print axioms principal_quotient

end LeanProofs.IPRA.Analysis.CyclotomicFrame
