import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationTrial
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnPairWords
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Search for the least pair of residue columns passing the three tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open RationalLatticeBox (pairCount pairFirst pairSecond subst_pairCount subst_pairFirst subst_pairSecond)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d A m j : PTm n}

private def trialPair : BFm 6 :=
  let M := (var 5 : PTm 6)
  presentationSyntax (var 1) (var 2) (var 3) (var 4) M
    (pairFirst (var 3) (M*M) (var 0)) (pairSecond (var 3) (M*M) (var 0))

def presentationIndex (E e d A m : PTm n) :=
  leastAt trialPair (pairCount d (m*m)) ![E,e,d,A,m]

theorem subst_presentationIndex {r : ℕ} (σ : Fin n → PTm r) (E e d A m : PTm n) :
    Syn.subst σ (presentationIndex E e d A m) =
      presentationIndex (Syn.subst σ E) (Syn.subst σ e) (Syn.subst σ d) (Syn.subst σ A) (Syn.subst σ m) := by
  simp only [presentationIndex,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_pairCount,PTm.subst_mul]
  congr 2
  funext i
  fin_cases i <;> rfl

def presentationFound (E e d A m : PTm n) := lt (presentationIndex E e d A m) (pairCount d (m*m))
def presentationX (E e d A m : PTm n) := pairFirst d (m*m) (presentationIndex E e d A m)
def presentationY (E e d A m : PTm n) := pairSecond d (m*m) (presentationIndex E e d A m)

ipra_subst presentationFound [subst_lt,subst_presentationIndex,subst_pairCount]
ipra_subst presentationX [subst_pairFirst,subst_presentationIndex]
ipra_subst presentationY [subst_pairSecond,subst_presentationIndex]

private theorem trial_pair_at (E e d A m j : PTm n) :
    (formula trialPair).subst (Fin.cons j ![E,e,d,A,m]) =
      presentationTrial E e d A m (pairFirst d (m*m) j) (pairSecond d (m*m) j) := by
  simp only [trialPair,presentation_formula,subst_presentationTrial,subst_pairFirst,subst_pairSecond,PTm.subst_mul]
  rfl

theorem presentation_found (bound : Γ ⊢[PRAAx] lt j (pairCount d (m*m)))
    (hit : Γ ⊢[PRAAx] presentationTrial E e d A m (pairFirst d (m*m) j) (pairSecond d (m*m) j)) :
    Γ ⊢[PRAAx] presentationFound E e d A m := by
  rw [← trial_pair_at] at hit
  exact lt_of_le_of_lt (leastAt_le trialPair _ ![E,e,d,A,m] hit) bound

theorem presentation_found_trial (ok : Γ ⊢[PRAAx] presentationFound E e d A m) :
    Γ ⊢[PRAAx] presentationTrial E e d A m (presentationX E e d A m) (presentationY E e d A m) := by
  have hit := leastAt_hit trialPair (pairCount d (m*m)) ![E,e,d,A,m] ok
  rw [trial_pair_at] at hit
  exact hit

#print axioms subst_presentationFound
#print axioms subst_presentationX
#print axioms subst_presentationY

#print axioms subst_presentationIndex
#print axioms presentation_found
#print axioms presentation_found_trial

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
