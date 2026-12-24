import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # The least address representing a full ideal

The search tests an address for admission before comparing its lattice
with the input. The short member of the input supplies a passing address
strictly below the search limit. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open RationalLevelResidue (addressLimit subst_addressLimit subst_candidate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B i j : PTm n}

def classLimit (d D : PTm n) := addressLimit (shortBound d D) d
def classBasis (d D j : PTm n) := RationalLevelResidue.candidate (shortBound d D) d j

ipra_subst classLimit [subst_addressLimit,subst_shortBound]
ipra_subst classBasis [subst_candidate,subst_shortBound]

def represents (E e d D A j : PTm n) :=
  (idealBit E d D j ≐ one) ⋏ (homothetyBit E e d D A (classBasis d D j) ≐ one)

ipra_subst represents [subst_idealBit,subst_homothetyBit,subst_classBasis]

private def test : BFm 6 :=
  .and (.eq (idealBit (var 1) (var 3) (var 4) (var 0)) one)
    (.eq (homothetyBit (var 1) (var 2) (var 3) (var 4) (var 5)
      (classBasis (var 3) (var 4) (var 0))) one)

def classIndex (E e d D A : PTm n) := leastAt test (classLimit d D) ![E,e,d,D,A]

theorem subst_classIndex {m : ℕ} (σ : Fin n → PTm m) (E e d D A : PTm n) :
    Syn.subst σ (classIndex E e d D A) =
      classIndex (Syn.subst σ E) (Syn.subst σ e) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ A) := by
  simp only [classIndex,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_classLimit]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem test_at (E e d D A j : PTm n) :
    (formula test).subst (Fin.cons j ![E,e,d,D,A]) = represents E e d D A j := by
  change (represents (var 1) (var 2) (var 3) (var 4) (var 5) (var 0) : Fm PTm 6).subst _ = _
  rw [subst_represents]
  rfl

theorem classIndex_le (hit : Γ ⊢[PRAAx] represents E e d D A j) :
    Γ ⊢[PRAAx] le (classIndex E e d D A) j := by
  rw [← test_at] at hit
  exact leastAt_le test (classLimit d D) ![E,e,d,D,A] hit

theorem classIndex_spec (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) :
    let i := classIndex E e d D A
    Γ ⊢[PRAAx] lt i (classLimit d D) ⋏ represents E e d D A i := by
  have cover := ideal_list ord.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₁
    a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ a.andE₂.andE₂
  ipra_rcases cover as ⟨lt,hit,live,pos,span⟩
  have ok := equivalent_of_span ord a (fullIdeal_of_entry hit) pos live span
  have found : Γ ⊢[PRAAx] represents E e d D A (idealAddress E d D A) := .andI hit ok
  have bound := lt_of_le_of_lt (classIndex_le found) lt
  have h := leastAt_hit test (classLimit d D) ![E,e,d,D,A] bound
  rw [test_at] at h
  exact .andI bound h

#print axioms subst_classLimit
#print axioms subst_classBasis
#print axioms subst_represents
#print axioms subst_classIndex
#print axioms classIndex_le
#print axioms classIndex_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
