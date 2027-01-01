import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianCofactorSigns
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchFactor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailPermutation

/-! # The sign of the common-row permutation on a pair of branching seeds

A,D denote the smaller and larger target diagrams. B,C are the
corresponding sources. Only the slotwise relation between these
four heights matters for this calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (factor factor_at value)
open GaussianScalarDeterminant (subst_scalarDet)
open GaussianScalarDeterminantLaplace (unitSign unit_sign_congr product_of_signs)
open TerminalFillingMinorAction (subst_minorTable)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d k : PTm n}

def commonRows (A D B C d : PTm n) :=
  let h := fun X => height (entry (Syn.shift X) (var 0))
  Fm.all (lt (var 0) (Syn.shift d) ⟶ commonStep (h A) (h D) (h B) (h C))

ipra_subst commonRows [subst_commonStep,subst_height,subst_entry]

theorem common_at (t : Γ ⊢[PRAAx] commonRows A D B C d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] commonStep (height (entry A k)) (height (entry D k))
      (height (entry B k)) (height (entry C k)) := by
  ipra_elim t at k with [hk] using [commonRows,subst_commonStep,subst_height,subst_entry]

private def rotationBody : PTm 2 :=
  let h := fun X => height (entry X (var 0))
  turns (h (fstT (var 1))) (h (fstT (sndT (var 1)))) (h (sndT (sndT (var 1))))

def rotationCount (A D C d : PTm n) :=
  ap2 (sumF rotationBody) d (pairT A (pairT D C))

ipra_subst rotationCount

private theorem rotationBody_at (A D C k : PTm n) :
    Γ ⊢[PRAAx] inst2 rotationBody k (pairT A (pairT D C)) ≐
      turns (height (entry A k)) (height (entry D k)) (height (entry C k)) := by
  ipra_eval! [rotationBody,subst_turns,subst_height,subst_entry]

theorem rotation_factor (r : Γ ⊢[PRAAx] room A D d)
    (t : Γ ⊢[PRAAx] commonRows A D B C d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] factor D (permutations A d) (newColumns D C d)
      (extend A D (newColumns A B d) d) k ≐
      unitSign (turns (height (entry A k)) (height (entry D k)) (height (entry C k))) := by
  have dim := room_at r hk
  dsimp only [factor]
  ipra_rw [permutations_at A hk,newColumns_at D C hk,extend_at A D _ hk,
    newColumns_at A B hk,dim.andE₁] using [subst_minorTable,subst_scalarDet,subst_selector]
  exact rotation_minor dim.andE₂ (common_at t hk)

theorem rotation_value (r : Γ ⊢[PRAAx] room A D d)
    (t : Γ ⊢[PRAAx] commonRows A D B C d) :
    Γ ⊢[PRAAx] value D (permutations A d) (newColumns D C d)
      (extend A D (newColumns A B d) d) d ≐ unitSign (rotationCount A D C d) := by
  refine product_of_signs _ rotationBody _ _ _ ?_
  ipra_enter [hk] with [r,t] using [subst_room,subst_commonRows,subst_permutations,
    subst_newColumns,subst_extend]
  exact ipra_chain [factor_at _ _ _ _ _,rotation_factor r t hk,
    ← unit_sign_congr (rotationBody_at _ _ _ _)]

#print axioms subst_commonRows
#print axioms common_at
#print axioms subst_rotationCount
#print axioms rotation_factor
#print axioms rotation_value

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
