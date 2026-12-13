import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRectangle

/-! The signed partial sums themselves satisfy the four-address Plücker identity, uniformly in the common cutoff rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPlucker

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityModes (columnF column column_name)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF rectangle determinantF determinantData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_cross (f g : PR 2) (a b c d x y z w : PTm n)
    (ha : Γ ⊢[PRAAx] crossEquivalent f g a x) (hb : Γ ⊢[PRAAx] crossEquivalent f g b y)
    (hc : Γ ⊢[PRAAx] crossEquivalent f g c z) (hd : Γ ⊢[PRAAx] crossEquivalent f g d w) :
    Γ ⊢[PRAAx] crossEquivalent (minorF f f) (minorF g g) (minor f f a b c d) (minor g g x y z w) :=
  NameTactics.add_cross (NameTactics.multiply_cross ha hd)
    (NameTactics.negative_cross (NameTactics.multiply_cross hc hb))

def relation (B d L M N K : PTm n) (a b r s t u v w : ZT n) :=
  let F := rectangleF
  let P := rectangle B d L M N K
  crossEquivalent (multiplyF F F) (minorF F F)
    (multiplyData F F (P a b r s) (P t u v w))
    (minor F F (P a b v w) (P t u a b) (P r s v w) (P t u r s))

theorem identity (B d L M N K : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] relation B d L M N K a b r s t u v w := by
  have read (x y p q : ZT n) :=
    TerminalVacuumJacobiSigmaParityRectangle.sum B d L M N K x y p q hB hd
  have left := NameTactics.multiply_cross (read a b r s) (read t u v w)
  have right := minor_cross _ _ _ _ _ _ _ _ _ _ (read a b v w) (read t u a b) (read r s v w) (read t u r s)
  have even (x y : ZT n) := column_name false B d L N x y hB hd
  have odd (x y : ZT n) := column_name true B d M K x y hB hd
  have p := TerminalVacuumJacobiSigmaParityMinor.plucker (columnF false) (columnF true) _ _ _ _ _ _ _ _
    (even a b) (odd a b) (even r s) (odd r s) (even t u) (odd t u) (even v w) (odd v w)
  exact cross_trans _ _ _ _ _ _ left (cross_trans _ _ _ _ _ _ p (cross_symm _ _ _ _ right))

theorem result (B d L M N K : PTm n) (a b r s t u v w : ZT n) :
    Γ ⊢[PRAAx] (le one B ⋏ le (num 5) d) ⟶ relation B d L M N K a b r s t u v w :=
  .impI (identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 22
    ((le one (var 0) ⋏ le (num 5) (var 1)) ⟶
      relation (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        ⟨var 6,var 7⟩ ⟨var 8,var 9⟩ ⟨var 10,var 11⟩ ⟨var 12,var 13⟩
        ⟨var 14,var 15⟩ ⟨var 16,var 17⟩ ⟨var 18,var 19⟩ ⟨var 20,var 21⟩) :=
  closeUniv 22 (result _ _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms minor_cross
#print axioms identity
#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPlucker
