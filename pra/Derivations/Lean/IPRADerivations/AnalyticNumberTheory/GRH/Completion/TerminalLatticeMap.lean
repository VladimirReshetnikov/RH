import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardChoice

/-! Maps between two local lattices are witnessed by rational integral
coordinate matrices. The ambient action can be a Gaussian matrix,
so polynomial actions and ordinary rational powers share the same law.
Intermediate bases need no determinant or inverse computation. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax)
open TerminalIndexedCompanion (unit unit_column integral_unit)
open TerminalIndexedMatrix (lift same sameRow mul assoc trans refl compose symm lift_product
  subst_lift subst_same subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def carries (p X B L U m : PTm n) :=
  integralMatrix p U m ⋏ same (mul X (lift B m) m) (mul (lift L m) (lift U m) m) m

ipra_subst carries [subst_integralMatrix,subst_same,subst_mul,subst_lift]

def cells (A B m : PTm n) : BFm n := .all m (.all (Syn.shift m)
  (.eq (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0 : PTm (n+1))) (var 0))
    (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0 : PTm (n+1))) (var 0))))

def check (p X B L U m : PTm n) := BFm.and (denominatorSyntax p U m)
  (cells (mul X (lift B m) m) (mul (lift L m) (lift U m) m) m)

theorem check_eq (p X B L U m : PTm n) :
    formula (check p X B L U m) = carries p X B L U m := rfl

theorem change_action {p X Y B L U m : PTm n}
    (e : Γ ⊢[PRAAx] same X Y m) (h : Γ ⊢[PRAAx] carries p Y B L U m) :
    Γ ⊢[PRAAx] carries p X B L U m :=
  .andI h.andE₁ (trans (compose e (refl (lift B m) m)) h.andE₂)

theorem then_map {p X Y B L K U V m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] carries p X B L U m) (k : Γ ⊢[PRAAx] carries p Y L K V m) :
    Γ ⊢[PRAAx] carries p (mul Y X m) B K (product V U m) m := by
  refine .andI (TerminalIndexedLattice.compose _ _ _ _ hp k.andE₁ h.andE₁) ?_
  have a := trans (assoc Y X (lift B m) m) (compose (refl Y m) h.andE₂)
  have b := trans (symm (assoc Y (lift L m) (lift U m) m)) (compose k.andE₂ (refl (lift U m) m))
  have c := trans (assoc (lift K m) (lift V m) (lift U m) m)
    (compose (refl (lift K m) m) (symm (lift_product V U m (Γ := Γ))))
  exact trans (trans a b) c

theorem unit_matrix (m : PTm n) :
    Γ ⊢[PRAAx] same (lift (unit m) m) (diagonal qone m m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [TerminalIndexedCompanion.subst_unit,
    GaussianScalarDiagonalDeterminant.subst_diagonal]
  exact TerminalIndexedColumn.get (unit_column _ _ hj) hi

theorem identity (p B m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] carries p (lift (unit m) m) B B (unit m) m := by
  have e := unit_matrix (Γ := Γ) m
  have a := compose e (refl (lift B m) m)
  have b := TerminalIndexedScale.commute (Γ := Γ) qone (lift B m) m
  have c := compose (refl (lift B m) m) (symm e)
  have d := trans (trans a b) c
  exact .andI (integral_unit p m hp) d

#print axioms check_eq
#print axioms then_map
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMap
