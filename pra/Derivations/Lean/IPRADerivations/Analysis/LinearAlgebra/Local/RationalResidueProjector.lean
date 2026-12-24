import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenComplement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSelector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSeparation

/-! # Recognizing projectors by residue rows

A family of rows admitting a left inverse modulo p detects zero
products. Each row may kill either factor, provided that in the
second case the first factor acts on the row by a scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_add integer_identity integer_neg integral_of_integer)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_matMul_right peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (actsLeft subst_actsLeft modAt rowsDivisible separate_rows actsLeft_id actsLeft_difference actsLeft_complement
  row_kills_factor row_preserves_zero)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg inRegAlg_id inRegAlg_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B L m s E e a : PTm n}

def complement (A m : PTm n) := matSub (identityMat m) A m m
ipra_subst complement [subst_matSub,subst_identityMat]

def orthogonal (p A B m : PTm n) := peDivRect p one (matMul A B m m m) m m
ipra_subst orthogonal [subst_peDivRect,subst_matMul]

def projects (p A m : PTm n) := orthogonal p (complement A m) A m
ipra_subst projects [subst_orthogonal,subst_complement]

theorem complement_integer (ia : Γ ⊢[PRAAx] integerRect A m m) :
    Γ ⊢[PRAAx] integerRect (complement A m) m m :=
  integer_add (integer_identity _) (integer_neg ia)

theorem complement_regular (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m A) :
    Γ ⊢[PRAAx] inRegAlg E e m (complement A m) :=
  inRegAlg_sub (inRegAlg_id _ _ _ alg) reg

theorem kills_left (hp : Γ ⊢[PRAAx] prime p) (ib : Γ ⊢[PRAAx] integerRect B m m)
    (kill : Γ ⊢[PRAAx] peDivRect p one (matMul L A s m m) s m) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L (matMul A B m m m) s m m) s m :=
  peDivRect_congr_matEq hp (matEq_symm (matMul_assoc L A B s m m m))
    (peDivRect_matMul_right hp kill (integral_of_integer hp ib))

theorem kills_right (hp : Γ ⊢[PRAAx] prime p) (ib : Γ ⊢[PRAAx] integerRect B m m)
    (act : Γ ⊢[PRAAx] actsLeft p one A L m s a)
    (kill : Γ ⊢[PRAAx] peDivRect p one (matMul L B s m m) s m) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L (matMul A B m m m) s m m) s m :=
  row_preserves_zero hp act (integral_of_integer hp ib) kill

theorem kills_complement (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] actsLeft p one A L m s one) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L (complement A m) s m m) s m :=
  actsLeft_difference hp (actsLeft_id _ _ _ _ hp) act

theorem projects_row (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integerRect A m m)
    (il : Γ ⊢[PRAAx] integralRect p L s m)
    (act : Γ ⊢[PRAAx] actsLeft p one A L m s zero ⋎ actsLeft p one A L m s one) :
    Γ ⊢[PRAAx] peDivRect p one (matMul L (matMul (complement A m) A m m m) s m m) s m := by
  ipra_cases act as [off,on] with [hp,ia,il]
  · exact kills_right hp ia (actsLeft_complement hp (add_zero one) off)
      (row_kills_factor hp il off (rem_zero _))
  · exact kills_left hp ia (kills_complement hp on)

def binaryRow (p A L m : PTm n) :=
  peDivRect p one L one m ⋎ (integralRect p L one m ⋏
    (actsLeft p one A L m one zero ⋎ actsLeft p one A L m one one))

ipra_subst binaryRow [subst_peDivRect,subst_integralRect,subst_actsLeft]

theorem projects_of_rows {R H N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integerRect A m m) (ir : Γ ⊢[PRAAx] integralRect p R m N)
    (inv : Γ ⊢[PRAAx] modAt p one (matMul R H m N m) (identityMat m) m m)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      binaryRow (Syn.shift p) (Syn.shift A)
        (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (Syn.shift m))) :
    Γ ⊢[PRAAx] projects p A m := by
  unfold projects orthogonal
  refine separate_rows hp ir inv ?_
  unfold rowsDivisible
  ipra_enter [hi] with [hp,ia] using [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
    subst_integerRect,subst_peDivRect,subst_matMul,subst_nextRow,subst_complement]
  have row := rows.allOpen.wk.impE hi
  unfold binaryRow at row
  ipra_cases row as [off,on] with [hp,ia]
  · exact peDivRect_matMul_right hp off
      (integral_of_integer hp (integer_mul (complement_integer ia) ia))
  · exact projects_row hp ia on.andE₁ on.andE₂

#print axioms subst_binaryRow
#print axioms projects_of_rows
#print axioms subst_complement
#print axioms subst_orthogonal
#print axioms subst_projects
#print axioms complement_integer
#print axioms complement_regular
#print axioms kills_left
#print axioms kills_right
#print axioms kills_complement
#print axioms projects_row

end LeanProofs.IPRA.Analysis.RationalResidueProjector
