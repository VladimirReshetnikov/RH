import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointQuotient
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelPoints

/-! # Distinct level classes of retained frames

Compare the points from the bounded cover and pull their class
indices back to the original rows. A class representative is
an actual retained row of the input table. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalDoubleCoset
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exactCount (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x : PTm n) :=
  pointCount F L (pointProgram Y L mask) (levelCount Y L mask N E C P U D b K x)
    E a C U (two*phi P) D c w (levelArgs N E C P U D b K x)

def exactIndex (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x i : PTm n) :=
  pointIndex F L (pointProgram Y L mask) (levelCount Y L mask N E C P U D b K x)
    E a C U (two*phi P) D c w (levelArgs N E C P U D b K x)
    (levelIndex Y L mask N E C P U D b K x i)

def exactRow (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x r : PTm n) :=
  levelRow Y L mask N E C P U D b K x <|
    pointRow F L (pointProgram Y L mask) (levelCount Y L mask N E C P U D b K x)
      E a C U (two*phi P) D c w (levelArgs N E C P U D b K x) r

ipra_subst exactCount [subst_pointCount,subst_levelCount,subst_levelArgs,phi]
ipra_subst exactIndex [subst_pointIndex,subst_levelCount,subst_levelArgs,subst_levelIndex,phi]
ipra_subst exactRow [subst_pointRow,subst_levelCount,subst_levelArgs,subst_levelRow,phi]

variable {F : TransportLevel} {Y L mask : PTm 2} {N E a C P U D R b K c w x i j r : PTm n}

theorem exact_count (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x : PTm n) :
    Γ ⊢[PRAAx] le (exactCount F Y L mask N E a C P U D b K c w x)
      (levelCount Y L mask N E C P U D b K x) :=
  point_count F _ _ _ _ _ _ _ _ _ _ _ _

theorem exact_row (hr : Γ ⊢[PRAAx] lt r (exactCount F Y L mask N E a C P U D b K c w x)) :
    let i := exactRow F Y L mask N E a C P U D b K c w x r
    Γ ⊢[PRAAx] lt i N ⋏ neg (inst2 mask i (classArgs E C P U D x) ≐ zero) ⋏
      exactIndex F Y L mask N E a C P U D b K c w x i ≐ r := by
  unfold exactCount at hr
  have p := point_row hr
  have l := level_row Y L mask N E C P U D b K x _ p.andE₁
  refine .andI l.andE₁ (.andI l.andE₂.andE₁ ?_)
  unfold exactIndex exactRow
  ipra_rw [l.andE₂.andE₂] using [subst_pointIndex,subst_levelCount,subst_levelArgs,phi]
  exact p.andE₂

theorem exact_index (F : TransportLevel) (c : PTm n)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C (two*phi P)) (two*phi P) ≐ natCode w)
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (l : Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x i) :
    Γ ⊢[PRAAx] lt (exactIndex F Y L mask N E a C P U D b K c w x i)
      (exactCount F Y L mask N E a C P U D b K c w x) :=
  point_index F c o tr (level_points b K t) l.andE₁

theorem exact_index_iff
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*(two*phi P)) K c)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C (two*phi P)) (two*phi P) ≐ natCode w)
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero))
    (l : Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x i)
    (r : Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x j) :
    let idx := exactIndex F Y L mask N E a C P U D b K c w x
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j) (samePointClass F L E a C P U D c x i j) := by
  have e := point_index_iff F c o tr (level_points b K t) l.andE₁ r.andE₁
  let idx := levelIndex Y L mask N E C P U D b K x
  ipra_rw [point_program_at Y L mask N E C P U D b K x (idx i),
    point_program_at Y L mask N E C P U D b K x (idx j)] at e using
    [Fm.iff,subst_equivalentAt,subst_basisTraceGram,subst_pointIndex,subst_levelCount,
      subst_levelIndex,subst_levelArgs,subst_inst2,subst_pointData,phi]
  exact e.iffTrans (picked_iff inc o t hi ai hj aj l r).iffSymm

#print axioms exact_count
#print axioms exact_row
#print axioms exact_index
#print axioms exact_index_iff

end LeanProofs.IPRA.Analysis.CyclotomicFrame
