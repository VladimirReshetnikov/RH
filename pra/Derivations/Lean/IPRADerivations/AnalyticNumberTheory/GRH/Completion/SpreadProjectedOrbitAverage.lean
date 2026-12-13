import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitRemainder

/-! Average the Bessel discrepancy over an arbitrary nonempty family of subgroup elements. The total normalized squared remainder controls the identity Gram defect at exactly the same price per element. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadGramError (deviation subst_deviation)
open SpreadMatrixCompression (energy subst_energy)
open SpreadMatrixTrace (same subst_same)
open SpreadRepeatedEnergy (translated copies_of_translated cancel subst_flattened)
open SpreadLevelScale (halfError)
open SpreadRamifiedBudget (accuracy)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadTranslatedTable (translate subst_translate)
open SpreadLinkYoung (deviation_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blocks (A U : PTm 2) (C J d a z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    let V := inst2 U (var 0) (Syn.shift z)
    let L := Syn.shift d
    isometry V L ⋏ same (inst2 A (var 0) (Syn.shift a)) (rightMap V (Syn.shift C) L L L) L L)
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

def average (A U : PTm 2) (J d b t a z : PTm n) :=
  positive (qsub (naturalPoint (J*d)) (energy (remainders A U J d b t a z) J (d*d)))
ipra_subst average

theorem translated_rows (A U : PTm 2) (C J d b t a z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blocks A U C J d a z) :
    Γ ⊢[PRAAx] translated U (remainders A U J d b t a z) (deviation C d b t) J d z := by
  unfold translated
  ipra_enter [hg] with [hd] using [subst_isometry,subst_flattened,subst_rightMap,
    subst_remainders,subst_deviation,subst_inst2]
  have f := h.allOpen.wk.impE hg
  exact .andI f.andE₁ (remainder_row A U _ _ _ _ _ _ _ _ hd hg f.andE₂)

theorem gram_of_average (A U : PTm 2) (C J d b t a z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] blocks A U C J d a z) (cap : Γ ⊢[PRAAx] average A U J d b t a z) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy (deviation C d b t) d d)) :=
  cancel _ _ _ _ _ hj (copies_of_translated U _ _ _ _ _ hd
    (translated_rows A U C J d b t a z hd h)) cap

def second (A U : PTm 2) (J d b a z : PTm n) :=
  average A U J d (accuracy b*accuracy b) (halfError b+halfError b) a z
ipra_subst second [accuracy,halfError]

theorem identity_of_second (S : PTm 3) (A U : PTm 2) (M J d y b a z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] blocks A U (gram (translate S M d zero y) M d) J d a z)
    (cap : Γ ⊢[PRAAx] second A U J d b a z) :
    Γ ⊢[PRAAx] deviation_test S M d y b :=
  gram_of_average A U _ _ _ _ _ _ _ hd hj h cap

#print axioms translated_rows
#print axioms gram_of_average
#print axioms identity_of_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
