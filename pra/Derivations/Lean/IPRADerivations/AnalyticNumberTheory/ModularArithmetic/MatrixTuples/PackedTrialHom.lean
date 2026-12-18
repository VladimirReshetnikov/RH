import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPrograms
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPivotComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartCount

/-! # From successful trials to intertwiners of the triangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m d t k T D X B w z y i A : PTm n}
variable {U S E : PTm 2}

def liftTest (U S : PTm 2) := trial false upperLeft (lowerMap U S) upperRight

def liftArgs (p m d t k D B X w z : PTm n) := trials p m d t X k (mapData p m d t D B w z)

ipra_subst liftArgs [subst_trials,subst_mapData]

theorem liftTest_at (U S : PTm 2) (p m d t k D B X w z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftTest U S) i (liftArgs p m d t k D B X w z) ≐
      eqb (left p m t d X (mul p m m d D (transpose p d m i)) (lower U S p m d t k i w z))
        (mul p m d d (transpose p d m i) B) := by
  refine (trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact Common.congrEqb (add_eq _ _ _ (upperLeft_at _ _ _ _ _ _ _ _) (mul_eq _ _ _ _ (.eqRefl _)
    (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _))) (upperRight_at _ _ _ _ _ _ _ _)

theorem homTest_of_mul (h : Γ ⊢[PRAAx] mul p N N d T A ≐ mul p N d d A B) :
    Γ ⊢[PRAAx] neg (inst2 homTest A (homData p N d T B) ≐ zero) := by
  have e := (homTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq h)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem mul_of_homTest (h : Γ ⊢[PRAAx] neg (inst2 homTest A (homData p N d T B) ≐ zero)) :
    Γ ⊢[PRAAx] mul p N N d T A ≐ mul p N d d A B :=
  eq_of_eqb_ne (.impI (h.wk.impE ((homTest_at _ _ _ _ _ _).eqTrans .hyp0)))

theorem liftTest_hom (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d k))
    (hit : Γ ⊢[PRAAx] neg (inst2 (liftTest U S) i (liftArgs p m d t k D B X w z) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 homTest (assembleLift U S p m d t k i w z)
      (homData p N d (triangular p N m t D X T) B) ≐ zero) := by
  refine homTest_of_mul (triangular_intertwines hp hn ?_ (parametrizes_candidate hp h hi).andE₁)
  exact eq_of_eqb_ne (.impI (hit.wk.impE ((liftTest_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans .hyp0)))

theorem hom_liftTest (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] neg (inst2 homTest (assembleLift U S p m d t k i w z)
      (homData p N d (triangular p N m t D X T) B) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (liftTest U S) i (liftArgs p m d t k D B X w z) ≐ zero) := by
  have a := (triangular_components hp hn (mul_of_homTest h)).andE₁
  have e := (liftTest_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (eqb_of_eq a)
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem hom_index (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y)
    (ha : Γ ⊢[PRAAx] lt A (size p N d))
    (ok : Γ ⊢[PRAAx] neg (inst2 homTest A (homData p N d (triangular p N m t D X T) B) ≐ zero)) :
    let i := indexLift E p m d t A y
    Γ ⊢[PRAAx] lt i (candidates p m d k) ⋏ assembleLift U S p m d t k i w z ≐ A := by
  have e := vertical_parts hp hn ha
  have b := mul_of_homTest ok
  have v := (triangular_components hp hn ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans
    (b.eqTrans (mul_eq _ _ _ _ e (.eqRefl _)).eqSymm))).andE₂
  have r := assemble_index hp h (upperPart_lt m t d A hp) (lowerPart_lt _ _ _ _ hp) v
  ipra_rw [e] at r using [subst_indexLift,subst_assembleLift]
  exact r

#print axioms liftTest_hom
#print axioms hom_liftTest
#print axioms hom_index

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
