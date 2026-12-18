import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTrialHom

/-! # Counting a space of intertwiners by a split spanning list -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (retractsVia rank_eq_via keepsAll rank_of_all)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k w z T B y : PTm n}
variable {U S R E : PTm 2}

private theorem key_kept (i : PTm n) : Γ ⊢[PRAAx] neg (inst2 one i zero ≐ zero) := by
  have e : inst2 one i zero = (one : PTm n) := by simp [inst2,one]
  rw [e]
  exact .impI (one_ne_zero _ .hyp0)

theorem hom_enumerate (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] parametrizesHom U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] retractsVia one homTest (lowerMap U S) E (size p d k) (size p t d)
      zero (homData p t d T B) (pairT k (mapData p zero d t zero zero w z)) y := by
  unfold retractsVia
  ipra_enter [hi,_ok] with [hp,h] using [subst_parametrizesHom,subst_size,subst_mapData,subst_homData]
  ipra_scope i sh Δ shifting [p,d,t,w,z,k]
  have e := lowerMap_at (Γ := Δ) U S p' zero d' t' zero zero w' z' k' i
  have a := parametrizesHom_at h hi
  have ok := homTest_of_mul a.andE₁
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (lower_lt _ _ _ _ _ _ _ _ _ hp))
    (.andI (.impI (ok.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0)))
      ((congrInst2 _ e (.eqRefl _)).eqTrans a.andE₂))

theorem hom_retract (h : Γ ⊢[PRAAx] spansHom U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] retractsVia homTest one E (lowerMap U S) (size p t d) (size p d k)
      (homData p t d T B) zero y (pairT k (mapData p zero d t zero zero w z)) := by
  unfold retractsVia
  ipra_enter [ha,ok] with [h] using [subst_spansHom,subst_size,subst_mapData,subst_homData]
  have a := spansHom_at h ha (mul_of_homTest ok)
  exact .andI a.andE₁ (.andI (key_kept _) ((lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans a.andE₂))

theorem homCount_of_coordinates (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCoordinates U S E p d t k T B w z y) :
    Γ ⊢[PRAAx] homCount p t d T B ≐ pw (pw p d) k := by
  have all : Γ ⊢[PRAAx] keepsAll one (size p d k) zero := by
    unfold keepsAll
    ipra_enter [_hi]
    exact key_kept _
  exact (homCount_rank _ _ _ _ _).eqTrans ((rank_eq_via (hom_retract h.andE₂)
    (hom_enumerate hp h.andE₁)).eqTrans (rank_of_all all (le_refl _)))

theorem homCount_of_splitBasis (hp : Γ ⊢[PRAAx] le two p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (h : Γ ⊢[PRAAx] splitBasis U S R p d t k T B w z y) :
    Γ ⊢[PRAAx] homCount p t d T B ≐ pw (pw p d) k :=
  homCount_of_coordinates (le_trans Common.one_le_two hp) (coordinates_of_splitBasis hp hc h)

#print axioms homCount_of_splitBasis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
