import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicCoset
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFullIntersection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMeetTransfer

/-! # Reducing each radical rank to disjoint images and smaller ranks -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open PackedRectangle (size subst_size frameTest subst_frameTest nullity_le mul_lt upperPart_lt lowerPart_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open RationalProjectedEnergy (cosetIndex cosetData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b g i j z k : PTm n} {D W : PTm 2}

def disjointAt (D W : PTm 2) (p N b z : PTm n) :=
  let t := monus (Syn.shift N) (Syn.shift b)
  Fm.all (lt (var 0) (Tuple.total (Syn.shift p) (Syn.shift N) one) ⟶
    frameTest (Syn.shift p) t (Syn.shift b)
      (lowerLeft (Syn.shift p) (Syn.shift N) (Syn.shift b) t
        (tupleWord (Syn.shift p) (Syn.shift N) (var 0))) ≐ one ⟶
    cosetSum D W (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift z) (var 0) ≐ scalarZero)

def disjointCosets (D W : PTm 2) (p N z : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (monus (Syn.shift N) (var 0)) ⟶
    disjointAt D W (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift z))

def smallerCosets (D W : PTm 2) (p N k z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ le one (var 0) ⟶ le (var 0) (monus (Syn.shift N) (var 0)) ⟶
    allCosetsZero D W (Syn.shift p) (Syn.shift N) (var 0) (Syn.shift z))

ipra_subst disjointAt [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_frameTest,subst_lowerLeft,
  subst_tupleWord,subst_cosetSum]
ipra_subst disjointCosets [Syn.shift_subst,Syn.subst_shift,subst_disjointAt]
ipra_subst smallerCosets [Syn.shift_subst,Syn.subst_shift,subst_allCosetsZero]

theorem disjointCosets_at (h : Γ ⊢[PRAAx] disjointCosets D W p N z)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b)) :
    Γ ⊢[PRAAx] disjointAt D W p N b z := by
  ipra_elim h at b with [hb,hl] using [disjointCosets,subst_disjointAt]

theorem smallerCosets_at (h : Γ ⊢[PRAAx] smallerCosets D W p N k z)
    (hk : Γ ⊢[PRAAx] lt b k) (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b)) :
    Γ ⊢[PRAAx] allCosetsZero D W p N b z := by
  ipra_elim h at b with [hk,hb,hl] using [smallerCosets,subst_allCosetsZero]

theorem half_down (hl : Γ ⊢[PRAAx] le b (monus N b)) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le a (monus N a) := by
  have h := le_trans hl (Common.monus_le_self _ _)
  have e := (eq_add_of_le (le_trans ha h)).eqTrans (add_comm _ _)
  exact le_of_add_le_add_right (le_congr (.eqRefl _) e (le_trans (add_le_add_right a ha)
    (le_congr (.eqRefl _) (eq_add_of_le h).eqSymm (add_le_add_left b (le_trans ha hl)))))

theorem half_proper (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b)) :
    Γ ⊢[PRAAx] lt b N :=
  le_congr (succ_eq_add_one _).eqSymm (eq_add_of_le (le_trans hl (Common.monus_le_self _ _))).eqSymm
    (add_le_add_left b (le_trans hb hl))

theorem coset_zero_of_full (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (h : Γ ⊢[PRAAx] intersectionDim p N b g ≐ b) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have u := le_trans Common.one_le_two hf.andE₁
  have e := nullity_full hf.andE₁ (mul_lt _ _ _ _ _ u) h
  have r := lowerLeft_zero_triangular hf.andE₁ (eq_add_of_le (le_of_lt (half_proper hb hl)))
    (code_lt _ hf.andE₁ hf.andE₂.andE₁) e
  exact parabolic_coset_zero hf hb (half_proper hb hl) (upperPart_lt _ _ _ _ u)
    (lowerPart_lt _ _ _ _ u) hg r v

theorem coset_zero_of_disjoint (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (d : Γ ⊢[PRAAx] disjointAt D W p N b z)
    (h : Γ ⊢[PRAAx] intersectionDim p N b g ≐ zero) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have ht : Γ ⊢[PRAAx] field p (monus N b) := .andI hf.andE₁ (.andI (le_trans hb hl) hf.andE₂.andE₂)
  have r : Γ ⊢[PRAAx] frameTest p (monus N b) b
      (lowerLeft p N b (monus N b) (tupleWord p N g)) ≐ one :=
    frame_of_nullity_zero ht hl (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) h
  ipra_elim d at g with [hg,r] using [disjointAt,Tuple.subst_total,subst_frameTest,subst_lowerLeft,
    subst_tupleWord,subst_cosetSum]

theorem coset_reduce (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le b (monus N b))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (v : Γ ⊢[PRAAx] components D W p N z)
    (d : Γ ⊢[PRAAx] disjointAt D W p N b z) (ih : Γ ⊢[PRAAx] smallerCosets D W p N b z) :
    Γ ⊢[PRAAx] cosetSum D W p N b z g ≐ scalarZero := by
  have l : Γ ⊢[PRAAx] le (intersectionDim p N b g) b := nullity_le _ _ _ hf.andE₁
  ipra_cases (lt_or_eq_of_le l) as [proper,full] with [hf,hb,hl,hg,v,d,ih]
  · ipra_cases (lt_or_le zero (intersectionDim p N b g)) as [pos,small] with [hf,hb,hl,hg,v,d,ih,proper]
    · exact coset_zero_of_intersection hf hb hl hg v
        (smallerCosets_at ih proper pos (half_down hl (le_of_lt proper)))
    exact coset_zero_of_disjoint hf hb hl hg d (le_antisymm small (zero_le _))
  exact coset_zero_of_full hf hb hl hg v full

#print axioms coset_zero_of_full
#print axioms coset_zero_of_disjoint
#print axioms coset_reduce
#print axioms disjointCosets_at
#print axioms smallerCosets_at
#print axioms half_down
#print axioms half_proper

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
