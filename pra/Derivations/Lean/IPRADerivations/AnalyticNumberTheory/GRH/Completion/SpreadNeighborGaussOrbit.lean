import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTransport

/-! For an intercept I(i) with constant first difference α in
direction u, the column sums of F(I(i)+jα mod q) do not depend
on j. No invertibility of α modulo q is used. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (I : PTm 2) (q d u α x : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶
    (rem (inst2 I (vector (Syn.shift q) (Syn.shift d) one (var 0) (Syn.shift u)) (Syn.shift x))
      (Syn.shift q) ≐ rem (inst2 I (var 0) (Syn.shift x)+Syn.shift α) (Syn.shift q)))

def orbitData (q α x y : PTm n) := pairT (pairT q α) (pairT x y)

def sample (I F : PTm 2) (q α i j x y : PTm n) :=
  inst2 F (rem (inst2 I i x+j*α) q) y

def table (I F : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  sample I F (fstT a) (sndT a) (var 0) (var 1) (fstT b) (sndT b)

def column (I F : PTm 2) (q d α j x y : PTm n) :=
  ap2 (sumF (colB (table I F))) (pw q d) (pairT j (orbitData q α x y))

ipra_subst slope [subst_vector,Syn.subst_shift,Syn.shift_subst]
ipra_subst orbitData
ipra_subst sample
ipra_subst column [subst_orbitData]

theorem table_at (I F : PTm 2) (q α i j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (table I F) i j (orbitData q α x y) ≐ sample I F q α i j x y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,orbitData q α x y] (table I F) ≐ _
  simp only [table,orbitData,subst_sample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_rw* [fst_pair,snd_pair] using [subst_sample]

theorem column_at (I F : PTm 2) (q α i j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (table I F)) i (pairT j (orbitData q α x y)) ≐
      sample I F q α i j x y := by
  rw [inst2_colB]
  exact (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (table_at _ _ _ _ _ _ _ _)

theorem advance (I F : PTm 2) (q α i k j x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] rem (inst2 I k x) q ≐ rem (inst2 I i x+α) q) :
    Γ ⊢[PRAAx] sample I F q α i (succ j) x y ≐ sample I F q α k j x y := by
  refine congrInst2 F ?_ (.eqRefl _)
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    (rem_add_congr (Common.pos_of_two_le hq) h.eqSymm (.eqRefl _))

theorem next_column (I F : PTm 2) (q d u α j x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] slope I q d u α x) :
    Γ ⊢[PRAAx] column I F q d α (succ j) x y ≐ column I F q d α j x y := by
  refine transport (colB (table I F)) (colB (table I F)) q d u _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_orbitData,subst_vector]
  refine (column_at I F _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (column_at I F _ _ _ _ _ _).eqSymm)
  exact advance I F _ _ _ _ _ _ _ hq (h.allOpen.wk.impE hi)

theorem columns_equal (I F : PTm 2) (q d u α j x y : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] slope I q d u α x) :
    Γ ⊢[PRAAx] column I F q d α j x y ≐ column I F q d α zero x y := by
  ipra_binduct j using [subst_column]
  · exact .eqRefl _
  · ipra_step [ih] with [hq,h] using [subst_slope,subst_column]
    exact (next_column _ _ _ _ _ _ _ _ _ hq h).eqTrans ih

#print axioms columns_equal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
