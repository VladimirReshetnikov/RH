import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceCombination

/-! One array for the interchange of matrix coordinates
and equation indices. A Boolean parameter selects left or
right multiplication by X. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def act (left : Bool) (Y X d : PTm n) :=
  if left then rightMap X Y d d d else rightMap Y X d d d

def arg (left : Bool) (Y X i j : PTm n) :=
  if left then scalarData X Y i j else scalarData Y X i j

def moved (left : Bool) (T : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  act left (inst2 T (var 0) (sndT (var 1))) (fstT u) (sndT u)

def panel (left : Bool) (T W : PTm 2) : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  let z := sndT v
  qmul (inst2 W (var 1) z) (inst2 scalarBody (var 0)
    (arg left (inst2 T (var 1) z) (fstT (fstT v)) (fstT u) (sndT u)))

theorem subst_act {m : ℕ} (σ : Fin n → PTm m) (left : Bool) (Y X d : PTm n) :
    Syn.subst σ (act left Y X d) = act left (Syn.subst σ Y) (Syn.subst σ X) (Syn.subst σ d) := by
  cases left <;> simp [act,subst_rightMap]

theorem subst_arg {m : ℕ} (σ : Fin n → PTm m) (left : Bool) (Y X i j : PTm n) :
    Syn.subst σ (arg left Y X i j) =
      arg left (Syn.subst σ Y) (Syn.subst σ X) (Syn.subst σ i) (Syn.subst σ j) := by
  cases left <;> simp [arg,subst_scalarData]

theorem congr_act (left : Bool) {Y Y' X X' d d' : PTm n}
    (a : Γ ⊢[PRAAx] Y ≐ Y') (b : Γ ⊢[PRAAx] X ≐ X') (c : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] act left Y X d ≐ act left Y' X' d' := by
  ipra_rw [a,b,c] using [subst_act]

theorem congr_arg (left : Bool) {Y Y' X X' i i' j j' : PTm n}
    (a : Γ ⊢[PRAAx] Y ≐ Y') (b : Γ ⊢[PRAAx] X ≐ X') (c : Γ ⊢[PRAAx] i ≐ i')
    (d : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] arg left Y X i j ≐ arg left Y' X' i' j' := by
  ipra_rw [a,b,c,d] using [subst_arg]

theorem moved_at (left : Bool) (T : PTm 2) (ℓ X d z : PTm n) :
    Γ ⊢[PRAAx] inst2 (moved left T) ℓ (grid X d z) ≐ act left (inst2 T ℓ z) X d := by
  change Γ ⊢[PRAAx] Syn.subst ![ℓ,grid X d z] (moved left T) ≐ _
  simp only [moved,grid,subst_inst2,subst_act,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (pairT X d) z
  exact congr_act _ (congrInst2 _ (.eqRefl _) (snd_pair _ _))
    ((congrFst h).eqTrans (fst_pair _ _)) ((congrSnd h).eqTrans (snd_pair _ _))

theorem panel_at (left : Bool) (T W : PTm 2) (k ℓ i j X d z : PTm n) :
    Γ ⊢[PRAAx] inst3 (panel left T W) k ℓ (pos i j (grid X d z)) ≐
      qmul (inst2 W ℓ z) (inst2 scalarBody k (arg left (inst2 T ℓ z) X i j)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k,ℓ,pos i j (grid X d z)] (panel left T W) ≐ _
  simp only [panel,pos,grid,subst_inst2,subst_arg,subst_qmul,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have h := fst_pair (Γ := Γ) (pairT i j) (grid X d z)
  have a := snd_pair (Γ := Γ) (pairT i j) (grid X d z)
  have u := (congrSnd a).eqTrans (snd_pair _ _)
  have v := (congrFst ((congrFst a).eqTrans (fst_pair _ _))).eqTrans (fst_pair _ _)
  exact qmul_congr (congrInst2 _ (.eqRefl _) u)
    (congrInst2 _ (.eqRefl _) (congr_arg _ (congrInst2 _ (.eqRefl _) u) v
      ((congrFst h).eqTrans (fst_pair _ _)) ((congrSnd h).eqTrans (snd_pair _ _))))

theorem evaluate (left : Bool) (Y X d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (act left Y X d) i j ≐ sum scalarBody d (arg left Y X i j) := by
  cases left <;> exact right_map_cell _ _ _ _ _ _ _ hi hj

#print axioms evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
