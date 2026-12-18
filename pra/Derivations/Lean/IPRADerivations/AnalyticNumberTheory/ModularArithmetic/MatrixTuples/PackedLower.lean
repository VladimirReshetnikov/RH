import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSumLinear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranslations

/-! # The lower component as a linear combination of a list of maps

After the first m columns, each candidate column gives a scalar.
The h-th scalar acts on the right of the h-th generator U(h). -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d j k i : PTm n}

def lowerTerm (U T : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let p := fstT (fstT a)
  let m := sndT (fstT a)
  let d := fstT (sndT a)
  let t := sndT (sndT a)
  mul p t d d (inst2 U (var 0) (fstT (sndT b)))
    (inst2 T (column p d (fstT b) (m + var 0)) (sndT (sndT b)))

def lowerData (p m d t i w z : PTm n) := dims p m d t (pairT i (pairT w z))

def lower (U T : PTm 2) (p m d t j i w z : PTm n) :=
  matrixSum (lowerTerm U T) p t d j (lowerData p m d t i w z)

ipra_subst lowerData [subst_dims]
ipra_subst lower [subst_matrixSum,subst_lowerData]

theorem lowerTerm_at (U T : PTm 2) (p m d t i w z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowerTerm U T) k (lowerData p m d t i w z) ≐
      mul p t d d (inst2 U k w) (inst2 T (column p d i (m+k)) z) := by
  unfold lowerData dims
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT (pairT (pairT p m) (pairT d t)) (pairT i (pairT w z))]
    (lowerTerm U T) ≐ _
  simp only [lowerTerm,subst_mul,subst_inst2,subst_column,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair,
    fst_pair,snd_pair] using [subst_mul,subst_inst2,subst_column]

theorem lower_zero (U T : PTm 2) (p m d t i w z : PTm n) :
    Γ ⊢[PRAAx] lower U T p m d t zero i w z ≐ zero :=
  matrixSum_zero _ _ _ _ _

theorem lower_lt (U T : PTm 2) (m d t j i w z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (lower U T p m d t j i w z) (size p t d) :=
  matrixSum_lt _ _ _ _ _ hp

theorem lower_succ (U T : PTm 2) (p m d t j i w z : PTm n) :
    Γ ⊢[PRAAx] lower U T p m d t (succ j) i w z ≐
      add p t d (lower U T p m d t j i w z)
        (mul p t d d (inst2 U j w) (inst2 T (column p d i (m+j)) z)) :=
  (matrixSum_succ _ _ _ _ _ _).eqTrans (add_eq _ _ _ (.eqRefl _) (lowerTerm_at _ _ _ _ _ _ _ _ _ _))

theorem shifted_index (m : PTm n) (hk : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] lt (m+k) (m+j) :=
  le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left m hk)

theorem lower_prefix (U T : PTm 2) (t w z a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lower U T p m d t j (extended p m d j a i) w z ≐ lower U T p m d t j i w z := by
  refine matrixSum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,hi] using [subst_lowerData,subst_extended,subst_candidates,subst_inst2]
  refine (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact mul_eq _ _ _ _ (.eqRefl _) (congrInst2 _
    (extended_low _ hp hi (shifted_index _ hk)) (.eqRefl _))

theorem lower_extended (U T : PTm 2) (t w z : PTm n) {a : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] lower U T p m d t (succ j) (extended p m d j a i) w z ≐
      add p t d (lower U T p m d t j i w z) (mul p t d d (inst2 U j w) (inst2 T a z)) :=
  (lower_succ _ _ _ _ _ _ _ _ _ _).eqTrans
    (add_eq _ _ _ (lower_prefix _ _ _ _ _ _ hp hi)
      (mul_eq _ _ _ _ (.eqRefl _) (congrInst2 _ (extended_last hp ha hi) (.eqRefl _))))

#print axioms lower_lt
#print axioms lower_extended

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
