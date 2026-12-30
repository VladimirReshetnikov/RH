import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianCyclotomicMatrixMeasurement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedLeftInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Combinatorics.FlagGridSplitting

/-! # A row-major vector of evaluations at every primitive phase

The same program reads every polynomial slot. The quotient of the
vector index by φ(P) selects the slot, and the remainder selects the
primitive phase. Both operations take place in the arithmetic theory. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCyclotomicVector

open_ipra

open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (lexIdx lexIdx_lt_bound lexIdx_div_mod)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPowers (cap)
open GaussianCyclotomicMatrixMeasurement (samples)
open GaussianGeneralCoefficientNames (generalCN subst_generalCN)
open GaussianGeneralPolynomialValueName (nameData subst_nameData)
open GaussianNameEquivalence (cross_refl cross_data_congr)
open GaussianNamedCyclotomicMeasure (point valueF value_fast subst_point)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianEuclideanDistanceName (subst_pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def family (a : PR 3) (s : PTm 2) (L d x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    generalCN a (Syn.shift d) (inst2 s (var 0) (Syn.shift x)))

def pack (P d x : PTm n) := pairT P (pairT d x)

def cell (a : PR 3) (s : PTm 2) (k P d x : PTm n) :=
  nameData a d cap (inst2 s (quo k (phi P)) x) (point P (rem k (phi P)))

def address (a : PR 3) (s : PTm 2) : PTm 2 :=
  cell a s (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def key : PTm 2 := pairT (var 0) (var 1)
def index : PTm 2 := lexIdx (fstT (sndT (var 1))) (fstT (var 1)) (var 0)
def rowKey : PTm 2 := pairT (inst2 index (var 0) (var 1)) (sndT (sndT (var 1)))

ipra_subst family [Syn.shift_subst,Syn.subst_shift,subst_generalCN]
ipra_subst pack
ipra_subst cell [subst_nameData,subst_point,subst_inst2,phi,subst_ap2,cap,pw,PTm.subst_num]

@[simp] theorem key_at (i Y : PTm n) : inst2 key i Y = pairT i Y := by
  simp only [inst2,key,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem index_at (m i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 index j (pairT i (pairT m z)) ≐ lexIdx m i j := by
  ipra_eval [index,lexIdx]

theorem rowKey_at (m i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 rowKey j (pairT i (pairT m z)) ≐
      pairT (inst2 index j (pairT i (pairT m z))) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (pairT m z)] rowKey ≐ _
  simp only [rowKey,subst_inst2,subst_sndT,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrPairT (.eqRefl _) ((congrSnd (snd_pair i (pairT m z))).eqTrans (snd_pair m z))

theorem address_at (a : PR 3) (s : PTm 2) (k P d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (address a s) k (pack P d x) ≐ cell a s k P d x := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pack P d x] (address a s) ≐ _
  simp only [address,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := snd_pair (Γ := Γ) P (pairT d x)
  ipra_congr (cell a s (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [Prf.eqRefl k,fst_pair P (pairT d x),(congrFst e).eqTrans (fst_pair d x),
      (congrSnd e).eqTrans (snd_pair d x)] using [subst_cell,pack]

theorem at_slot (a : PR 3) (s : PTm 2) (L d x i : PTm n)
    (h : Γ ⊢[PRAAx] family a s L d x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] generalCN a d (inst2 s i x) := by
  ipra_elim h at i with [hi] using [family,subst_generalCN]

theorem regular (a : PR 3) (s : PTm 2) (L P d x : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] family a s L d x) :
    Γ ⊢[PRAAx] regularRows (valueF a) (address a s) (L*phi P) (pack P d x) := by
  ipra_enter [hk] with [hp,h] using [subst_pack,subst_family,phi,subst_ap2]
  ipra_scope k sh Δ shifting [P,L,d,x]
  have hm := Common.pos_of_one_le (phi_positive hp)
  have hi := Division.quo_lt_of_lt_mul hm (lt_congr (.eqRefl k) (mul_comm L' (phi P')) hk)
  have hj := (div_mod_at (x := k) hm).andE₂
  ipra_rw [address_at] using [subst_pointCN]
  exact value_fast a P' d' _ _ hp hj (at_slot a s L' d' x' _ h hi)

theorem index_lt (L m i j z : PTm n) (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (inst2 index j (pairT i (pairT m z))) (L*m) :=
  lt_congr (index_at m i j z).eqSymm (.eqRefl _) (lexIdx_lt_bound hi hj)

theorem read (a : PR 3) (s : PTm 2) (P d x i j y z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (hy : Γ ⊢[PRAAx] inst2 s i x ≐ y) :
    Γ ⊢[PRAAx] inst2 (address a s) (inst2 index j (pairT i (pairT (phi P) z))) (pack P d x) ≐
      nameData a d cap y (point P j) := by
  have h := lexIdx_div_mod (i := i) hj
  refine (congrInst2 (address a s) (index_at (phi P) i j z) (.eqRefl _)).eqTrans
    ((address_at a s _ P d x).eqTrans ?_)
  unfold cell
  ipra_rw [h.andE₁,h.andE₂,hy] using [subst_nameData,subst_inst2,subst_point]

theorem samples_at (a : PR 3) (s : PTm 2) (L P d x i y z : PTm n)
    (h : Γ ⊢[PRAAx] regularRows (valueF a) (address a s) (L*phi P) (pack P d x))
    (hi : Γ ⊢[PRAAx] lt i L) (hy : Γ ⊢[PRAAx] inst2 s i x ≐ y) :
    Γ ⊢[PRAAx] samples a (valueF a) (address a s) index
      (L*phi P) (pack P d x) (inst2 key i (pairT (phi P) z)) P d cap y := by
  rw [key_at]
  unfold samples
  ipra_enter [hj] with [h,hi,hy] using [GaussianNamedFiniteProductFamily.subst_regularRows,
    subst_pack,subst_inst2,subst_nameData,subst_point,GaussianNameEquivalence.subst_crossEquivalent,
    phi,subst_ap2,cap,pw,PTm.subst_num]
  ipra_scope j sh Δ shifting [L,P,d,x,i,y,z]
  have hk := index_lt L' (phi P') i' j z' hi hj
  have e := read a s P' d' x' i' j y' z' hj hy
  exact .andI hk (cross_data_congr _ _ _ _ _ _ e (.eqRefl _)
    (cross_refl _ _ (regular_at _ _ _ _ _ h hk)))

theorem inverse_rows (g h : PR 2) (u v : PTm 2) (L P K i y z : PTm n)
    (hh : Γ ⊢[PRAAx] GaussianNamedMatrixAction.matrix h v (L*phi P) K z)
    (inv : Γ ⊢[PRAAx] GaussianNamedLeftInverse.inverse g h u v K (L*phi P) y z)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] GaussianCyclotomicMatrixMeasurement.rows g h u v rowKey index
      (L*phi P) K y (inst2 key i (pairT (phi P) z)) P := by
  rw [key_at]
  unfold GaussianCyclotomicMatrixMeasurement.rows
  ipra_enter [hj] with [hh,inv,hi] using [GaussianNamedMatrixAction.subst_matrix,GaussianNamedLeftInverse.subst_inverse,
    GaussianNamedFiniteProductFamily.subst_regularRows,GaussianNamedRowRecovery.subst_recovers,phi,subst_ap2]
  ipra_scope j sh Δ shifting [L,P,i,z]
  have hk := index_lt L' (phi P') i' j z' hi hj
  ipra_rw [rowKey_at] using [GaussianNamedFiniteProductFamily.subst_regularRows,GaussianNamedRowRecovery.subst_recovers]
  exact .andI (GaussianNamedMatrixAction.row _ _ _ _ _ _ hh hk)
    (GaussianNamedLeftInverse.at_row _ _ _ _ _ _ _ _ _ inv hk)

#print axioms index_at
#print axioms rowKey_at
#print axioms address_at
#print axioms at_slot
#print axioms regular
#print axioms index_lt
#print axioms read
#print axioms samples_at
#print axioms inverse_rows

end LeanProofs.IPRA.Analysis.GaussianCyclotomicVector
