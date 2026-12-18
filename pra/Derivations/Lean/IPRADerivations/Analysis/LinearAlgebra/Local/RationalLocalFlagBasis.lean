import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagPivot
import IPRADerivations.Core.EvalTactics

/-! # A local unimodular basis adapted to a rational flag

Iterate integral Smith pivots. At the end U and U⁻¹ are integral
at p and U·E is upper triangular. E itself may have denominators,
and its determinant need not be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra
open RationalTriangularDeterminant (upperTriangular upperTriangularRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E m i s : PTm n}

def start (m : PTm n) := pairT (identityMat m) (identityMat m)

def advance (p E m i s : PTm n) :=
  let d := one+monus m (succ i)
  let A := matMul (fstT s) E m m m
  pairT (matMul (left p A i d) (fstT s) m m m) (matMul (sndT s) (right p A i d) m m m)

ipra_subst start [subst_identityMat,subst_pairT]
ipra_subst advance [subst_pairT,subst_fstT,subst_sndT,subst_left,subst_right,subst_matMul]

private def step : PTm 3 :=
  let z := var 2
  advance (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0) (var 1)

private def initial : PTm 1 := start (sndT (sndT (var 0)))

def state (p E m i : PTm n) := ap2 (rec2 initial step) i (pairT p (pairT E m))

ipra_subst state

theorem state_zero (p E m : PTm n) :
    Γ ⊢[PRAAx] state p E m zero ≐ start m := by
  refine (rec2_zero initial step (pairT p (pairT E m))).eqTrans ?_
  ipra_eval [initial,subst_start]

theorem state_succ (p E m i : PTm n) :
    Γ ⊢[PRAAx] state p E m (succ i) ≐ advance p E m i (state p E m i) := by
  refine (rec2_succ initial step i (pairT p (pairT E m))).eqTrans ?_
  ipra_eval [step,subst_advance,state]

def valid (p E m i s : PTm n) :=
  unimodular p (fstT s) (sndT s) m ⋏ reduced (matMul (fstT s) E m m m) m i

ipra_subst valid [subst_unimodular,subst_fstT,subst_sndT,subst_matMul,subst_reduced]

theorem starts (E m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] valid p E m zero (start m) := by
  unfold valid start
  ipra_rw [fst_pair,snd_pair] using [subst_unimodular,subst_reduced,subst_matMul]
  refine .andI (unimodular_identity p m hp) ?_
  unfold reduced upperTriangularRow
  ipra_enter [_hr,hj,_cut]
  exact lt_zero_absurd _ hj

theorem next (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (h : Γ ⊢[PRAAx] valid p E m i s) :
    Γ ⊢[PRAAx] valid p E m (succ i) (advance p E m i s) := by
  let d := monus m (succ i)
  let A := matMul (fstT s) E m m m
  let L := left p A i (one+d)
  let R := right p A i (one+d)
  have shape : Γ ⊢[PRAAx] m ≐ i+(one+d) := (eq_add_of_le hi).eqTrans (by ipra_ring)
  have unit : Γ ⊢[PRAAx] unimodular p L R m := by
    ipra_rw [shape] using [subst_unimodular]
    exact pivot_unit _ _ _ hp
  have old : Γ ⊢[PRAAx] reduced A (i+(one+d)) i := by
    ipra_rw [← shape] using [subst_reduced]
    exact h.andE₂
  have new : Γ ⊢[PRAAx] reduced (matMul L A m m m) m (succ i) := by
    ipra_rw [shape] using [subst_reduced,subst_matMul]
    exact pivot_reduced hp old
  unfold valid advance
  ipra_rw [fst_pair,snd_pair] using [subst_unimodular,subst_reduced,subst_matMul]
  exact .andI (unimodular_comp _ _ _ _ _ _ hp unit h.andE₁)
    (reduced_congr (matMul_assoc _ _ _ _ _ _ _) new)

theorem valid_state (E : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] valid p E m i (state p E m i) := by
  ipra_binduct_upto i using [subst_valid,subst_state]
  · ipra_rw [state_zero] using [subst_valid]
    exact starts _ _ hp
  ipra_step [ih,lt] with [hp,hi] using [subst_valid,subst_state,subst_prime]
  ipra_rw [state_succ] using [subst_valid]
  exact next hp (lt_of_lt_of_le lt hi) ih

def basis (p E m : PTm n) := fstT (state p E m m)
def inverse (p E m : PTm n) := sndT (state p E m m)

ipra_subst basis [subst_state,subst_fstT]
ipra_subst inverse [subst_state,subst_sndT]

theorem adapted (E m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] unimodular p (basis p E m) (inverse p E m) m ⋏
      upperTriangular (matMul (basis p E m) E m m m) m :=
  valid_state E hp (le_refl m)

#print axioms state_succ
#print axioms adapted

end LeanProofs.IPRA.Analysis.RationalLocalFlag
