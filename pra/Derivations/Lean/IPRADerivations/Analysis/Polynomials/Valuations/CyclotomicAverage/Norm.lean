import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicDeterminant
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Commutation
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.OldPoint

/-!
# Norms at the simultaneous cyclotomic specialization

For commuting coefficients on a single cyclotomic block, identify the
computed finite cost of each specialization with the valuation of its
nonzero determinant, in units of the dimension of that block. The same
identification holds for the total cost without a loss per polynomial.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open PrimePowerGauss (denom subst_denom)
open RationalCyclicAction (difference subst_difference)
open RationalCyclotomicLattice (localValue_determinant restricted_node_commutes)
open RationalLocalExceptional (natVal subst_natVal)
open RationalMatrixHorner (central subst_central point_commutes)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T : PTm 2} {p U m H h N z K C x i j : PTm n}

def norm (p U m H h N x i : PTm n) := determinant (value p U m H h N x i) m
ipra_subst norm [subst_determinant,subst_value]

def normCost (p U m H h N x i : PTm n) := valFin (natVal p (norm p U m H h N x i)) m
ipra_subst normCost [subst_valFin,subst_natVal,subst_norm]

theorem norm_of_finite (s : Γ ⊢[PRAAx] valid p U m H h N x)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (c : Γ ⊢[PRAAx] central m N x (difference U m))
    (f : Γ ⊢[PRAAx] valIsFin (raw p U m H h N x i)) :
    Γ ⊢[PRAAx] nonzero (norm p U m H h N x i) ⋏
      valEq (raw p U m H h N x i) (normCost p U m H h N x i) :=
  localValue_determinant s.andE₁ s.andE₂.andE₁ dim
    (point_commutes N (size s) c (restricted_node_commutes _ _ _ _ _ _)) (value_int i s) f

def commuting (X : PTm 2) (U m N z K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ central (Syn.shift m) (Syn.shift N)
    (inst2 X (var 0) (Syn.shift z)) (difference (Syn.shift U) (Syn.shift m)))
ipra_subst commuting [subst_central,subst_inst2,subst_difference,Syn.subst_shift,Syn.shift_subst]

theorem norm_at (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (f : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] each X T p U m H h N z K i C) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] nonzero (norm p U m H h N (inst2 X j z) i) ⋏
      valEq (raw p U m H h N (inst2 X j z) i) (normCost p U m H h N (inst2 X j z) i) ⋏
      valLE (normCost p U m H h N (inst2 X j z) i) (valAdd (inst2 T j z) (valFin one C)) := by
  ipra_specialize c at j as b with [hj] using [commuting,subst_central,subst_inst2,subst_difference]
  ipra_specialize a at j as e with [hj] using [each,subst_valLE,subst_raw,subst_inst2,subst_valAdd,subst_valFin]
  have g := valAdd_isFin (valIsFin_of_valLE_fin (valSum_le_of_mem _ _ hj) f) (valFin_isFin one C)
  have d := norm_of_finite (ready_at s hj).andE₁ dim b (valIsFin_of_valLE_fin e g)
  exact .andI d.andE₁ (.andI d.andE₂ (valLE_trans d.andE₂.andE₂ e))

private def costAt (X : PTm 2) (p U m H h N z i j : PTm n) :=
  normCost p U m H h N (inst2 X j z) i
ipra_subst costAt [subst_normCost,subst_inst2]

private def normCosts (X : PTm 2) : PTm 2 :=
  let i := fstT (var (n := 2) 1)
  let a := fstT (sndT (var (n := 2) 1))
  let b := sndT (sndT (var (n := 2) 1))
  costAt X (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (sndT b) i (var 0)

private theorem normCosts_at (X : PTm 2) (p U m H h N z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (normCosts X) j (pairT i (args p U m H h N z)) ≐
      normCost p U m H h N (inst2 X j z) i := by
  ipra_eval [normCosts,args,subst_costAt]

def normSum (X : PTm 2) (p U m H h N z K i : PTm n) :=
  valSum (normCosts X) K (pairT i (args p U m H h N z))
ipra_subst normSum [subst_valSum,subst_args]

theorem normSum_eq (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (c : Γ ⊢[PRAAx] commuting X U m N z K)
    (f : Γ ⊢[PRAAx] valIsFin (valSum T K z))
    (a : Γ ⊢[PRAAx] each X T p U m H h N z K i C) :
    Γ ⊢[PRAAx] valEq (newSum X p U m H h N z K i) (normSum X p U m H h N z K i) := by
  refine valSum_congr _ _ _ _ _ ?_
  ipra_enter [hj] with [s,dim,c,f,a] using [subst_ready,subst_denom,subst_commuting,subst_valIsFin,
    subst_valSum,subst_each,subst_valEq,subst_inst2,subst_args]
  ipra_rw [evaluations_at,normCosts_at] using [subst_valEq]
  exact (norm_at s dim c f a hj).andE₂.andE₁

#print axioms norm_of_finite
#print axioms norm_at
#print axioms normSum_eq

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
