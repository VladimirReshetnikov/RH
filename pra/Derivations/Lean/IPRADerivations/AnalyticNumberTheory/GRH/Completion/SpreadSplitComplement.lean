import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPointPair

/-! Give every coordinate a slot in the dual word. A slot is
read at the transposed position exactly when the original
address is outside the support word. Unused slots simply
repeat matrices in the Fourier average. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadKrylov (cut subst_cut cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shapeData (N s m u : PTm n) := pairT (pairT N s) (pairT m u)

def capacity (N s : PTm n) := s*N*N

def position (N l i j : PTm n) := (l*N+i)*N+j

def complement (D : PTm 3) : PTm 3 :=
  let z := sndT (var 2)
  let N := fstT (fstT z)
  let s := sndT (fstT z)
  let m := fstT (sndT z)
  cut (inst3 D (var 1) (var 0) (var 2)) m (capacity N s)
    (position N (fstT (var 2)) (var 1) (var 0))

ipra_subst shapeData
ipra_subst capacity
ipra_subst position

theorem position_lt (N s l i j : PTm n)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (position N l i j) (capacity N s) :=
  Order.mul_add_lt_mul (Order.mul_add_lt_mul hl hi) hj

theorem complement_at (D : PTm 3) (N s m u l i j : PTm n) :
    let z := shapeData N s m u
    Γ ⊢[PRAAx] inst3 (complement D) j i (pairT l z) ≐
      cut (inst3 D i j (pairT l z)) m (capacity N s) (position N l i j) := by
  intro z
  unfold z shapeData
  ipra_eval [complement,subst_cut,subst_capacity,subst_position,subst_inst3]

theorem complement_cell (D : PTm 3) (p N s m u v l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := shapeData N s m u
    Γ ⊢[PRAAx] cell p N (layout (complement D) p N s v z) l j i ≐
      digit p v (cut (inst3 D i j (pairT l z)) m (capacity N s) (position N l i j)) := by
  intro z
  refine (layout_cell _ _ _ _ _ _ _ _ _ hp hl hj hi).eqTrans ?_
  ipra_rw [complement_at D N s m u l i j] using [subst_digit]

#print axioms position_lt
#print axioms complement_at
#print axioms complement_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
