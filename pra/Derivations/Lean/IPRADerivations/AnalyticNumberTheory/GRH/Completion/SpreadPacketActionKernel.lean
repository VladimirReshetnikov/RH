import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionInvariant

/-! Construct a level kernel by summing an arbitrary seed table over the two translated row addresses. The seed can include the normalizing coefficient. Class records may have different block and orbit multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalFiniteSum renaming sum → gsum

variable {n : ℕ} {Γ : List (Fm PTm n)}

def move (r : PTm 2) (K i g y : PTm n) := inst2 (lift r) i (pairT K (pairT g y))
ipra_subst move

theorem move_comp (r : PTm 2) (K C i g h u y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i (K*C))
    (e : Γ ⊢[PRAAx] composes r C g h u y) :
    Γ ⊢[PRAAx] move r K i h y ≐ move r K (move r K i g y) u y := by
  have a := compose_at r _ _ _ _ _ _ _ hk hi e
  have b := coordinates r K (pairT g y) i hk
  exact (lift_at _ _ _ _).eqTrans ((congrAdd (congrMul a (.eqRefl _)) b.andE₂.eqSymm).eqTrans
    (lift_at _ _ _ _).eqSymm)

def kernelData (A K i j y : PTm n) := pairT (pairT A K) (pairT (pairT i j) y)
ipra_subst kernelData

def summand (r : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let x := fstT b
  cell (fstT a) (move r (sndT a) (fstT x) (var 0) (sndT b))
    (move r (sndT a) (sndT x) (var 0) (sndT b))

def kernelEntry (r : PTm 2) (A G K i j y : PTm n) := gsum (summand r) G (kernelData A K i j y)
ipra_subst kernelEntry

def kernelBody (r : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  kernelEntry r (fstT a) (sndT a) (fstT b) (var 0) (var 1) (sndT b)

def kernel (r : PTm 2) (A G K C y : PTm n) :=
  table (kernelBody r) (K*C) (K*C) (pairT (pairT A G) (pairT K y))
ipra_subst kernel

theorem summand_at (r : PTm 2) (A K i j g y : PTm n) :
    Γ ⊢[PRAAx] inst2 (summand r) g (kernelData A K i j y) ≐
      cell A (move r K i g y) (move r K j g y) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,kernelData A K i j y] (summand r) ≐ _
  simp only [summand,kernelData,subst_cell,subst_move,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_cell,subst_move]

theorem kernel_at (r : PTm 2) (A G K C y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    Γ ⊢[PRAAx] cell (kernel r A G K C y) i j ≐ kernelEntry r A G K i j y := by
  refine (table_lookup (kernelBody r) _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,kernelBody,subst_kernelEntry]

#print axioms move_comp
#print axioms summand_at
#print axioms kernel_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
