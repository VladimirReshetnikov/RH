import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainCrossing

/-! Supply the matrix, level and edge tables used by the Krylov
count. One reader locates the same place of an accepted change
of basis in each table, allowing the count to use its own keys. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadKrylov (flag cutAt crossing subst_crossing subst_cutAt units extraLevels sameProduct)
open SpreadClassMass (pred_pos residue_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chainData (p r k s d g l : PTm n) :=
  pairT (pairT r k) (pairT (pairT p d) (pairT l (chainMatrix p r k s d g)))

def chainTable (F : PTm 2) : PTm 3 :=
  let z := inst2 F zero (var 2)
  let r := fstT (fstT z)
  let k := sndT (fstT z)
  let p := fstT (fstT (sndT z))
  let w := sndT (sndT z)
  cell p (dimension r k) (sndT w) (fstT w) (toBlock r k (var 0)) (toBlock r k (var 1))

def levelTable (F : PTm 2) : PTm 2 :=
  chainLevel (fstT (fstT (inst2 F zero (var 1)))) (var 0)

def scalarTable (F : PTm 2) : PTm 2 :=
  let w := fstT (sndT (inst2 F zero (var 1)))
  chainScalar (fstT w) (sndT w)

ipra_subst chainData

theorem table_entry (F : PTm 2) (p r k s d g l x i j : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l) :
    Γ ⊢[PRAAx] inst3 (chainTable F) i j x ≐
      cell p (dimension r k) (chainMatrix p r k s d g) l (toBlock r k i) (toBlock r k j) := by
  simp only [inst3,chainTable,subst_cell,subst_dimension,subst_toBlock,subst_inst2,subst_fstT,
    subst_sndT,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [src] using [subst_cell,subst_dimension,subst_toBlock]
  unfold chainData
  ipra_pair_simp using [subst_cell,subst_dimension,subst_toBlock]

theorem level_entry (F : PTm 2) (p r k s d g l x i : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l) :
    Γ ⊢[PRAAx] inst2 (levelTable F) i x ≐ chainLevel r i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (levelTable F) ≐ _
  simp only [levelTable,subst_chainLevel,subst_fstT,subst_inst2,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [src] using [subst_chainLevel]
  unfold chainData
  ipra_pair_simp using [subst_chainLevel]

theorem scalar_entry (F : PTm 2) (p r k s d g l x i : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l) :
    Γ ⊢[PRAAx] inst2 (scalarTable F) i x ≐ chainScalar p d := by
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (scalarTable F) ≐ _
  simp only [scalarTable,subst_chainScalar,subst_fstT,subst_sndT,subst_inst2,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [src] using [subst_chainScalar]
  unfold chainData
  ipra_pair_simp using [subst_chainScalar]

#print axioms table_entry
#print axioms level_entry
#print axioms scalar_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
