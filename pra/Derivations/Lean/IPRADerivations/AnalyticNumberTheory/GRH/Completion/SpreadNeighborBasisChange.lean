import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalProducts

/-! Change of split target basis. With U the positive basis
change and rᵗ the pivot row of U⁻¹, the new matrices are
B' = U B and A' = v rᵗ. Only rᵗU = eⱼᵗ is needed below.
The datum z is arbitrary, allowing the same terms to run on
each local address of a global family. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisChange

open_ipra
open SpreadNeighborGenerator (position subst_position payload subst_payload)
open SpreadNeighborNormalMatrix (B)
open SpreadNeighborKernel (dot subst_dot body_at)
open SpreadNeighborMatrix (columns transpose transpose_at)
open SpreadNeighborRebase (image input image_at subst_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Basis where
  prime : PTm 1
  rank : PTm 1
  mark : PTm 2
  change : PTm 2
  row : PTm 2

def size (F : Basis) (p i z : PTm n) :=
  (inst1 F.prime z ≐ p) ⋏ (inst1 F.rank z ≐ i)

def inverse (F : Basis) (p i z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    rem (dot F.change F.row (Syn.shift i) (pairT (var 0) (Syn.shift z)) (Syn.shift z))
      (Syn.shift p*Syn.shift p) ≐
    rem (eqb (position F.mark (Syn.shift p) (Syn.shift i) (Syn.shift z)) (var 0))
      (Syn.shift p*Syn.shift p))

def negative (F : Basis) : PTm 2 :=
  inst2 F.row (fstT (var 1)) (sndT (var 1)) * inst2 F.mark (var 0) (sndT (var 1))

def cell (F : Basis) (p i z t k : PTm n) :=
  dot (transpose F.change) (B F.mark) i (pairT t z) (pairT k (payload p i z))

def positive (F : Basis) : PTm 2 :=
  let z := sndT (var 1)
  cell F (inst1 F.prime z) (inst1 F.rank z) z (var 0) (fstT (var 1))

ipra_subst size [subst_inst1]
ipra_subst inverse [Syn.subst_shift,Syn.shift_subst,subst_position,subst_dot]
ipra_subst cell [subst_dot,subst_payload]

theorem negative_at (F : Basis) (z t k : PTm n) :
    Γ ⊢[PRAAx] inst2 (negative F) t (pairT k z) ≐ inst2 F.row k z * inst2 F.mark t z := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT k z] (negative F) ≐ _
  simp only [negative,subst_inst2,subst_fstT,subst_sndT,PTm.subst_mul,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem positive_at (F : Basis) (p i z t k : PTm n) (h : Γ ⊢[PRAAx] size F p i z) :
    Γ ⊢[PRAAx] inst2 (positive F) t (pairT k z) ≐ cell F p i z t k := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT k z] (positive F) ≐ _
  simp only [positive,subst_cell,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,h.andE₁,h.andE₂] using [subst_inst1,subst_cell]

theorem generated (F : Basis) (p i z : PTm n) :
    Γ ⊢[PRAAx] columns (negative F) F.mark F.row p i z z := by
  ipra_enter [hk]
  ipra_enter [ht]
  exact congrAp2 remF (negative_at _ _ _ _) (.eqRefl _)

theorem by_column (F : Basis) (p i z k : PTm n) (h : Γ ⊢[PRAAx] size F p i z) :
    Γ ⊢[PRAAx] dot F.row (positive F) i z (pairT k z) ≐
      dot (B F.mark) (image F.change F.row) i (pairT k (payload p i z)) (input i z z) := by
  refine .eqTrans ?_ (SpreadNeighborAdjunction.adjoint F.row F.change (B F.mark) i z z
    (pairT k (payload p i z)))
  apply sum_congr_bounded
  ipra_enter [ht] with [h] using [subst_size,subst_payload,subst_input]
  refine (body_at F.row (positive F) _ _ _).eqTrans (Prf.eqTrans ?_
    (body_at F.row (image (transpose F.change) (B F.mark)) _ _ _).eqSymm)
  exact congrMul (.eqRefl _) ((positive_at F _ _ _ (var 0) (Syn.shift k) h).eqTrans
    (image_at (transpose F.change) (B F.mark) _ _ _ _).eqSymm)

theorem by_row (F : Basis) (p i z t : PTm n) (h : Γ ⊢[PRAAx] size F p i z) :
    Γ ⊢[PRAAx] dot F.mark (transpose (positive F)) i z (pairT t z) ≐
      dot F.mark (image (B F.mark) (transpose F.change)) i z
        (input i (payload p i z) (pairT t z)) := by
  apply sum_congr_bounded
  ipra_enter [hk] with [h] using [subst_size,subst_payload,subst_input]
  refine (body_at F.mark (transpose (positive F)) _ _ _).eqTrans (Prf.eqTrans ?_
    (body_at F.mark (image (B F.mark) (transpose F.change)) _ _ _).eqSymm)
  refine congrMul (.eqRefl _) ((transpose_at (positive F) _ _ _).eqTrans ?_)
  exact (positive_at F _ _ _ (Syn.shift t) (var 0) h).eqTrans
    ((SpreadNeighborNormalAction.flip (transpose F.change) (B F.mark) _ _ _).eqTrans
      (image_at (B F.mark) (transpose F.change) _ _ _ _).eqSymm)

#print axioms generated
#print axioms by_row
#print axioms by_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisChange
