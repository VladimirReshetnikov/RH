import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProjectedLifts

/-! Test a row of p²G directly in split coordinates. The finite
sum uses the entries of G in their given order. Neither transposing
the cleared matrix nor forming the trace inverse is needed to state
the remaining row test. -/

set_option autoImplicit false
set_option maxHeartbeats 105000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRowTests

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SpreadNeighborClearing (clear subst_clear)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborIntegral (integer subst_integer integral column subst_column)
open SpreadNeighborIntegralBasis (Basis shape subst_shape coordinate coordinate_at)
open SpreadNeighborResidueMatrix (linear body_at)
open SpreadNeighborLiftMatrix (cleared subst_cleared cleared_at lift)
open SpreadNeighborLineMembership (line)
open SpreadNeighborTraceInverse (matrix)
open SpreadNeighborSplitInverse (right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integers (G N D j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integer (clear (cell (Syn.shift G) (Syn.shift j) (var 0)) (Syn.shift D)))

def scaled (G N D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integers (Syn.shift G) (Syn.shift N) (Syn.shift D) (var 0))

def body (Q : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  let D := fstT w
  let G := fstT (sndT w)
  let j := sndT (sndT w)
  inst2 Q (var 0) (fstT (var 1)) * residue (clear (cell G j (var 0)) D) D

def value (Q : PTm 2) (N D z G j : PTm n) :=
  ap2 (sumF (body Q)) N (pairT z (pairT D (pairT G j)))

def projection (B : Basis) (Q : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let z := sndT (var 1)
  let y := sndT (sndT z)
  value Q (inst1 B.size y) (inst1 B.modulus y) (pairT (var 0) (pairT l y))
    (fstT (sndT z)) (fstT z)

ipra_subst integers [Syn.subst_shift,Syn.shift_subst,subst_integer,subst_clear,subst_cell]
ipra_subst scaled [Syn.subst_shift,Syn.shift_subst,subst_integers]
ipra_subst value

variable {G N D j k y : PTm n}

theorem entry (h : Γ ⊢[PRAAx] scaled G N D)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] integer (clear (cell G j k) D) := by
  have a : Γ ⊢[PRAAx] integers G N D j := by ipra_elim h at j with [hj] using [subst_integers]
  ipra_elim a at k with [hk] using [subst_integer,subst_clear,subst_cell]

theorem integral_of_scaled (h : Γ ⊢[PRAAx] scaled G N D) :
    Γ ⊢[PRAAx] integral (cleared G N D) N := by
  ipra_enter [hk,hj] with [h] using [subst_integer,subst_cell,subst_cleared,subst_scaled]
  ipra_rw [cleared_at _ _ hk hj] using [subst_integer]
  exact entry h hj hk

theorem residue_congr {a b D E : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (g : Γ ⊢[PRAAx] D ≐ E) :
    Γ ⊢[PRAAx] residue a D ≐ residue b E := by
  ipra_rw [h,g] using [subst_residue]

theorem clear_congr {a b D E : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (g : Γ ⊢[PRAAx] D ≐ E) :
    Γ ⊢[PRAAx] clear a D ≐ clear b E := by
  ipra_rw [h,g] using [subst_clear]

theorem summand (Q : PTm 2) (z D G j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (body Q) k (pairT z (pairT D (pairT G j))) ≐
      inst2 Q k z * residue (clear (cell G j k) D) D := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT z (pairT D (pairT G j))] (body Q) ≐ _
  simp only [body,subst_inst2,subst_residue,subst_clear,subst_cell,subst_fstT,subst_sndT,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have d := snd_pair (Γ := Γ) z (pairT D (pairT G j))
  have m := (congrFst d).eqTrans (fst_pair _ _)
  have r := (congrSnd d).eqTrans (snd_pair _ _)
  have cellEq := entry_congr (entry_congr ((congrFst r).eqTrans (fst_pair _ _))
    ((congrSnd r).eqTrans (snd_pair _ _))) (.eqRefl k)
  exact congrMul (congrInst2 Q (.eqRefl _) (fst_pair _ _)) (residue_congr (clear_congr cellEq m) m)

theorem read (Q : PTm 2) (z D G : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] value Q N D z G j ≐ linear Q N D z (cleared G N D) j := by
  apply sum_congr_bounded
  ipra_enter [hk] with [hj] using [subst_cleared]
  refine (summand _ _ _ _ _ _).eqTrans (.eqTrans ?_ (body_at _ _ _ _ _ _).eqSymm)
  exact congrMul (.eqRefl _) (residue_congr (cleared_at _ _ hk hj).eqSymm (.eqRefl _))

theorem projection_at (B : Basis) (Q : PTm 2) (G l a : PTm n)
    (hb : Γ ⊢[PRAAx] shape B N D y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (projection B Q) a (pairT l (column G y j)) ≐
      inst2 (coordinate B Q) a (pairT l (column (cleared G N D) y j)) := by
  refine .eqTrans ?_ ((read Q _ D G hj).eqTrans (coordinate_at B Q _ _ _ _ _ _ _ hb).eqSymm)
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT l (column G y j)] (projection B Q) ≐ _
  simp only [projection,column,subst_value,subst_inst1,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_value,subst_inst1]
  ipra_rw [hb.andE₁,hb.andE₂] using [subst_value]

theorem agree (B : Basis) (Q : PTm 2) (G p i l : PTm n)
    (hb : Γ ⊢[PRAAx] shape B N (p*p) y) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] SpreadNeighborLineTransfer.same (projection B Q) (coordinate B Q) p i
      (pairT l (column G y j)) (pairT l (column (cleared G N (p*p)) y j)) := by
  ipra_enter [ha] with [hb,hj] using [subst_column,subst_shape,subst_cleared]
  exact congrAp2 remF (projection_at B Q _ _ _ hb hj) (.eqRefl _)

theorem membership (H : SpreadNeighborBasisChange.Basis) (B U : Basis) (F : PTm 1)
    (N p i x t G j l z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hj : Γ ⊢[PRAAx] lt j N) (hl : Γ ⊢[PRAAx] lt l (inst1 F x)) :
    let y := pairT t (pairT (succ i) x)
    let R := lift (matrix U F) N (p*p) y (cleared G N (p*p))
    (Γ ⊢[PRAAx] shape B N (p*p) y) →
    (Γ ⊢[PRAAx] right B U i (inst1 F x) N (p*p) y) →
    (Γ ⊢[PRAAx] line H (projection B U.second) (projection B U.first) p i z (pairT l (column G y j))) →
    (Γ ⊢[PRAAx] line H (coordinate B B.first) (coordinate B B.second) p i z (pairT l (column R y j))) := by
  intro y R hb g h
  exact (SpreadNeighborProjectedLifts.line_iff H B U F N p i x t _ j l z hp hj hl hb g).andE₂.impE
    (SpreadNeighborLineTransfer.transport H hp (agree B U.second G p i l hb hj)
      (agree B U.first G p i l hb hj) h)

#print axioms integral_of_scaled
#print axioms membership

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRowTests
