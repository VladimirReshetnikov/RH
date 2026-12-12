import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLinear

/-! Split coordinates on the global integral basis.

Store the coordinates of the N basis vectors as a pair of natural
tables. Their linear extensions read any matrix column. No residue
normalization is needed in the extension, since the split tests use
congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralBasis

open_ipra
open SpreadNeighborIntegral (column subst_column)
open SpreadNeighborKernel (body dot body_at)
open SpreadNeighborResidueMatrix (linear subst_linear)
open SpreadNeighborLinear (contract exchange)
open SpreadNeighborCongruence (Split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Basis where
  size : PTm 1
  modulus : PTm 1
  first : PTm 2
  second : PTm 2

def shape (F : Basis) (N D y : PTm n) :=
  (inst1 F.size y ≐ N) ⋏ (inst1 F.modulus y ≐ D)

def coordinate (F : Basis) (Q : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let z := sndT (var 1)
  let y := sndT (sndT z)
  linear Q (inst1 F.size y) (inst1 F.modulus y) (pairT (var 0) (pairT l y))
    (fstT (sndT z)) (fstT z)

def split (F : Basis) (A v : PTm 2) : Split :=
  ⟨A,v,coordinate F F.first,coordinate F F.second⟩

ipra_subst shape [subst_inst1]

theorem coordinate_at (F : Basis) (Q : PTm 2) (N D y X k l a : PTm n)
    (h : Γ ⊢[PRAAx] shape F N D y) :
    Γ ⊢[PRAAx] inst2 (coordinate F Q) a (pairT l (column X y k)) ≐
      linear Q N D (pairT a (pairT l y)) X k := by
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT l (column X y k)] (coordinate F Q) ≐ _
  simp only [coordinate,column,subst_linear,subst_inst1,subst_fstT,subst_sndT,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_linear,subst_inst1]
  ipra_rw [h.andE₁,h.andE₂] using [subst_linear]

theorem local_form (F : Basis) (W Q : PTm 2) (N D y X k l i z : PTm n)
    (h : Γ ⊢[PRAAx] shape F N D y) :
    Γ ⊢[PRAAx] dot W (coordinate F Q) i z (pairT l (column X y k)) ≐
      linear (contract W Q) N D (pairT (succ i) (pairT z (pairT l y))) X k := by
  refine exchange (body W (coordinate F Q)) W Q _ _ _ _ _ (pairT z (pairT l (column X y k))) _ _ ?_
  ipra_enter [ha] with [h] using [subst_shape,subst_column,subst_linear]
  ipra_rw [body_at]
  exact congrMul (.eqRefl _) (coordinate_at F Q _ _ _ _ _ _ _ h)

theorem swap (U V : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] dot U V i x y ≐ dot V U i y x := by
  apply sum_congr_bounded
  ipra_enter [ha]
  ipra_rw [body_at U V,body_at V U,mul_comm]

def pairRow (F : Basis) : PTm 2 :=
  let i := fstT (sndT (var 1))
  let z := fstT (sndT (sndT (var 1)))
  let y := sndT (sndT (sndT (var 1)))
  let l := fstT (var 1)
  let u := pairT (succ i) (pairT (pairT l z) (pairT l y))
  inst2 (contract (coordinate F F.second) F.first) (var 0) u +
    inst2 (contract (coordinate F F.first) F.second) (var 0) u

theorem pair_at (F : Basis) (i z y l j : PTm n) :
    let u := pairT (succ i) (pairT (pairT l z) (pairT l y))
    Γ ⊢[PRAAx] inst2 (pairRow F) j (pairT l (pairT i (pairT z y))) ≐
      inst2 (contract (coordinate F F.second) F.first) j u +
      inst2 (contract (coordinate F F.first) F.second) j u := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT l (pairT i (pairT z y))] (pairRow F) ≐ _
  simp only [pairRow,subst_inst2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_add,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem pair_form (F : Basis) (A v : PTm 2) (N D y X k l i z : PTm n)
    (h : Γ ⊢[PRAAx] shape F N D y) :
    Γ ⊢[PRAAx] SpreadNeighborPairing.term (split F A v) i l z (column X y k) ≐
      linear (pairRow F) N D (pairT l (pairT i (pairT z y))) X k := by
  let u := coordinate F F.second
  let w := coordinate F F.first
  refine (congrAdd (local_form F u F.first N D y X k l i (pairT l z) h)
    ((swap u w i _ _).eqTrans (local_form F w F.second N D y X k l i (pairT l z) h))).eqTrans ?_
  unfold linear
  ipra_sum_lin on N [hj]
  ipra_rw [SpreadNeighborResidueMatrix.body_at,SpreadNeighborResidueMatrix.body_at,
    SpreadNeighborResidueMatrix.body_at,pair_at]
  ipra_ring

def traceRow (F : Basis) := contract one (pairRow F)

def data (i f z y : PTm n) := pairT f (pairT zero (pairT i (pairT z y)))

ipra_subst data

theorem trace_form (F : Basis) (A v : PTm 2) (N D y X k i f z : PTm n)
    (h : Γ ⊢[PRAAx] shape F N D y) :
    Γ ⊢[PRAAx] SpreadNeighborPairing.pairing (split F A v) i f z (column X y k) ≐
      linear (traceRow F) N D (data i f z y) X k := by
  refine exchange (SpreadNeighborPairing.body (split F A v)) one (pairRow F) _ _ _ _ _
    (pairT i (pairT z (column X y k))) zero (pairT i (pairT z y)) ?_
  ipra_enter [hl] with [h] using [subst_shape,subst_column,subst_linear]
  ipra_rw [SpreadNeighborPairing.body_at]
  refine (pair_form F A v _ _ _ _ _ _ _ _ h).eqTrans ?_
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  exact (one_mul _).eqSymm

#print axioms trace_form

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralBasis
