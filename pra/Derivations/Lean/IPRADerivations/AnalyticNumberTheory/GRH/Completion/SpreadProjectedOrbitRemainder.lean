import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitProducts

/-! Compute each normalized Bessel remainder directly in column-major order. The principal matrix and the amplitude may use different parameter codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open SpreadPairingFlat (slot subst_slot)
open SpreadGramError (deviation subst_deviation normalized subst_normalized)
open SpreadMatrixTrace (same subst_same read)
open SpreadRepeatedEnergy (flattened)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (d b t a z : PTm n) := pairT d (pairT b (pairT t (pairT a z)))
ipra_subst parameters

def errors (A U : PTm 2) : PTm 3 :=
  let d := fstT (var 2)
  let p := sndT (var 2)
  let x := sndT (sndT p)
  normalized (fstT p) (fstT (sndT p))
    (slot (inst2 A (var 0) (fstT x)) d (var 1))
    (slot (inst2 U (var 0) (sndT x)) d (var 1))

def remainders (A U : PTm 2) (J d b t a z : PTm n) :=
  table (errors A U) J (d*d) (parameters d b t a z)
ipra_subst remainders

theorem errors_at (A U : PTm 2) (J d b t a z g i : PTm n)
    (hg : Γ ⊢[PRAAx] lt g J) (hi : Γ ⊢[PRAAx] lt i (d*d)) :
    Γ ⊢[PRAAx] cell (remainders A U J d b t a z) g i ≐
      normalized b t (slot (inst2 A g a) d i) (slot (inst2 U g z) d i) := by
  refine (table_lookup (errors A U) _ _ _ _ _ hg hi).eqTrans ?_
  simp only [errors,parameters,subst_slot,subst_normalized,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [snd_pair,snd_pair,snd_pair,snd_pair,fst_pair,fst_pair,fst_pair,fst_pair]
    using [subst_slot,subst_normalized,subst_inst2]

theorem remainder_row (A U : PTm 2) (C J d b t a z g : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hg : Γ ⊢[PRAAx] lt g J)
    (e : Γ ⊢[PRAAx] same (inst2 A g a) (rightMap (inst2 U g z) C d d d) d d) :
    Γ ⊢[PRAAx] flattened (remainders A U J d b t a z)
      (rightMap (inst2 U g z) (deviation C d b t) d d d) d g := by
  unfold flattened
  ipra_enter [hi] with [hd,hg,e] using [subst_cell,subst_slot,subst_remainders,
    subst_same,subst_rightMap,subst_deviation,subst_inst2]
  ipra_scope i sh Δ shifting [C,J,d,b,t,a,z,g]
  have p := Common.pos_of_one_le hd
  have r := (div_mod_at (x := i) p).andE₂
  have c := Division.quo_lt_of_lt_mul p hi
  refine (errors_at A U _ _ _ _ _ _ _ _ hg hi).eqTrans (Prf.eqTrans ?_
    (normalized_product (inst2 U g' z') C' d' b' t' _ _ r c).eqSymm)
  unfold slot
  ipra_rw [read e r c] using [subst_normalized]

#print axioms errors_at
#print axioms remainder_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
