import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeBlocks

/-! Compute the raw discrepancy A − dU and store its entries
in a single row, with the first coordinate varying fastest. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalFiberVandermonde (table_lookup subst_table)
open SpreadGramError (centered subst_centered centered_at quotient unitFraction sub_congr)
open SpreadMatrixTrace (same subst_same read chain flip pre post)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (A U d : PTm n) := centered A (dilate U d d) d one
def rawData (d a z : PTm n) := pairT d (pairT a z)

def discrepancy (A U : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  raw (inst2 A (var 0) (fstT w)) (inst2 U (var 0) (sndT w)) (fstT (var 1))

ipra_subst raw
ipra_subst rawData

theorem discrepancy_at (A U : PTm 2) (g d a z : PTm n) :
    Γ ⊢[PRAAx] inst2 (discrepancy A U) g (rawData d a z) ≐
      raw (inst2 A g a) (inst2 U g z) d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,rawData d a z] (discrepancy A U) ≐ _
  simp only [discrepancy,rawData,subst_raw,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have w := snd_pair (Γ := Γ) d (pairT a z)
  ipra_congr (raw (var 0) (var 1) (var 2) : PTm 3)
    with [congrInst2 A (Prf.eqRefl g) w.fstE,congrInst2 U (Prf.eqRefl g) w.sndE,fst_pair d (pairT a z)]

theorem raw_errors (A U : PTm 2) (G d a z : PTm n) :
    Γ ⊢[PRAAx] errors A U (discrepancy A U) G d a z (rawData d a z) := by
  unfold errors
  ipra_enter [_hg] using [subst_rawData,subst_same,subst_centered,subst_dilate]
  ipra_rw [discrepancy_at A U] using [subst_same]
  exact SpreadInducedAction.same_self _ _ _

def packedBody (T : PTm 2) : PTm 3 :=
  slot (inst2 T (var 0) (sndT (var 2))) (fstT (var 2)) (var 1)

def packedRows (T : PTm 2) (B d x : PTm n) :=
  GaussianRationalFiberVandermonde.table (packedBody T) B (d*d) (pairT d x)
ipra_subst packedRows

theorem packed_row (T : PTm 2) (B d x i : PTm n) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] flattened (packedRows T B d x) (inst2 T i x) d i := by
  unfold flattened
  ipra_enter [ht] with [hi] using [subst_slot,subst_cell,subst_packedRows]
  refine (table_lookup (packedBody T) _ _ _ _ _ hi ht).eqTrans ?_
  simp only [packedBody,subst_slot,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,snd_pair] using [subst_slot]

#print axioms raw_errors
#print axioms packed_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
