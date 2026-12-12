import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPrimePowerFold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeGainTranspose

/-! Transpose the literal finite weighted Mangoldt sum to the
bounded prime and exponent box used for the original gains. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMangoldtFold

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI Lam lamB inst2_lam congrPpI)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open TerminalGainPrimePowerFold (denseBody powerBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem beyond_number (p j : PTm n) (far : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] ppI p j ≐ zero := by
  let v := val p j
  refine .orE (zero_or_succ v) ?_ ?_
  · ipra_branch atZero
    exact mul_eq_zero_of_left ((Common.congrSg atZero).eqTrans sg_zero)
  · ipra_branch positive with [far]
    exact mul_eq_zero_of_right (eqb_zero_of_gt (lt_of_lt_of_le far (le_base_pw (Common.one_le_of_pos positive))))

private theorem lam_at (w : PTm 2) (p j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (lamB w) p (pairT j z) ≐ (isP p*ppI p j)*inst2 w p z := by
  rw [inst2_lam]
  exact congrMul (congrMul (.eqRefl _) (congrPpI (.eqRefl p) (fst_pair j z)))
    (congrInst2 w (.eqRefl _) (snd_pair j z))

private theorem full_lam (w : PTm 2) (j N z : PTm n) (inside : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ap2 (sumF (lamB w)) N (pairT j z) ≐ Lam w j z := by
  change Γ ⊢[PRAAx] ap2 (sumF (lamB w)) N (pairT j z) ≐ ap2 (sumF (lamB w)) (succ j) (pairT j z)
  have covers : Γ ⊢[PRAAx] le (succ j) N := inside
  ipra_sum_cut from covers [_inside]
  let j' := Syn.shift j
  let p := succ j'+var 0
  let Δ := lt (var 0) (monus (Syn.shift N) (succ j'))::Γ.map Fm.shift
  have outside : Δ ⊢[PRAAx] lt j' p := le_add_right _ _
  refine (lam_at w p j' (Syn.shift z)).eqTrans ?_
  refine .orE (isP_01 p) ?_ ?_
  · ipra_branch off
    exact mul_eq_zero_of_left (mul_eq_zero_of_left off)
  · ipra_branch active with [outside]
    exact mul_eq_zero_of_left (mul_eq_zero_of_right (beyond_number p j' outside))

private def logs (w : PTm 2) : PTm 2 :=
  isP (var 0)*inst2 w (var 0) (sndT (var 1))

private def packed : PTm 2 := pairT (var 0) (fstT (var 1))

private def matrix (f w : PTm 2) : PTm 3 := TerminalPrimeGainTranspose.matrix (denseBody f) packed (logs w)

private theorem log_at (w : PTm 2) (p y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (logs w) p (pairT y z) ≐ isP p*inst2 w p z := by
  change Γ ⊢[PRAAx] Syn.subst ![p,pairT y z] (isP (var 0)*inst2 w (var 0) (sndT (var 1))) ≐ _
  rw [PTm.subst_mul,subst_isP]
  simp only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (congrInst2 w (.eqRefl _) (snd_pair y z))

private theorem data_at (p y z : PTm n) :
    Γ ⊢[PRAAx] inst2 packed p (pairT y z) ≐ pairT p y := by
  simp only [inst2,packed,subst_pairT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrPairT (.eqRefl _) (fst_pair y z)

private theorem matrix_at (f w : PTm 2) (p j y z : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f w) p j (pairT y z) ≐ inst2 f j y*inst2 (lamB w) p (pairT j z) := by
  unfold matrix
  rw [TerminalPrimeGainTranspose.entry]
  have fRead := (congrInst2 (denseBody f) (.eqRefl j) (data_at (Γ := Γ) p y z)).eqTrans
    (TerminalGainPrimePowerFold.dense_at f j p y)
  exact (congrMul fRead (log_at w p y z)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] (ppI p j*inst2 f j y)*(isP p*inst2 w p z) ≐
      inst2 f j y*((isP p*ppI p j)*inst2 w p z)).eqTrans
      (congrMul (.eqRefl _) (lam_at w p j z).eqSymm))

private theorem column_at (f w : PTm 2) (j N y z : PTm n) (inside : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (pB (matrix f w)) j (pairT N (pairT y z)) ≐ inst2 f j y*Lam w j z := by
  refine (pB_at (matrix f w) j N (pairT y z)).eqTrans ?_
  have out := sum_scale_bounded (Γ := Γ) (colB (matrix f w)) (lamB w) N (inst2 f j y)
    (pairT j z) (pairT j (pairT y z)) (by
      ipra_enter [_inside]
      let j' := Syn.shift j
      let y' := Syn.shift y
      let z' := Syn.shift z
      let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
      rw [inst2_colB]
      exact (congrInst3 (matrix f w) (.eqRefl _) (fst_pair (Γ := Δ) j' (pairT y' z'))
        (snd_pair j' (pairT y' z'))).eqTrans (matrix_at f w (var 0) j' y' z'))
  exact out.eqTrans (congrMul (.eqRefl _) (full_lam w j N z inside))

def denseWeighted (f w : PTm 2) : PTm 2 :=
  inst2 f (var 0) (fstT (var 1))*Lam w (var 0) (sndT (var 1))

private theorem dense_weighted_at (f w : PTm 2) (j y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (denseWeighted f w) j (pairT y z) ≐ inst2 f j y*Lam w j z := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT y z]
    (inst2 f (var 0) (fstT (var 1))*Lam w (var 0) (sndT (var 1))) ≐ _
  simp only [PTm.subst_mul,subst_inst2,Lam,subst_ap2,subst_fstT,subst_sndT,subst_pairT,
    PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (congrInst2 f (.eqRefl _) (fst_pair y z))
    (congrAp2 (sumF (lamB w)) (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair y z)))

private def primeTerm (f w : PTm 2) (N p y z : PTm n) :=
  (isP p*inst2 w p z)*ap2 (sumF (powerBody f)) (binaryLength N) (pairT N (pairT p y))

ipra_subst primeTerm [subst_isP,subst_inst2,subst_binaryLength,subst_ap2]

def primeWeighted (f w : PTm 2) : PTm 2 :=
  let data := sndT (var 1)
  primeTerm f w (fstT (var 1)) (var 0) (fstT data) (sndT data)

private theorem prime_weighted_at (f w : PTm 2) (N p y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeWeighted f w) p (pairT N (pairT y z)) ≐ primeTerm f w N p y z := by
  simp only [primeWeighted,inst2,subst_primeTerm,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let x := pairT N (pairT y z)
  have data : Γ ⊢[PRAAx] sndT x ≐ pairT y z := snd_pair N (pairT y z)
  ipra_congr (primeTerm f w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair N (pairT y z),.eqRefl p,(congrFst data).eqTrans (fst_pair y z),
      (congrSnd data).eqTrans (snd_pair y z)] using [subst_primeTerm]

private theorem row_at (f w : PTm 2) (p N y z : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f w)) p (pairT N (pairT y z)) ≐ primeTerm f w N p y z := by
  have row := TerminalPrimeGainTranspose.row_sum (Γ := Γ) (denseBody f) packed (logs w) p N (pairT y z)
  have packedRead := congrAp2 (sumF (denseBody f)) (.eqRefl N) (data_at (Γ := Γ) p y z)
  refine row.eqTrans ((congrMul (log_at w p y z) packedRead).eqTrans ?_)
  unfold primeTerm
  refine .orE (isP_01 p) ?_ ?_
  · ipra_branch off
    exact (mul_eq_zero_of_left (mul_eq_zero_of_left off)).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left off)).eqSymm
  · ipra_branch active
    exact congrMul (.eqRefl _) (TerminalGainPrimePowerFold.exchange f N p y (prime_of_isP active).andE₁)

/-- Letting the prime index run first recovers the weighted original
bounded exponent sum. The weight programs and cutoff are shared. -/
theorem exchange (f w : PTm 2) (N y z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (denseWeighted f w)) N (pairT y z) ≐
      ap2 (sumF (primeWeighted f w)) N (pairT N (pairT y z)) := by
  have first := sum_congr_bounded (Γ := Γ) (denseWeighted f w) (pB (matrix f w)) (pairT y z)
    (pairT N (pairT y z)) N (by
      ipra_enter [inside]
      exact (dense_weighted_at f w _ (Syn.shift y) (Syn.shift z)).eqTrans
        (column_at f w _ (Syn.shift N) (Syn.shift y) (Syn.shift z) inside).eqSymm)
  refine first.eqTrans ((fubini (matrix f w) N N (pairT y z)).eqSymm.eqTrans ?_)
  ipra_sum_congr [_inside]
  exact (row_at f w _ (Syn.shift N) (Syn.shift y) (Syn.shift z)).eqTrans
    (prime_weighted_at f w _ _ _ _).eqSymm

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMangoldtFold
