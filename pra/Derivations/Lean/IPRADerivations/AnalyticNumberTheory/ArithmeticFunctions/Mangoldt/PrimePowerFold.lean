import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.PrimePowerCount
import IPRADerivations.Core.SumTactics

/-!
# Reindexing a weighted sum over positive powers

For a fixed base `p ≥ 2`, replace the sum over `j < N` weighted by
`ppI p j` with a sum over exponents `e < binaryLength N`. Keep the
test `p^e < N` since the bound on the exponent alone need not imply it.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerFold

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength subst_binaryLength)
open LeanProofs.IPRA.Signum (sg sg_zero)
open PrimePowerCount (address subst_address body count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def matrix (f : PTm 2) : PTm 3 :=
  address (fstT (var 2)) (var 0) (var 1)*inst2 f (var 0) (sndT (var 2))

private theorem matrix_at (f : PTm 2) (j e p y : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f) j e (pairT p y) ≐ address p j e*inst2 f j y := by
  simp only [matrix,inst3,PTm.subst_mul,subst_address,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  apply congrMul
  · ipra_congr (address (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair p y,.eqRefl j,.eqRefl e] using [subst_address]
  · exact congrInst2 f (.eqRefl j) (snd_pair p y)

private theorem row_at (f : PTm 2) (j N p y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (inside : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f)) j (pairT (binaryLength N) (pairT p y)) ≐
      ppI p j*inst2 f j y := by
  let L := binaryLength N
  refine (oB_at (matrix f) j L (pairT p y)).eqTrans ?_
  have integral := sum_scale_bounded (rowB (matrix f)) body L (inst2 f j y) (pairT p j)
    (pairT j (pairT p y)) (by
      ipra_enter [_inside]
      let j' := Syn.shift j
      let p' := Syn.shift p
      let y' := Syn.shift y
      let Δ := lt (var 0) (Syn.shift L)::Γ.map Fm.shift
      rw [inst2_rowB]
      exact (congrInst3 (matrix f) (fst_pair (Γ := Δ) j' (pairT p' y')) (.eqRefl _)
        (snd_pair j' (pairT p' y'))).eqTrans
        ((matrix_at f j' (var 0) p' y').eqTrans
          ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (PrimePowerCount.entry p' j' (var 0)).eqSymm))))
  exact integral.eqTrans ((congrMul (.eqRefl _) (count p j N hp inside)).eqTrans (mul_comm _ _))

private def powerTerm (f : PTm 2) (N p e y : PTm n) :=
  sg e*sg (monus N (pw p e))*inst2 f (pw p e) y

ipra_subst powerTerm [sg,pw,subst_inst2,subst_ap2]

private theorem column_at (f : PTm 2) (e N p y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (matrix f)) e (pairT N (pairT p y)) ≐ powerTerm f N p e y := by
  let j := pw p e
  refine (pB_at (matrix f) e N (pairT p y)).eqTrans ?_
  have integral := sum_scale_bounded (Γ := Γ) (colB (matrix f)) (dB f) N (sg e) (pairT j y)
    (pairT e (pairT p y)) (by
      ipra_enter [_inside] using [j,pw,subst_ap2]
      let e' := Syn.shift e
      let p' := Syn.shift p
      let y' := Syn.shift y
      let j' := pw p' e'
      let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
      rw [inst2_colB,inst2_dB]
      have source := (congrInst3 (matrix f) (.eqRefl (var 0)) (fst_pair (Γ := Δ) e' (pairT p' y'))
        (snd_pair e' (pairT p' y'))).eqTrans (matrix_at f (var 0) e' p' y')
      have target := congrMul (Γ := Δ) (.eqRefl (sg e'))
        (congrMul (Common.congrEqb (fst_pair j' y') (.eqRefl (var 0)))
          (congrInst2 f (.eqRefl (var 0)) (snd_pair j' y')))
      refine source.eqTrans ?_
      change Δ ⊢[PRAAx] address p' (var 0) e'*inst2 f (var 0) y' ≐
        sg e'*(eqb (fstT (pairT j' y')) (var 0)*inst2 f (var 0) (sndT (pairT j' y')))
      exact (mul_assoc _ _ _).eqTrans target.eqSymm)
  refine integral.eqTrans (.orE (lt_or_le j N) ?_ ?_)
  · ipra_branch inside
    have mask := Common.sg_of_one_le (Common.one_le_monus_of_lt j N inside)
    have search := sum_delta f (x := y) inside
    refine (congrMul (.eqRefl _) search).eqTrans ?_
    dsimp only [powerTerm]
    ipra_rw [mask]
    ipra_ring
  · ipra_branch outside
    have mask := (Common.congrSg outside).eqTrans sg_zero
    refine (congrMul (.eqRefl _) (sum_delta_zero f outside)).eqTrans ?_
    dsimp only [powerTerm]
    ipra_rw [mask]
    ipra_ring

def denseBody (f : PTm 2) : PTm 2 :=
  ppI (fstT (var 1)) (var 0)*inst2 f (var 0) (sndT (var 1))

def powerBody (f : PTm 2) : PTm 2 :=
  powerTerm f (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

theorem dense_at (f : PTm 2) (j p y : PTm n) :
    Γ ⊢[PRAAx] inst2 (denseBody f) j (pairT p y) ≐ ppI p j*inst2 f j y := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT p y] (ppI (fstT (var 1)) (var 0)*inst2 f (var 0) (sndT (var 1))) ≐ _
  simp only [ppI,val,Search.mu,sg,pw,PTm.subst_mul,PTm.subst_monus,subst_eqb,
    subst_inst2,subst_ap2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt.congrPpI
    (fst_pair p y) (.eqRefl j)) (congrInst2 f (.eqRefl j) (snd_pair p y))

theorem power_at (f : PTm 2) (e N p y : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerBody f) e (pairT N (pairT p y)) ≐ powerTerm f N p e y := by
  simp only [powerBody,inst2,subst_powerTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let z := pairT N (pairT p y)
  have tail : Γ ⊢[PRAAx] sndT z ≐ pairT p y := snd_pair N (pairT p y)
  ipra_congr (powerTerm f (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair N (pairT p y),(congrFst tail).eqTrans (fst_pair p y),.eqRefl e,
      (congrSnd tail).eqTrans (snd_pair p y)] using [subst_powerTerm]

/-- Reindex a finite sum on positive powers of any base at least two. -/
theorem exchange (f : PTm 2) (N p y : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] ap2 (sumF (denseBody f)) N (pairT p y) ≐
      ap2 (sumF (powerBody f)) (binaryLength N) (pairT N (pairT p y)) := by
  let L := binaryLength N
  have first := sum_congr_bounded (denseBody f) (oB (matrix f)) (pairT p y) (pairT L (pairT p y)) N (by
    ipra_enter [hi] with [hp] using [L,subst_binaryLength]
    exact (dense_at f (var 0) (Syn.shift p) (Syn.shift y)).eqTrans
      (row_at f (var 0) (Syn.shift N) (Syn.shift p) (Syn.shift y) hp hi).eqSymm)
  refine first.eqTrans ((fubini (matrix f) N L (pairT p y)).eqTrans ?_)
  ipra_sum_congr [_hi]
  exact (column_at f (var 0) (Syn.shift N) (Syn.shift p) (Syn.shift y)).eqTrans
    (power_at f (var 0) (Syn.shift N) (Syn.shift p) (Syn.shift y)).eqSymm

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerFold

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerFold
export LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerFold
  (subst_powerTerm denseBody powerBody dense_at power_at exchange)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerFold
