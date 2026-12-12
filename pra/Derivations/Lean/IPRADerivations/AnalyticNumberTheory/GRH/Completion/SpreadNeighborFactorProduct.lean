import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborUnitFactor

/-! Evaluate the running products of a nonempty word of
unitriangular factors. An input pairs the number of multiplications
with a sequence of factor codes starting at position zero. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRightMapRank (rightMap subst_rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def letter (e N k : PTm n) := factor (entry (sndT e) k) N

def start : PTm 1 := letter (sndT (var 0)) (fstT (var 0)) zero

def advance : PTm 3 :=
  let e := sndT (var 2)
  let N := fstT (var 2)
  rightMap (var 1) (letter e N (succ (var 0))) N N N

def running (e N k : PTm n) := ap2 (rec2 start advance) k (pairT N e)

ipra_subst letter [subst_entry,subst_factor]
ipra_subst running

theorem running_zero (e N : PTm n) : Γ ⊢[PRAAx] running e N zero ≐ letter e N zero := by
  refine (rec2_zero start advance (pairT N e)).eqTrans ?_
  simp only [start,subst_letter,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,PTm.subst_zero]
  ipra_rw [fst_pair,snd_pair] using [subst_letter]

theorem running_step (e N k : PTm n) :
    Γ ⊢[PRAAx] running e N (succ k) ≐ rightMap (running e N k) (letter e N (succ k)) N N N := by
  refine (rec2_succ start advance k (pairT N e)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 advance k (running e N k) (pairT N e) ≐ _
  ipra_eval [advance,subst_letter,subst_rightMap]

#print axioms running_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisVolume
