import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPhaseTable

/-! The support index determines both branches of the expected
trace. A single entry identity for each nonzero scalar implies
the averaged trace formula, including off the support. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum subst_sum)
open SpreadClassMass (sampleAt subst_sampleAt readPhase subst_readPhase torusSum subst_torusSum
  unitPhase subst_unitPhase supported unsupported selection)
open SpreadClassMass.Lines (phaseTrace)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (cut cut_before cut_after subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Phase

def check (Y R Z : PTm 2) (G p x y i u a B : PTm n) :=
  Fm.all (lt (var 0) (pred (Syn.shift p)) ⟶
    sampleAt Y conjugate R (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0) ≐
    cut (Syn.shift a) (Syn.shift B)
      (inst2 Z (rem (Syn.shift u * succ (var 0)) (Syn.shift p)) (Syn.shift y)) qzero)

ipra_subst check [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem read_check (Y R Z : PTm 2) (G p x y i u a B : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hu : Γ ⊢[PRAAx] lt u p) (h : Γ ⊢[PRAAx] tableLaw Z p y)
    (e : Γ ⊢[PRAAx] check Y R Z G p x y i u a B) :
    Γ ⊢[PRAAx] readPhase p u (torusSum Y conjugate R G p x y i)
      (cut a B (unitPhase p zero u) qzero) := by
  ipra_cases (lt_or_le a B) as [inside,off] with [e,pr,hu,h]
  · ipra_rw [cut_before _ _ inside] using [subst_readPhase]
    refine table_read _ _ _ _ _ _ _ _ _ pr hu h ?_
    unfold samples
    ipra_enter [hj] with [inside] using [subst_sampleAt]
    have eq := e.allOpen
    simp only [List.map_cons,Fm.shift,Syn.shift,subst_lt] at eq
    exact (eq.wk.impE hj).eqTrans (cut_before _ _ inside)
  · ipra_rw [cut_after _ _ off] using [subst_readPhase]
    refine unsupported _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hj] with [off] using [subst_sampleAt,subst_qzero]
    have eq := e.allOpen
    simp only [List.map_cons,Fm.shift,Syn.shift,subst_le] at eq
    exact (eq.wk.impE hj).eqTrans (cut_after _ _ off)

def residue : PTm 2 :=
  let w := sndT (var 1)
  inst2 (formCode blockDigits) (inst2 (reverseIndex blockDigits blockReader) (var 0) w) (sndT w)

theorem residue_at (p N s u d i : PTm n) :
    Γ ⊢[PRAAx] inst2 residue i (pairT d (input p N s u)) ≐
      inst2 (formCode blockDigits) (inst2 (reverseIndex blockDigits blockReader) i (input p N s u)) u := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT d (input p N s u)] residue ≐ _
  simp only [residue,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold input
  ipra_pair_simp using [subst_inst2]

#print axioms read_check
#print axioms residue_at

end Phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
