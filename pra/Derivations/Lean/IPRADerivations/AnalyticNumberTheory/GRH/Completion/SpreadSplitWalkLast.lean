import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalkOrbit

/-! Seed the reverse orbit with the last row of the inverse
matrix of the first-vector reference. The stored coordinates
are already residues, so the endpoint identity is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def lastSeed (V : PTm 2) : PTm 1 :=
  let z := var 0
  word (rows coordTable) (fstT (fstT z)) (sndT (fstT z)) (pairT (inst2 (vectorRef V) zero z) z)

def probes (V : PTm 2) := backward dualTable (lastSeed V)

theorem last_seed (V : PTm 2) (p N L x : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst1 (lastSeed V) z ≐
      word (rows coordTable) p N (pairT (inst2 (vectorRef V) zero z) z) := by
  intro z
  change Γ ⊢[PRAAx] Syn.subst ![z] (lastSeed V) ≐ _
  simp only [lastSeed,subst_word,subst_fstT,subst_sndT,subst_pairT,subst_inst2,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero]
  unfold z args
  ipra_pair_simp using [subst_word,subst_inst2]

theorem probe_entry (V : PTm 2) (p r k s d l v j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let z := key p r k s d l v
    let a := inst2 (vectorRef V) zero z
    Γ ⊢[PRAAx] inst2 (probes V) j (pairT (r+r) z) ≐ inst3 coordTable (r+r) j (pairT a z) := by
  intro z a
  let N := dimension r k
  let x := pairT v (pairT l (query p r k s d))
  have seed := last_seed (Γ := Γ) V p N (r+r) x
  have step := backward_at (Γ := Γ) dualTable (lastSeed V) p N (r+r) x j
  ipra_rw [seed] at step using [subst_digit]
  have e := step.eqTrans (read_word _ _ _ _ _ hp hj)
  have m := coord_row (Γ := Γ) p r k s d l v a j
  have b := (congrAp2 remF m (.eqRefl p)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂
  exact e.eqTrans (b.eqTrans (coord_entry _ _ _ _ _ _ _ _ _ _).eqSymm)

theorem probes_last (V : PTm 2) (p r k s d l v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] lastDual (probes V) coordTable (dimension r k) (r+r) (pairT (r+r) z)
      (pairT (inst2 (vectorRef V) zero z) z) := by
  dsimp only [lastDual]
  ipra_enter [hj] with [hp] using [subst_dimension,subst_key,subst_inst3]
  exact probe_entry _ _ _ _ _ _ _ _ _ hp hj

#print axioms probe_entry
#print axioms probes_last

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
