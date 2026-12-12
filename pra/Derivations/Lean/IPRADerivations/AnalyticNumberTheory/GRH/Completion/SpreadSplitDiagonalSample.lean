import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalPhase

/-! Apply the trace rule at the computed conjugate. The
character program sees the very same external data as at
the original point. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open SpreadClassMass (sampleAt subst_sampleAt)
open SpreadKrylov (cut cut_before cut_after subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def rawAt (Y Z : PTm 2) (p N s G r k z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    inst2 Y (var 0) (Syn.shift z) ≐ response Z (Syn.shift p) (Syn.shift r) (Syn.shift k)
      (Syn.shift s) (Syn.shift z) (groupWord (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0)))

def raw (Y Z : PTm 2) (p r k s z : PTm n) :=
  let N := dimension r k
  rawAt Y Z p N s (survivors p N s) r k z

ipra_subst rawAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst raw

private theorem word_congr (p N s : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] groupWord p N s u ≐ groupWord p N s v := by
  ipra_rw [e] using [subst_groupWord]

theorem read_conjugate (p N s z g i D : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) (hg : Γ ⊢[PRAAx] lt g (survivors p N s))
    (e : Γ ⊢[PRAAx] groupWord p N s g ≐ D) :
    let t := inst2 conjugate i (pairT g (pairT (parameters p N s) z))
    Γ ⊢[PRAAx] lt t (survivors p N s) ⋏
      groupWord p N s t ≐ forward p N s D (groupWord p N s i) := by
  intro t
  have b := word_belongs _ _ _ _ f hg
  have h := transport_read _ _ _ _ _ _ f b (inverse_belongs _ _ _ _ f b) hi
  have a := run _ _ _ _ _ _ _ i (conjugate_program (Γ := Γ) p N s g z)
  have u : Γ ⊢[PRAAx] reciprocal p N s (groupWord p N s g) ≐ reciprocal p N s D := by
    ipra_rw [e] using [subst_reciprocal]
  refine .andI (lt_congr a.eqSymm (.eqRefl _) h.andE₁) ?_
  exact (word_congr p N s a).eqTrans (h.andE₂.eqTrans (change_congr _ _ _ e u (.eqRefl _)))

theorem sample (Y Z : PTm 2) (p r k s d i j : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hi : Γ ⊢[PRAAx] lt i (survivors p (dimension r k) s)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let z := key p r k s d
    let x := groupWord p N s i
    (Γ ⊢[PRAAx] raw Y Z p r k s z) →
    (Γ ⊢[PRAAx] sampleAt Y conjugate selector G (parameters p N s) z i j ≐
      cut (slot p r k s x) (pw p (upper r k*s)) (inst2 Z (rem (phase p r k s x * succ j) p) z) qzero) := by
  intro N G z x h
  let w := SpreadClassMass.args G (parameters p N s) z
  let g := inst2 selector j (pairT w z)
  let t := inst2 conjugate i (pairT g (pairT (parameters p N s) z))
  have f : Γ ⊢[PRAAx] field p N := .andI pr.andE₁ (.andI (by ipra_le! using [N,dimension]) pr)
  have b := select_rank p r k s d w j pr hj
  have c := read_conjugate p N s z g i _ f hi b.andE₁ b.andE₂
  have ht := c.andE₁
  ipra_specialize h at t as v with [ht] using [raw,rawAt,subst_response,subst_groupWord]
  exact v.eqTrans (response_change Z p r k s z (succ j) x _ f (scalar_unit _ _ pr hj)
    (word_belongs _ _ _ _ f hi) c.andE₂)

#print axioms read_conjugate
#print axioms sample

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
