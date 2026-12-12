import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDual

/-! Sum the scalar comparison over a list of dual matrices.
The result uses the unnormalized Fourier sum, so even the
empty list is covered by the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (natScale natScale_as_product subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassMass (unitPhase subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def probe (X : PTm 2) : PTm 2 :=
  let k := fstT (var 1)
  let p := fstT (fstT k)
  let N := sndT (fstT k)
  let s := fstT (sndT k)
  let a := sndT (sndT k)
  unitPhase p zero (tracePair p N s (inst2 X (var 0) (sndT (var 1))) a)

def fourier (X : PTm 2) (p N s a H z : PTm n) :=
  sum (probe X) H (pairT (args p N s a) z)

def dualRow (X : PTm 2) : PTm 2 :=
  let k := fstT (fstT (fstT (var 1)))
  let p := fstT (fstT k)
  let N := sndT (fstT k)
  let a := fstT (sndT k)
  let g := sndT (sndT k)
  let s := sndT (fstT (fstT (var 1)))
  let x := inst2 X (var 0) (sndT (var 1))
  let b := twoSided p N s (reciprocal p N s g) g x
  sum scalarRow (pred p) (dualKey p N s a b (sndT (fstT (var 1))))

def comparisonSum (X : PTm 2) (p N s a g u H z : PTm n) :=
  sum (dualRow X) H (pairT (dualKey p N s a g u) z)

ipra_subst fourier [subst_sum]
ipra_subst comparisonSum [subst_sum]

theorem probe_at (X : PTm 2) (p N s a z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (probe X) i (pairT (args p N s a) z) ≐
      unitPhase p zero (tracePair p N s (inst2 X i z) a) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (args p N s a) z] (probe X) ≐ _
  simp only [probe,args,PTm.subst_zero,subst_unitPhase,subst_tracePair,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_unitPhase,subst_tracePair,subst_inst2]

theorem dualRow_at (X : PTm 2) (p N s a g u z i : PTm n) :
    let b := twoSided p N s (reciprocal p N s g) g (inst2 X i z)
    Γ ⊢[PRAAx] inst2 (dualRow X) i (pairT (dualKey p N s a g u) z) ≐
      sum scalarRow (pred p) (dualKey p N s a b u) := by
  intro b
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (dualKey p N s a g u) z] (dualRow X) ≐ _
  unfold b
  simp only [dualRow,subst_sum,PTm.subst_pred,subst_dualKey,subst_twoSided,subst_reciprocal,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [args,dualKey,subst_sum,subst_dualKey,subst_twoSided,subst_reciprocal,subst_inst2]

theorem comparison_total (X : PTm 2) (p N s a g u H z : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hu : Γ ⊢[PRAAx] lt u p) :
    let b := twoSided p N s g (reciprocal p N s g) a
    Γ ⊢[PRAAx] comparisonSum X p N s a g u H z ≐
      natScale (pred p) (qmul (point (unitPhase p zero u)) (fourier X p N s b H z)) := by
  intro b
  refine Prf.eqTrans ?_ (natScale_as_product _ _).eqSymm
  unfold b comparisonSum fourier
  ipra_qsum_congr [hi] with [f,hu] using [subst_field,subst_dualKey,subst_args,subst_twoSided,
    subst_reciprocal,subst_unitPhase,subst_point,subst_naturalPoint]
  refine (dualRow_at X _ _ _ _ _ _ _ _).eqTrans ?_
  refine (dual_entry _ _ _ _ _ _ _ f hu).eqTrans ?_
  exact (natScale_as_product _ _).eqTrans
    (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (probe_at X _ _ _ _ _ _).eqSymm))

#print axioms dualRow_at
#print axioms comparison_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
