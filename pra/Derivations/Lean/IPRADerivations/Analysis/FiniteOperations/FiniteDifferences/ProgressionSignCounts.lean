import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSigns

/-! # Sign counts along two arithmetic progressions

Over L blocks of width q take one sample at each fixed offset.
The error bound d is independent of both q and L. The endpoints
are allowed, so consecutive blocks can share a sample point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open NaturalDistance

def progression (q r : PTm 1) : PTm 2 := inst1 q (var 1) * var 0 + inst1 r (var 1)

theorem progression_at (q r i : PTm 1) :
    inst2 (progression q r) i (var 0) = q*i+r := by
  simp only [progression,inst2,PTm.subst_add,PTm.subst_mul,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

def sampledSum (f : PTm 2) (q r L : PTm 1) : PTm 1 :=
  ap2 (sumF (sample f (progression q r))) L (var 0)

variable {M : PRAModel} {x : M.V} {q r s L N : PTm 1}

theorem blocks (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x)
    (endpt : le (q*L) N ∈ theory M x) :
    intervals M x (progression q r) (progression q s) (progression q zero) L N (var 0) := by
  intro i hi
  simp only [progression_at]
  have fit (t : PTm 1) (ht : le t q ∈ theory M x) :
      le (q*i+zero) (q*i+t) ∈ theory M x ∧ le (q*i+t) (q*succ i+zero) ∈ theory M x := by
    refine ⟨of_derivation .nil (add_le_add_left _ (zero_le _)), ?_⟩
    ipra_derive [ht]
    exact le_congr (.eqRefl _) ((mul_succ _ _).eqSymm.eqTrans (add_zero _).eqSymm)
      (add_le_add_left _ ht)
  exact ⟨(fit r hr).1,(fit r hr).2,(fit s hs).1,(fit s hs).2,
    ipra_fact [hi,endpt] => le_trans
      (le_congr (add_zero _).eqSymm (.eqRefl _) (mul_le_mul_left q hi)) endpt⟩

theorem controls.progressions {f g : PTm 2} (h : controls M x f g N (var 0))
    (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x)
    (endpt : le (q*L) N ∈ theory M x) :
    le (absd (sampledSum f q r L) (sampledSum f q s L) + inst2 g (q*L) (var 0))
      (inst2 g zero (var 0)) ∈ theory M x := by
  have total := h.interlaced _ _ _ _ (blocks hr hs endpt)
  simp only [progression_at] at total
  ipra_derive [total]
  ipra_rw [add_zero (q*L),add_zero (q*zero),mul_zero q] at total using [subst_inst2]
  exact total

theorem differences.progressions {f : ZT 2} {d : PTm 1} (h : differences M x f d N)
    (hr : le r q ∈ theory M x) (hs : le s q ∈ theory M x)
    (endpt : le (q*L) N ∈ theory M x) :
    le (absd (sampledSum (sign f) q r L) (sampledSum (sign f) q s L)) d ∈ theory M x :=
  h.interlaced _ _ _ _ (blocks hr hs endpt)

#print axioms blocks
#print axioms controls.progressions
#print axioms differences.progressions

end LeanProofs.IPRA.Analysis.RowVariation
