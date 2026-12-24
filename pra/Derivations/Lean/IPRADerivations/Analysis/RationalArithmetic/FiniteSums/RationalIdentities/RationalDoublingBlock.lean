import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDyadicSlice
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # A block of successive doublings

A contribution at most C/D at each doubling gives an increment
of at most kC/D over k consecutive doublings. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalOrderLaws (start_increment add_increment)

variable {M : PRAModel} {x : M.V} {f : PTm 2} {C s k y D : PTm 1}

theorem window_block (hd : le one D ∈ theory M x)
    (rows : ∀ j, lt j k ∈ theory M x → ∀ i, lt i (C*pw two (s+j)) ∈ theory M x →
      rationalLE (inst2 f (C*pw two (s+j)+i) y) (fraction one (D*pw two (s+j))) ∈ theory M x) :
    rationalLE (window f C (s+k) y) (add (window f C s y) (fraction (k*C) D)) ∈ theory M x := by
  let φ : Fm PTm 2 := rationalLE (window f (Syn.shift C) (Syn.shift s + var 0) (Syn.shift y))
    (add (Syn.shift (window f C s y)) (fraction (var 0 * Syn.shift C) (Syn.shift D)))
  let P := fun j => rationalLE (window f C (s+j) y)
    (add (window f C s y) (fraction (j*C) D)) ∈ theory M x
  refine bounded_induction (P := P) (M := M) (x := x) (φ := φ) k (.qf trivial) ?_ ?_ ?_
  · intro j
    simp only [φ,P,subst_rationalLE,subst_window,subst_add,subst_fraction,PTm.subst_add,
      PTm.subst_mul,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive [hd]
    exact rationalLE_congr (window_congr f C y (add_zero s).eqSymm) (.eqRefl _)
      (start_increment _ _ hd)
  · intro j hj ih
    unfold P at ih ⊢
    ipra_derive [hd,ih,step := window_step hd (rows j hj)]
    exact add_increment hd (by ipra_le!) ih
      (rationalLE_congr (window_congr f C y (add_succ s j).eqSymm) (.eqRefl _) step)

#print axioms window_block

end LeanProofs.IPRA.Analysis.RationalFiniteSum
