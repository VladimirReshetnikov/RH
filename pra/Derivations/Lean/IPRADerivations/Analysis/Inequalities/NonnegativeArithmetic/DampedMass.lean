import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryRank
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalGeometricStep

/-! # Total mass of ranked damped weights

After b blocks of m doublings the total plus 2mC/2^b is at most
C+2mC. This invariant avoids summing an infinite geometric series. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalFiniteSum (sum window window_block window_zero window_congr subst_window)
open RationalNonnegativePowers (fraction_congr)
open RationalOrderLaws (add_fractions_le rationalLE_add_nonneg geometric_step drop_fraction)

variable {M : PRAModel} {x : M.V} {H W : PTm 2} {C m V y : PTm 1}

theorem ranked.damped_mass (data : ranked M x H W C m V y) (hc : le one C ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    rationalLE (sum W (C*pw two (m*V)) y) (fraction (C+two*(m*C)) one) ∈ theory M x := by
  let T := fraction (C+two*(m*C)) one
  let R := two*(m*C)
  let P := fun b => rationalLE (add (window W C (m*b) y) (fraction R (pw two b))) T ∈ theory M x
  let φ : Fm PTm 2 := rationalLE (add
    (window W (Syn.shift C) (Syn.shift m*var 0) (Syn.shift y))
    (fraction (Syn.shift R) (pw two (var 0)))) (Syn.shift T)
  suffices bound : P V by
    unfold P at bound
    exact ipra_fact [bound] => drop_fraction (pw_one_le Common.one_le_two V) bound
  refine bounded_induction (P := P) (M := M) (x := x) (φ := φ) V (.qf trivial) ?_ ?_ ?_
  · intro b
    simp only [φ,P,subst_rationalLE,subst_add,subst_window,subst_fraction,pw,subst_ap2,
      two,one,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift]
  · unfold P
    ipra_derive [start := data.start.2]
    refine rationalLE_congr (add_congr
      ((window_congr W C y (mul_zero m)).eqTrans (window_zero W C y)).eqSymm
      (fraction_congr (.eqRefl _) (pw_zero two).eqSymm)) (.eqRefl _) ?_
    exact transitive (rationalLE_add_nonneg start (reflexive _))
      (add_fractions_le (le_refl _) (le_refl _))
  · intro b hb ih
    have hd : le one (pw two b) ∈ theory M x := by
      ipra_derive []
      exact pw_one_le Common.one_le_two _
    have step := window_block (f := W) (C := C) (s := m*b) (k := m) (y := y) hd
      fun j hj i hi => (data.slice hc hm (by ipra_derive []; exact le_add_right (m*b) j)
        (by ipra_derive [hb,hj]; ipra_le sl hj + 𝔞 m * sl hb) hi).2
    unfold P at ih ⊢
    ipra_derive [hd,ih,step]
    exact rationalLE_congr (add_congr (window_congr W C y (mul_succ m b).eqSymm)
      (fraction_congr (.eqRefl _) (pw_succ two b).eqSymm)) (.eqRefl _)
      (geometric_step hd ih step)

#print axioms ranked.damped_mass

end LeanProofs.IPRA.Analysis.BinaryDamping
