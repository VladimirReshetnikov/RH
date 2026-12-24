import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PowerDilationComparison
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Comparing counts at an arbitrary integral multiple of a cutoff

The estimate under a dilation by j controls the count at j^d v.
Monotonicity and the integer mesh extend it to cv for any positive
index c. No real d-th root is used. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)

def dilationError (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) (d v A : PTm 1) : Prop :=
  ∀ j, le one j ∈ theory M x →
    close (pw j d * A) (S (pw j d * v)) (pw j d * S v) ∈ theory M x

def increasing (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) : Prop :=
  ∀ s t, le s t ∈ theory M x → le (S s) (S t) ∈ theory M x

theorem dilationError.at_index {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1} {d v c A B : PTm 1}
    (base : dilationError M x S d v A) (full : dilationError M x S d (c*v) B)
    (mono : increasing M x S) (hd : le one d ∈ theory M x) (hc : le one c ∈ theory M x) :
    close (c*A+B) (S (c*v)) (c*S v) ∈ theory M x := by
  let q := mesh d c (S v+A)
  let p := lowerScale q d c
  have hq : le one q ∈ theory M x := of_derivation .nil (Common.one_le_succ _)
  have hp : le one p ∈ theory M x := by
    ipra_derive [hd,hc,hq]
    exact IntegerRoot.positive (Common.one_le_mul _ _ (pw_one_le hq d) hc) hd
  have l := base p hp
  have m := full q hq
  have r := base (succ p) (of_derivation .nil (Common.one_le_succ _))
  have lo := mono (pw p d*v) (pw q d*(c*v)) (by
    ipra_derive [hd]
    exact le_congr (.eqRefl _) (mul_assoc _ _ _)
      (mul_le_mul_right v (IntegerRoot.bounds _ hd).andE₁))
  have hi := mono (pw q d*(c*v)) (pw (succ p) d*v) (by
    ipra_derive [hd]
    exact le_congr (mul_assoc _ _ _) (.eqRefl _)
      (mul_le_mul_right v (le_of_lt (IntegerRoot.bounds _ hd).andE₂)))
  ipra_derive [hd,lo,hi,l,m,r]
  exact compare_scaled c (S v) (S (c*v)) A B hd _ _ _ lo hi l m r

#print axioms dilationError.at_index

end LeanProofs.IPRA.Analysis.LatticeCount
