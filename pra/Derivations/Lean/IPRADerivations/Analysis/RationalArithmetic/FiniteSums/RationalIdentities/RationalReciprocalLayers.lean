import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalReciprocalPowerTail
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # A finite reciprocal sum with a lower cutoff

At length i the remaining fraction is a / max(u,i+1). Before the cutoff
it stays constant. Each subsequent row accounts for its exact decrease. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open LeanProofs.IPRA.Foundations.RangeMaximum
  (maxT subst_maxT maxT_eq_left maxT_eq_right le_maxT_r)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open RationalAlgebra (add_congr add_associative)
open RationalArithmetic (add subst_add)
open RationalNonnegativePowers (fraction_congr)
open RationalNormalForm (normalize_well_formed)
open RationalReciprocalPowerTail (zero_fraction)
open RationalSquareMajorant (fraction_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_cleared {a b c d e r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (cross : Γ ⊢[PRAAx] (a*d+c*b)*r ≐ e*(b*d)) :
    Γ ⊢[PRAAx] add (fraction a b) (fraction c d) ≐ fraction e r := by
  have bd := Common.one_le_mul _ _ hb hd
  refine (fraction_add a b c d hb hd).eqTrans ?_
  apply canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ bd)
    (normalize_well_formed _ _ hr) (fraction_represents _ _ bd) (fraction_represents _ _ hr) bd hr
  ipra_lc natEq cross

private theorem layer (a u s : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] add (fraction (a * eqb (monus u s) zero) (s * succ s))
      (fraction a (maxT u (succ s))) ≐ fraction a (maxT u s) := by
  have hs' := Common.one_le_succ (Γ := Γ) s
  refine add_cleared (Common.one_le_mul _ _ hs hs')
    (le_trans hs' (le_maxT_r _ _)) (le_trans hs (le_maxT_r _ _)) ?_
  ipra_cases (lt_or_le s u) as [off,on]
  · have bit := eqb_of_ne (a := monus u s) (b := zero)
      (Prf.impI (le_lt_absurd _ Prf.hyp0 off.wk))
    ipra_rw* [bit, maxT_eq_left (b := succ s) off, maxT_eq_left (le_of_lt off)]
    ipra_ring
  · have bit := eqb_of_eq (a := monus u s) (b := zero) on
    ipra_rw* [bit, maxT_eq_right (le_trans on (le_succ_self s)), maxT_eq_right on]
    ipra_ring

theorem reciprocal_layers {M : PRAModel} {x : M.V} {f : PTm 2} {a u m y : PTm 1}
    (hu : le one u ∈ theory M x) (high : le u (succ m) ∈ theory M x)
    (rows : ∀ t, lt t m ∈ theory M x →
      (term f t y ≐ fraction (a * eqb (monus u (succ t)) zero) (succ t * succ (succ t))) ∈ theory M x) :
    (add (sum f m y) (fraction a (succ m)) ≐ fraction a u) ∈ theory M x := by
  let P := fun i => (add (sum f i y) (fraction a (maxT u (succ i))) ≐ fraction a u) ∈ theory M x
  let φ : Fm PTm 2 := add (sum f (var 0) (Syn.shift y))
    (fraction (Syn.shift a) (maxT (Syn.shift u) (succ (var 0)))) ≐ Syn.shift (fraction a u)
  suffices total : P m by
    unfold P at total
    ipra_derive [total,high]
    exact (add_congr (.eqRefl _) (fraction_congr (.eqRefl _) (maxT_eq_right high)).eqSymm).eqTrans total
  refine bounded_induction (P := P) (M := M) (x := x) (φ := φ) m (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ, P, Fm.subst_eq, subst_add, subst_sum, subst_fraction, subst_maxT,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  · unfold P
    ipra_derive [hu]
    refine (add_congr ((RationalFiniteSum.sum_zero f y).eqTrans zero_fraction.eqSymm)
      (fraction_congr (.eqRefl a) (maxT_eq_left hu))).eqTrans ?_
    exact add_cleared (le_refl one) hu hu (by ipra_ring)
  · intro t ht ih
    unfold P at ih ⊢
    ipra_derive [ih,row := rows t ht]
    refine (add_congr (RationalFiniteSum.sum_succ f t y) (.eqRefl _)).eqTrans
      ((add_associative _ _ _).eqTrans ?_)
    exact (add_congr (.eqRefl _) ((add_congr row (.eqRefl _)).eqTrans
      (layer a u (succ t) (Common.one_le_succ t)))).eqTrans ih

#print axioms reciprocal_layers

end LeanProofs.IPRA.Analysis.RationalFiniteSum
