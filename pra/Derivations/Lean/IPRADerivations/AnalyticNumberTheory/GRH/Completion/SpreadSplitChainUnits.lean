import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainFlag

/-! The digit multiplier lies in the nonzero residue interval.
All accepted bases of a given test have the same product
of edge entries, including the empty chain. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadKrylov (flag cutAt crossing subst_crossing subst_cutAt units extraLevels sameProduct)
open SpreadClassMass (pred_pos residue_cases)
open SpreadKrylov (equalMod same_prefix)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_unit (p d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] gcd (chainScalar p d) p ≐ one := by
  have small := (div_mod_at (x := d) (Common.pos_of_one_le (pred_pos pr.andE₁))).andE₂
  have fit : Γ ⊢[PRAAx] lt (chainScalar p d) p :=
    lt_congr (.eqRefl _) (Common.pos_of_two_le pr.andE₁).eqSymm (Order.succ_le_succ small)
  ipra_cases (residue_cases pr fit) as [z,unit]
  · exact succ_ne_zero' _ z
  · exact unit

theorem scalar_units (F : PTm 2) (p r k s d g l x : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l)
    (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] units (scalarTable F) p (r+r) x := by
  unfold units
  ipra_enter [ht] with [src,pr] using [subst_chainData,Fermat.subst_prime]
  exact (congrGcd (scalar_entry _ _ _ _ _ _ _ _ _ _ src) (.eqRefl _)).eqTrans
    (scalar_unit _ (Syn.shift d) pr)

theorem shared_scalars (F : PTm 2) (p r k s d g h l x y : PTm n)
    (a : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l)
    (b : Γ ⊢[PRAAx] inst2 F zero y ≐ chainData p r k s d h l) :
    Γ ⊢[PRAAx] equalMod (scalarTable F) p (r+r) x y := by
  unfold equalMod
  ipra_enter [hi] with [a,b] using [subst_chainData]
  exact congrAp2 remF ((scalar_entry _ _ _ _ _ _ _ _ _ _ a).eqTrans
    (scalar_entry _ _ _ _ _ _ _ _ _ _ b).eqSymm) (.eqRefl _)

theorem shared_product (F : PTm 2) (p r k s d g h l x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l)
    (b : Γ ⊢[PRAAx] inst2 F zero y ≐ chainData p r k s d h l) :
    Γ ⊢[PRAAx] sameProduct (scalarTable F) p (r+r) x y :=
  same_prefix _ _ _ _ _ _ hp (shared_scalars _ _ _ _ _ _ _ _ _ _ _ a b) (le_refl _)

#print axioms scalar_unit
#print axioms scalar_units
#print axioms shared_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
