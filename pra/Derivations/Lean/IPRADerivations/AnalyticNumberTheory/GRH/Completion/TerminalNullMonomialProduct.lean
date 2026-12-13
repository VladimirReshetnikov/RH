import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftUnits
import IPRADerivations.Core.SumTactics

/-! Evaluate any finite product of basis powers. The bound on the
sum of exponents suffices for every prefix of the product fold. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monomialFactors (f g : PTm 2) (F m x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ inst2 f (var 0) (Syn.shift x) ≐
    coordinateVector (Syn.shift F) (inst2 g (var 0) (Syn.shift y)))
ipra_subst monomialFactors [Syn.subst_shift,Syn.shift_subst,subst_coordinateVector,subst_inst2]

theorem monomial_factor_at (f g : PTm 2) (F m x y i : PTm n)
    (h : Γ ⊢[PRAAx] monomialFactors f g F m x y) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 f i x ≐ coordinateVector F (inst2 g i y) := by
  ipra_elim h at i with [hi] using [monomialFactors,subst_coordinateVector,subst_inst2]

theorem lifted_product_monomial (f g : PTm 2) (p F S H m x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (bound : Γ ⊢[PRAAx] lt (ap2 (sumF g) m y) F)
    (h : Γ ⊢[PRAAx] monomialFactors f g F m x y) :
    Γ ⊢[PRAAx] liftedProduct f p F S H m x ≐ coordinateVector F (ap2 (sumF g) m y) := by
  ipra_induct_upto m using [subst_liftedProduct,subst_coordinateVector]
  · have hF := le_trans (Common.one_le_succ _) bound
    refine (product_fold_zero f _ _ _ _ _).eqTrans ?_
    refine (lift_unit_monomial p F S H hp hF).eqTrans ?_
    exact monomial_congr F (sum_zero g y).eqSymm
  · ipra_step [ih,hi] with [hp,bound,h] using [Fermat.subst_prime,subst_liftedProduct,
      subst_coordinateVector,subst_monomialFactors]
    ipra_scope i sh Δ shifting [p,F,S,H,m,x,y]
    have last := monomial_factor_at f g F' m' x' y' i h hi
    have split := SumTactics.sum_split_of_le g (x := y') hi
    have sub := le_congr (.eqRefl _) split.eqSymm (le_add_right _ _)
    have low := lt_congr (sum_succ' g i y') (.eqRefl _) (lt_of_le_of_lt sub bound)
    refine (product_fold_succ f _ _ _ _ i _).eqTrans ?_
    refine (product_congr _ _ _ ih last).eqTrans ?_
    refine (lift_mul_monomial p' F' S' H' _ _ hp low).eqTrans ?_
    exact monomial_congr F' (sum_succ' g i y').eqSymm

#print axioms monomial_factor_at
#print axioms lifted_product_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
