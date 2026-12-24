import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Linear identities between rational finite sums

The summands can use independent parameters. The pointwise equality and
the conclusion are both equalities of rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalSumLinearity

open_ipra
open RationalAlgebra (add_congr)
open RationalArithmetic (add multiply)
open RationalFiniteSum (sum)
open RationalSumAdditivity (addedBody added_term sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_mul_at (A B : PTm 2) (i x y c : PTm n) :
    Γ ⊢[PRAAx] inst2 (addedBody A (scaledBody B)) i (pairT x (pairT c y)) ≐
      add (inst2 A i x) (multiply c (inst2 B i y)) :=
  (added_term A (scaledBody B) i x (pairT c y)).eqTrans
    (add_congr (.eqRefl _) (scaled_term B i c y))

private theorem add_mul_sum (A B : PTm 2) (N x y c : PTm n) :
    Γ ⊢[PRAAx] sum (addedBody A (scaledBody B)) N (pairT x (pairT c y)) ≐
      add (sum A N x) (multiply c (sum B N y)) :=
  (sum_additive A (scaledBody B) N x (pairT c y)).eqTrans
    (add_congr (.eqRefl _) (sum_homogeneous B N c y))

theorem sum_add_mul_eq (A B F : PTm 2) (N x y z c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      add (inst2 A (var 0) (Syn.shift x))
        (multiply (Syn.shift c) (inst2 B (var 0) (Syn.shift y))) ≐
      inst2 F (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] add (sum A N x) (multiply c (sum B N y)) ≐ sum F N z := by
  refine (add_mul_sum A B N x y c).eqSymm.eqTrans (RationalKernel.sum_eq _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  exact (add_mul_at A B _ _ _ _).eqTrans (h.allOpen.wk.impE hi)

theorem sum_add_mul_eq_mul (A B E : PTm 2) (N x y w c k : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      add (inst2 A (var 0) (Syn.shift x))
        (multiply (Syn.shift c) (inst2 B (var 0) (Syn.shift y))) ≐
      multiply (Syn.shift k) (inst2 E (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] add (sum A N x) (multiply c (sum B N y)) ≐ multiply k (sum E N w) := by
  refine (sum_add_mul_eq A B (scaledBody E) N x y (pairT k w) c ?_).eqTrans
    (sum_homogeneous E N k w)
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  exact (h.allOpen.wk.impE hi).eqTrans (scaled_term E _ _ _).eqSymm

theorem sum_add_mul_eq_add_mul (A B D E : PTm 2) (N x y z w c k : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      add (inst2 A (var 0) (Syn.shift x))
        (multiply (Syn.shift c) (inst2 B (var 0) (Syn.shift y))) ≐
      add (inst2 D (var 0) (Syn.shift z))
        (multiply (Syn.shift k) (inst2 E (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] add (sum A N x) (multiply c (sum B N y)) ≐
      add (sum D N z) (multiply k (sum E N w)) := by
  refine (sum_add_mul_eq A B (addedBody D (scaledBody E)) N x y (pairT z (pairT k w)) c ?_).eqTrans
    (add_mul_sum D E N z w k)
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  exact (h.allOpen.wk.impE hi).eqTrans (add_mul_at D E _ _ _ _).eqSymm

#print axioms sum_add_mul_eq
#print axioms sum_add_mul_eq_mul
#print axioms sum_add_mul_eq_add_mul

end LeanProofs.IPRA.Analysis.RationalSumLinearity
