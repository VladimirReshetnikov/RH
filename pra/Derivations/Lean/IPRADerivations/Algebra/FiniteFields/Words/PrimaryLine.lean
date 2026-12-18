import IPRADerivations.Foundations.SignedBlocks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwistPermutation
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTwist

/-! # A primary weight cancels over the shear row of a proper cyclic subspace -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open WordField (valid base subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H k l t D T Z X y : PTm n}

variable {g : ZB}

def lineValues (g : ZB) (p N d H k l t D T Z y : PTm n) :=
  let s := fun u : PTm n => Syn.shift u
  Fm.all (lt (var 0) (size (s p) one (s t)) ⟶ ZT.eq (g.val (var 0) (s y))
    (primaryValue (s p) (s N) (s d) (s H) (triangular (s p) (s N) (s k) (s t) (s D)
      (lineBlock (s p) (s k) (s l) (s t) (s D) (s Z) (var 0)) (s T))))

ipra_subst lineValues [Syn.shift_subst,Syn.subst_shift,subst_size,ZT.subst_eq,ZB.subst_val,
  subst_primaryValue,subst_triangular,subst_lineBlock]

theorem lineValues_at (e : Γ ⊢[PRAAx] lineValues g p N d H k l t D T Z y)
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) :
    Γ ⊢[PRAAx] ZT.eq (g.val X y)
      (primaryValue p N d H (triangular p N k t D (lineBlock p k l t D Z X) T)) := by
  ipra_elim e at X with [hx] using [lineValues,subst_size,ZT.subst_eq,ZB.subst_val,
    subst_primaryValue,subst_triangular,subst_lineBlock]

theorem primary_line_sum (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt D (size p k k)) (b : Γ ⊢[PRAAx] lt T (size p t t))
    (c : Γ ⊢[PRAAx] companion p k D) (r : Γ ⊢[PRAAx] frameTest p k k D ≐ one)
    (e : Γ ⊢[PRAAx] lineValues g p N d H k l t D T Z y) :
    Γ ⊢[PRAAx] ZT.eq (g.sum (size p one t) y) (ZT.ofNat zero) := by
  have hp := base h
  have u := le_trans Common.one_le_two hp
  have w := Common.pos_of_one_le (zero_lt one t u)
  have m := vertical_size p t hk
  refine Foundations.SignedBlocks.cancel_repeated (Common.pos_of_one_le (zero_lt l t u)) w m
    (twistBody_range _ _ _ _ _ _ u) (twistBody_permutation t T Z hp hk c r) ?_
    (blockWeights_sum h hn (le_of_eq_add hk) ht a b)
  ipra_enter [hi] with [h,hn,hk,a,b,e,w,m] using [subst_size,subst_twistData,subst_lineValues,
    subst_valid,subst_inst2,subst_blockParameters,ZT.subst_eq,ZB.subst_val]
  ipra_rw [twistBody_at] using [ZT.subst_eq,ZB.subst_val]
  have hs := Foundations.FiniteSetExponential.fst_lt w (lt_congr (.eqRefl _) m hi)
  apply ZT.derive
  refine (ZT.toZ_eq (primary_lineTwist _ h hn hk a b (div_mod_at w).andE₂ hs)).trans ?_
  exact (ZT.toZ_eq (lineValues_at e (div_mod_at w).andE₂)).symm

#print axioms primary_line_sum

end LeanProofs.IPRA.Algebra.FiniteFields
