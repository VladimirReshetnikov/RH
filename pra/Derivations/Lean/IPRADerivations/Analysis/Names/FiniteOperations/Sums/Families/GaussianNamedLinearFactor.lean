import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumLift
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedLinearForm
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Core.LogicTactics

/-! # A scalar times a linear form on named coordinates

The vector, weights and scalar come with independent data. A target
family can use any addressing scheme that realizes the indicated triple
products. This allows the same array of products to serve both orders
of summation in matrix composition. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianNamedLinearFactor

open_ipra
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr
  subst_crossEquivalent)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open GaussianNamedFiniteSumFamilyMultiply (family_multiply_cross)
open GaussianNamedLinearForm (nameF data address address_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLift
  (liftRow lift_code lift_regular lift_sum point_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightRows (f g h F : PR 2) (t u v : PTm 2) (N x y z Z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    crossEquivalent (multiplyF (multiplyF g f) h) F
      (multiplyData (multiplyF g f) h
        (multiplyData g f (inst2 u (var 0) (Syn.shift y)) (inst2 t (var 0) (Syn.shift x))) (Syn.shift z))
      (inst2 v (var 0) (Syn.shift Z)))

def leftRows (f g h F : PR 2) (t u v : PTm 2) (N x y z Z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    crossEquivalent (multiplyF (multiplyF h g) f) F
      (multiplyData (multiplyF h g) f
        (multiplyData h g (Syn.shift z) (inst2 u (var 0) (Syn.shift y))) (inst2 t (var 0) (Syn.shift x)))
      (inst2 v (var 0) (Syn.shift Z)))

ipra_subst rightRows [Syn.shift_subst,Syn.subst_shift,subst_crossEquivalent,subst_multiplyData]
ipra_subst leftRows [Syn.shift_subst,Syn.subst_shift,subst_crossEquivalent,subst_multiplyData]

private def first : PTm 1 := fstT (var 0)
private def second : PTm 1 := sndT (var 0)

private theorem get_first (x z : PTm n) :
    Γ ⊢[PRAAx] inst1 first (pairT x z) ≐ x := by
  simp only [inst1,first,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

private theorem get_second (x z : PTm n) :
    Γ ⊢[PRAAx] inst1 second (pairT x z) ≐ z := by
  simp only [inst1,second,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  exact snd_pair _ _

private theorem term_at (f g h : PR 2) (t u : PTm 2) (i x y z : PTm n) :
    Γ ⊢[PRAAx] multiplyData (multiplyF g f) h
      (inst2 (liftRow (address f g t u) first) i (pairT (pairT x y) z))
      (inst1 second (pairT (pairT x y) z)) ≐
      multiplyData (multiplyF g f) h (multiplyData g f (inst2 u i y) (inst2 t i x)) z := by
  have a := lift_code (Γ := Γ) (address f g t u) first i _ _ (get_first (pairT x y) z)
  ipra_congr (multiplyData (multiplyF g f) h (var 0) (var 1) : PTm 2)
    with [a.eqTrans (address_at f g t u i x y),get_second (pairT x y) z] using [subst_multiplyData]

/-- The scalar follows the inner product in each summand. -/
theorem right (f g h F : PR 2) (t u v : PTm 2) (N x y z Z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (hh : Γ ⊢[PRAAx] pointCN h z) (rows : Γ ⊢[PRAAx] rightRows f g h F t u v N x y z Z) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (nameF f g t u) h) (GaussianNamedFiniteSumFamily.nameF F v)
      (multiplyData (nameF f g t u) h (data N x y) z) (GaussianNamedFiniteSumFamily.data N Z) := by
  have reg : Γ ⊢[PRAAx] regularRows (multiplyF g f) (address f g t u) N (pairT x y) := by
    ipra_enter [hi] with [hf,hg] using [subst_pairT]
    ipra_rw [address_at] using [subst_pointCN]
    exact multiply_fast _ _ _ _ (regular_at _ _ _ _ _ hg hi) (regular_at _ _ _ _ _ hf hi)
  have a := get_first (Γ := Γ) (pairT x y) z
  have b := get_second (Γ := Γ) (pairT x y) z
  have distributed := family_multiply_cross (multiplyF g f) h (liftRow (address f g t u) first)
    second N (pairT (pairT x y) z) (lift_regular _ _ _ _ _ _ a reg) (point_congr _ b.eqSymm hh)
  have form := lift_sum _ _ _ _ _ _ a reg
  have scalar := cross_data_congr _ _ _ _ _ _ b.eqSymm (.eqRefl _) (cross_refl _ _ hh)
  have back := cross_trans _ _ _ _ _ _ distributed (NameTactics.multiply_cross form scalar)
  refine cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ back) (family_sum_cross _ _ _ _ _ _ _ ?_)
  unfold equalRows
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i sh Δ
  have e := term_at (Γ := Δ) f g h t u i (sh x) (sh y) (sh z)
  exact cross_data_congr _ _ _ _ _ _ e.eqSymm (.eqRefl _) (Prf.impE rows.allOpen.wk hi)

private theorem rotate (f g h : PR 2) (x y z : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) (hh : Γ ⊢[PRAAx] pointCN h z) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (multiplyF g f) h) (multiplyF (multiplyF h g) f)
      (multiplyData (multiplyF g f) h (multiplyData g f y x) z)
      (multiplyData (multiplyF h g) f (multiplyData h g z y) x) := by
  ipra_name_ring with [hf,hg,hh]

/-- The scalar joins the weight before multiplying the vector entry. -/
theorem left (f g h F : PR 2) (t u v : PTm 2) (N x y z Z : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t N x) (hg : Γ ⊢[PRAAx] regularRows g u N y)
    (hh : Γ ⊢[PRAAx] pointCN h z) (rows : Γ ⊢[PRAAx] leftRows f g h F t u v N x y z Z) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF h (nameF f g t u)) (GaussianNamedFiniteSumFamily.nameF F v)
      (multiplyData h (nameF f g t u) z (data N x y)) (GaussianNamedFiniteSumFamily.data N Z) := by
  have form := GaussianNamedLinearForm.regular f g t u N x y hf hg
  refine cross_trans _ _ _ _ _ _ (GaussianNameRingLaws.multiply_commutative _ _ _ _ hh form)
    (right f g h F t u v N x y z Z hf hg hh ?_)
  unfold rightRows
  ipra_enter [hi] with [hf,hg,hh] using [subst_crossEquivalent,subst_multiplyData,subst_pointCN]
  exact cross_trans _ _ _ _ _ _
    (rotate f g h _ _ _ (regular_at _ _ _ _ _ hf hi) (regular_at _ _ _ _ _ hg hi) hh)
    (Prf.impE rows.allOpen.wk hi)

#print axioms right
#print axioms left

end LeanProofs.IPRA.Analysis.GaussianNamedLinearFactor
