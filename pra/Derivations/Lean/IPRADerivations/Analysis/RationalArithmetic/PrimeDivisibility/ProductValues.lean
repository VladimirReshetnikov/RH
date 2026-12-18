import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Core.InductTactics

/-! # Signed valuation of a finite product of nonzero rational numbers -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_of_eq)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value value_multiply congr_value)
open RationalPrimeValuationOrder (value_one)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p N x i : PTm n}

def regular (f : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ nonzero (inst2 f (var 0) (Syn.shift x)))

ipra_subst regular [Syn.subst_shift,Syn.shift_subst,subst_nonzero,subst_inst2]

theorem regular_at (h : Γ ⊢[PRAAx] regular f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] nonzero (inst2 f i x) := by
  ipra_elim h at i with [hi] using [regular,subst_nonzero,subst_inst2]

def values (f : PTm 2) : ZB :=
  let v := value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))
  ⟨v.pos,v.neg⟩

def total (f : PTm 2) (p N x : PTm n) := (values f).sum N (pairT p x)

ipra_subst total [ZB.subst_sum,subst_pairT]

theorem values_at (f : PTm 2) (p x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((values f).val i (pairT p x)) (value p (inst2 f i x)) := by
  change Γ ⊢[PRAAx] ZT.eq
    (ZT.subst ![i,pairT p x] (value (fstT (var 1)) (inst2 f (var 0) (sndT (var 1))))) _
  simp only [subst_value,subst_fstT,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_value]
  exact ZT.derive rfl

theorem value_product (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] regular f N x) :
    Γ ⊢[PRAAx] nonzero (product f N x) ⋏ ZT.eq (value p (product f N x)) (total f p N x) := by
  ipra_induct_upto N (⟨le_QF _ _,trivial⟩) using
    [subst_nonzero,subst_product,subst_value,subst_total]
  · have w := value_one p hp
    have t := congr_value p _ _ hp w.andE₁ (rationalEq_of_eq (product_zero f x))
    refine .andI t.andE₁ (ZT.derive ?_)
    rw [ZT.toZ_eq t.andE₂,ZT.toZ_eq w.andE₂,total,ZB.toZ_sum_zero]
    simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  · ipra_step [ih,hi] with [hp,h] using [subst_prime,subst_regular,subst_total,subst_value,
      subst_product,subst_nonzero]
    have v := value_multiply _ _ _ hp ih.andE₁ (regular_at h hi)
    have t := congr_value _ _ _ hp v.andE₁ (rationalEq_of_eq (product_succ f _ _))
    refine .andI t.andE₁ (ZT.derive ?_)
    rw [ZT.toZ_eq t.andE₂,ZT.toZ_eq v.andE₂,ZT.toZ_add,ZT.toZ_eq ih.andE₂,
      total,total,ZB.toZ_sum_succ,ZT.toZ_eq (values_at f _ _ _)]

#print axioms regular_at
#print axioms values_at
#print axioms value_product

end LeanProofs.IPRA.Analysis.RationalProductValues
