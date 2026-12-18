import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReciprocal

/-! The permutation tuples in the ambient range contain the
identity and are closed under the computed inverse. Hence
the survivor interval contains an index for the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def field (p N : PTm n) := le two p ⋏ le one N ⋏ Primes.prime p

def belongs (p N s a : PTm n) := lt a (volume p N s) ⋏ allPermute p N s a

ipra_subst field [Primes.prime,Syn.subst_shift,Syn.shift_subst,neg]
ipra_subst belongs

theorem unit_regular (p N s : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] allPermute p N s (identity p N s) := by
  refine permute_all _ _ _ _ hp ?_
  unfold regular regularAt
  ipra_enter [hl,hu,h] with [hp] using [subst_identity,subst_vanishes]
  exact (identity_action _ _ _ _ _ hp hl hu).eqSymm.eqTrans
    ((kernel_image _ _ _ _ _ hp h).eqTrans
      (identity_action _ _ _ _ _ hp hl (zero_lt_pw (le_trans Common.one_le_two hp) _)))

theorem unit_belongs (p N s : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] belongs p N s (identity p N s) :=
  .andI (identity_lt _ _ _ f.andE₁ f.andE₂.andE₁) (unit_regular _ _ _ f.andE₁)

theorem nonempty (p N s : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] le one (survivors p N s) := by
  have h := unit_belongs p N s f
  have a := locate_tuple _ _ _ _ f.andE₁ h.andE₁ h.andE₂
  exact le_trans (Common.one_le_succ _) a.andE₁

theorem product_belongs (p N s a b : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b) :
    Γ ⊢[PRAAx] belongs p N s (product p N s a b) :=
  .andI (product_lt _ _ _ _ _ f.andE₁ f.andE₂.andE₁) (closed _ _ _ _ _ f.andE₁ ha.andE₂ hb.andE₂)

theorem inverse_image (p N s a l u : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hl : Γ ⊢[PRAAx] lt l s)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] act p N a l (act p N (reciprocal p N s a) l u) ≐ u := by
  have r := right_inverse p N s a f.andE₁ f.andE₂.andE₁ ha.andE₂
  refine (composition _ _ _ _ _ _ _ f.andE₁ hl).eqSymm.eqTrans ?_
  ipra_rw [r] using [subst_act]
  exact identity_action _ _ _ _ _ f.andE₁ hl hu

theorem inverse_belongs (p N s a : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) :
    Γ ⊢[PRAAx] belongs p N s (reciprocal p N s a) := by
  refine .andI (reciprocal_lt _ _ _ _ f.andE₁ f.andE₂.andE₁) (permute_all _ _ _ _ f.andE₁ ?_)
  unfold regular regularAt
  ipra_enter [hl,hu,h] with [f,ha] using [subst_field,subst_belongs,subst_reciprocal,subst_vanishes]
  have z := kernel_image _ _ _ _ _ f.andE₁ h
  exact (inverse_image _ _ _ _ _ _ f ha hl hu).eqSymm.eqTrans
    ((image_congr _ _ _ _ z).eqTrans
      (inverse_image _ _ _ _ _ _ f ha hl (zero_lt_pw (le_trans Common.one_le_two f.andE₁) _)))

#print axioms unit_belongs
#print axioms nonempty
#print axioms product_belongs
#print axioms inverse_belongs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
