import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct

/-! # Changing basis on the first summand only -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k t P Q D T Z : PTm n}

def liftBasis (p N k t P : PTm n) := triangular p N k t P zero (unit p t)

ipra_subst liftBasis [subst_triangular,subst_unit]

theorem liftBasis_left (P D Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] mul p N N N (liftBasis p N k t P) (triangular p N k t D Z T) ≐
      triangular p N k t (mul p k k k P D) (mul p k k t P Z) T := by
  have u := le_trans Common.one_le_two hp
  exact (triangular_product _ _ _ _ _ _ hp hn).eqTrans
    (triangular_eq _ _ _ _ (.eqRefl _) ((add_eq _ _ _ (.eqRefl _) (zero_mul_matrix _ _ _ _ u)).eqTrans
      (add_zero u (mul_lt _ _ _ _ _ u))) (unit_mul hp ht))

theorem liftBasis_conjugate (P Q D Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (ht : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] conjugate p N (liftBasis p N k t P) (liftBasis p N k t Q) (triangular p N k t D Z T) ≐
      triangular p N k t (conjugate p k P Q D) (mul p k k t P Z) T := by
  have u := le_trans Common.one_le_two hp
  have m := mul_lt k k t P Z u
  refine (mul_eq _ _ _ _ (liftBasis_left _ _ _ hp hn ht) (.eqRefl _)).eqTrans
    ((triangular_product _ _ _ _ _ _ hp hn).eqTrans (triangular_eq _ _ _ _ (.eqRefl _) ?_ (mul_unit hp ht)))
  exact (add_eq _ _ _ (mul_zero _ _ _ _ u) (mul_unit hp m)).eqTrans
    ((add_comm _ _ _ _ u).eqTrans (add_zero u m))

theorem liftBasis_basis (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (b : Γ ⊢[PRAAx] basisChange p k P Q) :
    Γ ⊢[PRAAx] basisChange p N (liftBasis p N k t P) (liftBasis p N k t Q) := by
  have u := le_trans Common.one_le_two hp
  refine .andI (triangular_lt _ _ _ u hn) (.andI (triangular_lt _ _ _ u hn) ?_)
  exact (liftBasis_left _ _ _ hp hn (unit_lt _ u)).eqTrans
    ((triangular_eq _ _ _ _ b.andE₂.andE₂ (mul_zero _ _ _ _ u) (.eqRefl _)).eqTrans (triangular_identity hp hn))

theorem liftBasis_first (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] fixesFirst p k P) :
    Γ ⊢[PRAAx] fixesFirst p N (liftBasis p N k t P) := by
  unfold fixesFirst
  ipra_enter [hi] with [hp,hn,hk,h] using [subst_entry,subst_liftBasis,subst_fixesFirst]
  refine (horizontal_left _ _ hp hi hk).eqTrans ?_
  ipra_cases (lt_or_le (var 0) (Syn.shift k)) as [top,bottom] with [hp,hn,hk,h,hi]
  · exact (vertical_top _ _ hp hn top hk).eqTrans (fixesFirst_at h top)
  refine Prf.eqTrans ?_ (eqb_of_ne (Common.ne_of_lt (le_trans hk bottom))).eqSymm
  ipra_rw [eq_add_of_le bottom] using [subst_entry]
  exact (vertical_bottom _ _ hp hn (offset_lt hn hi bottom) hk).eqTrans (coef_zero_word hp _)

#print axioms liftBasis_conjugate
#print axioms liftBasis_basis
#print axioms liftBasis_first

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
