import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassLocalDensity

/-! The finite density product needs no ideal-zeta limit. A slot at
p=i+2 is allowed to be 1, so composite indices and unused places
may be padded. The uniform comparison product telescopes exactly to
(L+2)/(2(L+1)), even for the empty product. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassEuler

open_ipra
open SpreadMassLocalDensity (list local_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (u : PTm 2) : PTm 2 :=
  ap2 (prodF u) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def product (u : PTm 2) (f L x : PTm n) :=
  ap2 (prodF (body u)) L (pairT f x)

def factors (u v : PTm 2) (f d L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    list u v (Syn.shift f) (pw (var 0+two) (Syn.shift d+two)) (pairT (var 0) (Syn.shift x)))

ipra_subst product
ipra_subst factors [SpreadMassLocalDensity.subst_list,Syn.subst_shift,Syn.shift_subst]

theorem body_at (u : PTm 2) (f i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body u) i (pairT f x) ≐ ap2 (prodF u) f (pairT i x) := by
  ipra_eval [body]

theorem next (u : PTm 2) (f i x : PTm n) :
    Γ ⊢[PRAAx] product u f (succ i) x ≐ product u f i x*ap2 (prodF u) f (pairT i x) :=
  (prod_succ (body u) i (pairT f x)).eqTrans (congrMul (.eqRefl _) (body_at u f i x))

theorem combine (Z R U V i : PTm n)
    (ih : Γ ⊢[PRAAx] le ((i+two)*R) (two*(i+one)*Z))
    (h : Γ ⊢[PRAAx] le ((i+one)*(i+num 3)*V) ((i+two)*(i+two)*U)) :
    Γ ⊢[PRAAx] le ((succ i+two)*(R*V)) (two*(succ i+one)*(Z*U)) := by
  apply Common.mul_cancel_le (by ipra_pos : Γ ⊢[PRAAx] le one ((i+one)*(i+two)))
  exact le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul ih h)

theorem telescope (u v : PTm 2) (f d L x : PTm n)
    (hf : Γ ⊢[PRAAx] le f (pw two d)) (h : Γ ⊢[PRAAx] factors u v f d L x) :
    Γ ⊢[PRAAx] le one (product v f L x) ⋏
      le ((L+two)*product v f L x) (two*(L+one)*product u f L x) := by
  ipra_binduct_upto L using [subst_product]
  · unfold product
    ipra_rw* [prod_zero]
    exact .andI (le_refl _) (by ipra_le!)
  · ipra_step [ih,hi] with [hf] using [subst_product]
    have row := local_bound u v _ _ _ _ hf (h.allOpen.wk2.impE hi)
    ipra_rw [next v,next u] using [subst_product]
    exact .andI (Common.one_le_mul _ _ ih.andE₁ row.andE₁)
      (combine _ _ _ _ _ ih.andE₂ row.andE₂)

theorem half (u v : PTm 2) (f d L x : PTm n)
    (hf : Γ ⊢[PRAAx] le f (pw two d)) (h : Γ ⊢[PRAAx] factors u v f d L x) :
    Γ ⊢[PRAAx] le one (product u f L x) ⋏ le (product v f L x) (two*product u f L x) := by
  have e := telescope u v f d L x hf h
  have bound : Γ ⊢[PRAAx] le (product v f L x) (two*product u f L x) := by
    apply Common.mul_cancel_le (by ipra_le! : Γ ⊢[PRAAx] le one (L+one))
    ipra_le sl e.andE₂+𝔞 (product v f L x)
  refine .andI ?_ bound
  ipra_rcases zero_or_succ (product u f L x) as bad | pos with [e,bound]
  · ipra_rw [bad,mul_zero] at bound
    exact le_lt_absurd _ (le_trans e.andE₁ bound) (le_refl one)
  · exact Common.one_le_of_pos pos

#print axioms half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassEuler
