import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovVanishing

/-! A basis relative to a fixed member of the same endpoint
fibre. The action on the common orbit is computed using its
coordinate reader, and the last row is supported at L. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relative (U X Y : PTm 3) (v b h d : PTm 2) (p N L r z x : PTm n) :=
  basisData U X Y v b h d p N L z x ⋏ extraLevels h N L r x ⋏
  fixedLast U p N L x ⋏ units d p L x ⋏ equalMod d p L x z

ipra_subst relative [subst_units]

theorem as_reader (U X Y : PTm 3) (v b h d : PTm 2) (p N r z x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt (r+r) N)
    (ref : Γ ⊢[PRAAx] fitted X v h d p N (r+r) r z)
    (a : Γ ⊢[PRAAx] relative U X Y v b h d p N (r+r) r z x) :
    Γ ⊢[PRAAx] reader U Y v b h d p N (r+r) r z x := by
  unfold relative at a
  ipra_rcases a as ⟨basis,levels,last,u,_⟩
  unfold basisData at basis
  ipra_rcases basis as ⟨i,q,f,l,b₀⟩
  have c := new_columns _ _ _ _ _ _ _ _ _ _ hp ref.andE₁.andE₂.andE₂.andE₂.andE₁ i q
  have g : Γ ⊢[PRAAx] fitted Y b h d p N (r+r) r x :=
    .andI (.andI f (.andI l (.andI b₀ (.andI c u)))) levels
  exact .andI g (.andI q (vanishing _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn ref g i last))

theorem via_common (d : PTm 2) (p L z x y : PTm n)
    (a : Γ ⊢[PRAAx] equalMod d p L x z) (c : Γ ⊢[PRAAx] equalMod d p L y z) :
    Γ ⊢[PRAAx] equalMod d p L x y := by
  unfold equalMod
  ipra_enter [hi]
  exact (a.allOpen.wk.impE hi).eqTrans (c.allOpen.wk.impE hi).eqSymm

theorem relative_injective (U X Y : PTm 3) (v b h d : PTm 2) (p r k z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (ref : Γ ⊢[PRAAx] fitted X v h d p (succ (r+r)+k) (r+r) r z)
    (a : Γ ⊢[PRAAx] relative U X Y v b h d p (succ (r+r)+k) (r+r) r z x)
    (c : Γ ⊢[PRAAx] relative U X Y v b h d p (succ (r+r)+k) (r+r) r z y)
    (e : Γ ⊢[PRAAx] record U b p r k x ≐ record U b p r k y) :
    Γ ⊢[PRAAx] sameMatrix U p (succ (r+r)+k) x y := by
  have hn := le_add_right (Γ := Γ) (succ (r+r)) k
  have edges := via_common _ _ _ _ _ _ a.andE₂.andE₂.andE₂.andE₂ c.andE₂.andE₂.andE₂.andE₂
  exact faithful _ _ _ _ _ _ _ _ _ _ _ _ _ hp ref.andE₁
    (as_reader _ _ _ _ _ _ _ _ _ _ _ _ hp hn ref a)
    (as_reader _ _ _ _ _ _ _ _ _ _ _ _ hp hn ref c) edges e

#print axioms relative_injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
