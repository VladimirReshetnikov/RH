import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovSample

/-! For fixed first vector, a family of admissible bases with
distinct last dual rows has size at most p^k. Here N=L+1+k.
The reference basis may also lie outside the enumerated family. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisList (U X Y : PTm 3) (v b h d : PTm 2) (p N L z s B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    basisData U X Y v b h d (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift z)
      (pairT (var 0) (Syn.shift z)) ⋏
    sameProduct d (Syn.shift p) (Syn.shift L) (pairT (var 0) (Syn.shift z)) (Syn.shift s) ⋏
    uniqueAt (rows U) (Syn.shift p) (Syn.shift N) (Syn.shift z) (Syn.shift B) (var 0))

ipra_subst basisList [Syn.subst_shift,Syn.shift_subst]

theorem same_samples (U X Y : PTm 3) (A v b h d : PTm 2) (p N L x s i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L (args p N L x))
    (k : Γ ⊢[PRAAx] basisData U X Y v b h d p N L (args p N L x) s)
    (w : Γ ⊢[PRAAx] lastDual A U N L (pairT L (args p N L x)) s)
    (m : Γ ⊢[PRAAx] basisData U X Y v b h d p N L (args p N L x) (pairT i (args p N L x)))
    (e : Γ ⊢[PRAAx] sameProduct d p L (pairT i (args p N L x)) s) :
    Γ ⊢[PRAAx] observed (rows U) v (sample A v) p N L (args p N L x) i := by
  unfold observed
  ipra_enter [ht] with [hp,hn,a,k,w,m,e] using [subst_args,subst_columns,subst_basisData,
    subst_lastDual,subst_sameProduct,subst_dot]
  have left := measured U X Y (rows U) v b h d _ _ _ _ _ _ _ hp hn a m (actual_row _ _ _ _ _ _) ht
  have right := reference U X Y A v b h d _ _ _ _ _ _ hp hn a k w ht
  exact left.eqTrans ((same_value _ _ _ _ _ _ hp e ht).eqTrans
    ((congrAp2 remF right (.eqRefl _)).eqTrans (Euler.rem_rem hp _)).eqSymm)

theorem family_of_bases (U X Y : PTm 3) (A v b h d : PTm 2) (p N L x s B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L (args p N L x))
    (m : Γ ⊢[PRAAx] basisData U X Y v b h d p N L (args p N L x) s)
    (w : Γ ⊢[PRAAx] lastDual A U N L (pairT L (args p N L x)) s)
    (list : Γ ⊢[PRAAx] basisList U X Y v b h d p N L (args p N L x) s B) :
    Γ ⊢[PRAAx] family (rows U) v (sample A v) p N L (args p N L x) B := by
  unfold family
  ipra_enter [hi] with [hp,hn,a,m,w] using [subst_args,subst_columns,subst_basisData,
    subst_lastDual,subst_uniqueAt,subst_observed]
  ipra_scope i sh Δ shifting [p,N,L,x,s]
  have q := list.allOpen.wk.impE hi
  simp only [Syn.shift,subst_args] at q
  exact .andI (same_samples U X Y A v b h d p' N' L' x' s' i hp hn a m w q.andE₁ q.andE₂.andE₁)
    q.andE₂.andE₂

theorem count_bases (U X Y : PTm 3) (A v b h d : PTm 2) (p L k x s B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (u : Γ ⊢[PRAAx] units d p L s) :
    let N := succ L+k
    let z := args p N L x
    (Γ ⊢[PRAAx] columns X v p N L z) →
    (Γ ⊢[PRAAx] reverseRows X A p N L z) →
    (Γ ⊢[PRAAx] basisData U X Y v b h d p N L z s) →
    (Γ ⊢[PRAAx] lastDual A U N L (pairT L z) s) →
    (Γ ⊢[PRAAx] basisList U X Y v b h d p N L z s B) →
    (Γ ⊢[PRAAx] le B (pw p k)) := by
  intro N z a r m w list
  have hn : Γ ⊢[PRAAx] lt L N := le_add_right (succ L) k
  have init := reference_tests U X Y A v b h d p N L x s hp hn a m w u
  exact count_list X A v (sample A v) (rows U) p L k z B hp init.andE₁ init.andE₂ r a
    (sample_moments A v p N L x hp) (family_of_bases U X Y A v b h d p N L x s B hp hn a m w list)

#print axioms count_bases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
